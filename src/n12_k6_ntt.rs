// Zero-crate stdlib Rust NTT, Barrett/Hensel arithmetic, and CAR-O03 (12, 6) engine.
// Compile ONLY into %TEMP%\n12_k6_ntt_<sha>.exe (never write binaries into workspace).
// Strict <= 6 worker threads, < 4 GB RAM, strict m <= 8 non-materialization.

use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap};
use std::io::{self, Read};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

const MAX_THREADS: usize = 6;
const MOD_1E9P7: u64 = 1_000_000_007;
const MOD_2P61M1: u64 = (1u64 << 61) - 1;
const MOD_998: u64 = 998_244_353;

// Three 62-bit Montgomery NTT primes supporting transforms up to 2^50.
// Product > 2^{185.9}, supporting base-2^64 limbs up to N = 2^25 safely.
const NTT_PRIMES: [u64; 3] = [
    4_601_552_919_265_804_289, // 4087 * 2^50 + 1
    4_546_383_823_830_515_713, // 2019 * 2^51 + 1
    4_522_739_925_786_820_609, // 4017 * 2^50 + 1
];
const NTT_ROOTS: [u64; 3] = [3, 10, 37];
const NTT_INVS: [u64; 3] = [
    4_601_552_919_265_804_287,
    4_546_383_823_830_515_711,
    4_522_739_925_786_820_607,
];
const NTT_R1: [u64; 3] = [
    40_532_396_646_334_460,
    261_208_778_387_488_764,
    355_784_370_562_269_180,
];
const NTT_R2: [u64; 3] = [
    4_513_375_700_283_176_271,
    3_885_109_739_763_003_740,
    3_125_657_622_860_644_145,
];
const INV_P0_P1: u64 = 3_711_333_733_739_196_418;
const INV_P01_P2: u64 = 2_427_511_429_554_977_957;
const P0_MOD_P2: u64 = 78_812_993_478_983_680;
const P0_P1_U128: u128 = 20_920_425_756_650_139_660_244_887_732_597_293_057;

// Strict non-materialization bit-length floors for A(6, m), m >= 9 (D_LOG=100k & 150k)
#[allow(dead_code)]
const FLOOR_LOG2_A9: usize = 1_870_939;
const FLOOR_LOG2_A10: usize = 16_635_361;
const FLOOR_LOG2_A11: usize = 156_719_576;

#[inline(always)]
fn mont_mul(a: u64, b: u64, m: u64, inv: u64) -> u64 {
    let t = (a as u128) * (b as u128);
    let k = (t as u64).wrapping_mul(inv);
    let r = ((t + (k as u128) * (m as u128)) >> 64) as u64;
    if r >= m { r - m } else { r }
}

fn pow_mod_u64_prime(mut base: u64, mut exp: u64, m: u64) -> u64 {
    let mut res = 1u64 % m;
    base %= m;
    while exp > 0 {
        if (exp & 1) == 1 {
            res = ((res as u128 * base as u128) % (m as u128)) as u64;
        }
        exp >>= 1;
        if exp > 0 {
            base = ((base as u128 * base as u128) % (m as u128)) as u64;
        }
    }
    res
}

fn inv_mod_u64_prime(a: u64, m: u64) -> u64 {
    pow_mod_u64_prime(a, m - 2, m)
}

fn mod_inv_u128(a: u128, m: u128) -> u128 {
    let (mut t, mut new_t) = (0i128, 1i128);
    let (mut r, mut new_r) = (m as i128, (a % m) as i128);
    while new_r != 0 {
        let q = r / new_r;
        let tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        let tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    assert!(r == 1, "not invertible mod m");
    if t < 0 { (t + m as i128) as u128 } else { t as u128 }
}

// ---------------------------------------------------------------------------
// 1. BigUint (little-endian base 2^64) & 3-Prime Montgomery NTT
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct BigUint {
    limbs: Vec<u64>,
}

impl BigUint {
    fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    fn from_u64(v: u64) -> Self {
        if v == 0 { Self::zero() } else { Self { limbs: vec![v] } }
    }

    fn from_u128(v: u128) -> Self {
        if v == 0 {
            Self::zero()
        } else if v <= u64::MAX as u128 {
            Self { limbs: vec![v as u64] }
        } else {
            Self { limbs: vec![v as u64, (v >> 64) as u64] }
        }
    }

    fn from_limbs(mut limbs: Vec<u64>) -> Self {
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        Self { limbs }
    }

    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    fn bit_length(&self) -> usize {
        if self.limbs.is_empty() {
            0
        } else {
            (self.limbs.len() - 1) * 64 + (64 - self.limbs.last().unwrap().leading_zeros() as usize)
        }
    }

    #[allow(dead_code)]
    fn from_hex(s: &str) -> Self {
        let s = s.trim();
        let s = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")).unwrap_or(s);
        let s = s.trim_start_matches('0');
        if s.is_empty() {
            return Self::zero();
        }
        let mut limbs = Vec::with_capacity((s.len() + 15) / 16);
        let bytes = s.as_bytes();
        let mut end = bytes.len();
        while end > 0 {
            let start = end.saturating_sub(16);
            let chunk = std::str::from_utf8(&bytes[start..end]).unwrap();
            let val = u64::from_str_radix(chunk, 16).unwrap();
            limbs.push(val);
            end = start;
        }
        Self::from_limbs(limbs)
    }

    fn to_hex(&self) -> String {
        if self.limbs.is_empty() {
            return "0".to_string();
        }
        let mut out = String::with_capacity(self.limbs.len() * 16);
        let top = self.limbs.last().unwrap();
        out.push_str(&format!("{:x}", top));
        for &w in self.limbs[..self.limbs.len() - 1].iter().rev() {
            out.push_str(&format!("{:016x}", w));
        }
        out
    }

    fn cmp_ref(&self, other: &Self) -> Ordering {
        match self.limbs.len().cmp(&other.limbs.len()) {
            Ordering::Equal => {
                for i in (0..self.limbs.len()).rev() {
                    match self.limbs[i].cmp(&other.limbs[i]) {
                        Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                Ordering::Equal
            }
            ord => ord,
        }
    }

    fn add_ref(&self, other: &Self) -> Self {
        let n = self.limbs.len().max(other.limbs.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u128;
        for i in 0..n {
            let a = *self.limbs.get(i).unwrap_or(&0) as u128;
            let b = *other.limbs.get(i).unwrap_or(&0) as u128;
            let s = a + b + carry;
            out.push(s as u64);
            carry = s >> 64;
        }
        if carry > 0 {
            out.push(carry as u64);
        }
        Self::from_limbs(out)
    }

    fn add_assign_ref(&mut self, other: &Self) {
        if other.limbs.is_empty() {
            return;
        }
        let n = self.limbs.len().max(other.limbs.len());
        self.limbs.resize(n, 0);
        let mut carry = 0u128;
        for i in 0..n {
            let b = *other.limbs.get(i).unwrap_or(&0) as u128;
            let s = (self.limbs[i] as u128) + b + carry;
            self.limbs[i] = s as u64;
            carry = s >> 64;
        }
        if carry > 0 {
            self.limbs.push(carry as u64);
        }
        self.trim();
    }

    fn sub_ref(&self, other: &Self) -> Self {
        assert!(self.cmp_ref(other) != Ordering::Less, "BigUint underflow in sub_ref");
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow = 0i128;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as i128;
            let b = *other.limbs.get(i).unwrap_or(&0) as i128;
            let mut d = a - b - borrow;
            if d < 0 {
                d += 1i128 << 64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(d as u64);
        }
        assert!(borrow == 0);
        Self::from_limbs(out)
    }

    fn sub_assign_ref(&mut self, other: &Self) {
        assert!(self.cmp_ref(other) != Ordering::Less, "BigUint underflow in sub_assign");
        let mut borrow = 0i128;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as i128;
            let b = *other.limbs.get(i).unwrap_or(&0) as i128;
            let mut d = a - b - borrow;
            if d < 0 {
                d += 1i128 << 64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            self.limbs[i] = d as u64;
        }
        assert!(borrow == 0);
        self.trim();
    }

    fn shl_limbs(&self, k: usize) -> Self {
        if self.is_zero() || k == 0 {
            return self.clone();
        }
        let mut out = vec![0u64; k + self.limbs.len()];
        out[k..].copy_from_slice(&self.limbs);
        Self { limbs: out }
    }

    fn shr_limbs(&self, k: usize) -> Self {
        if k >= self.limbs.len() {
            return Self::zero();
        }
        Self::from_limbs(self.limbs[k..].to_vec())
    }

    fn low_limbs(&self, k: usize) -> Self {
        if k >= self.limbs.len() {
            self.clone()
        } else {
            Self::from_limbs(self.limbs[..k].to_vec())
        }
    }

    fn shl_bits(&self, shift: usize) -> Self {
        if self.is_zero() || shift == 0 {
            return self.clone();
        }
        let word_shift = shift / 64;
        let bit_shift = shift % 64;
        if bit_shift == 0 {
            return self.shl_limbs(word_shift);
        }
        let mut out = vec![0u64; word_shift + self.limbs.len() + 1];
        let mut carry = 0u64;
        for (i, &w) in self.limbs.iter().enumerate() {
            out[word_shift + i] = (w << bit_shift) | carry;
            carry = w >> (64 - bit_shift);
        }
        out[word_shift + self.limbs.len()] = carry;
        Self::from_limbs(out)
    }

    #[allow(dead_code)]
    fn shr_bits(&self, shift: usize) -> Self {
        if shift == 0 {
            return self.clone();
        }
        let word_shift = shift / 64;
        let bit_shift = shift % 64;
        if word_shift >= self.limbs.len() {
            return Self::zero();
        }
        if bit_shift == 0 {
            return self.shr_limbs(word_shift);
        }
        let rem = self.limbs.len() - word_shift;
        let mut out = vec![0u64; rem];
        for i in 0..rem {
            let lo = self.limbs[word_shift + i] >> bit_shift;
            let hi = if word_shift + i + 1 < self.limbs.len() {
                self.limbs[word_shift + i + 1] << (64 - bit_shift)
            } else {
                0
            };
            out[i] = lo | hi;
        }
        Self::from_limbs(out)
    }

    fn mul_u64(&self, c: u64) -> Self {
        if self.is_zero() || c == 0 {
            return Self::zero();
        }
        if c == 1 {
            return self.clone();
        }
        let mut out = Vec::with_capacity(self.limbs.len() + 1);
        let mut carry = 0u128;
        let c128 = c as u128;
        for &w in &self.limbs {
            let p = (w as u128) * c128 + carry;
            out.push(p as u64);
            carry = p >> 64;
        }
        if carry > 0 {
            out.push(carry as u64);
        }
        Self::from_limbs(out)
    }

    fn mod_u64(&self, m: u64) -> u64 {
        assert!(m > 0);
        let mut rem = 0u128;
        let m128 = m as u128;
        let pow2_64_mod = ((1u128 << 64) % m128) as u128;
        for &w in self.limbs.iter().rev() {
            rem = (rem * pow2_64_mod + (w as u128)) % m128;
        }
        rem as u64
    }

    fn mul_schoolbook(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let (a, b) = if self.limbs.len() <= other.limbs.len() {
            (&self.limbs, &other.limbs)
        } else {
            (&other.limbs, &self.limbs)
        };
        let mut out = vec![0u64; a.len() + b.len()];
        for (i, &ai) in a.iter().enumerate() {
            if ai == 0 {
                continue;
            }
            let ai128 = ai as u128;
            let mut carry = 0u128;
            for (j, &bj) in b.iter().enumerate() {
                let cur = (out[i + j] as u128) + ai128 * (bj as u128) + carry;
                out[i + j] = cur as u64;
                carry = cur >> 64;
            }
            let mut pos = i + b.len();
            while carry > 0 {
                let cur = (out[pos] as u128) + carry;
                out[pos] = cur as u64;
                carry = cur >> 64;
                pos += 1;
            }
        }
        Self::from_limbs(out)
    }
}

struct PrimePlan {
    w_fwd: Vec<Vec<u64>>,
    w_inv: Vec<Vec<u64>>,
    inv_n: u64,
}

struct NttLevel {
    plans: [PrimePlan; 3],
}

pub struct NttCache {
    levels: Mutex<HashMap<usize, Arc<NttLevel>>>,
}

impl NttCache {
    pub fn new() -> Self {
        Self {
            levels: Mutex::new(HashMap::new()),
        }
    }

    fn get_level(&self, log_n: usize) -> Arc<NttLevel> {
        {
            let guard = self.levels.lock().unwrap();
            if let Some(lvl) = guard.get(&log_n) {
                return Arc::clone(lvl);
            }
        }
        let n = 1usize << log_n;
        let build_prime = |pi: usize| -> PrimePlan {
            let p = NTT_PRIMES[pi];
            let g = NTT_ROOTS[pi];
            let inv = NTT_INVS[pi];
            let r1 = NTT_R1[pi];
            let r2 = NTT_R2[pi];
            let inv_g = inv_mod_u64_prime(g, p);

            let mut w_fwd = Vec::with_capacity(log_n);
            let mut half = n >> 1;
            while half > 0 {
                let len = half << 1;
                let step = pow_mod_u64_prime(g, (p - 1) / (len as u64), p);
                let step_m = mont_mul(step, r2, p, inv);
                let mut ws = Vec::with_capacity(half);
                let mut cur = r1;
                for _ in 0..half {
                    ws.push(cur);
                    cur = mont_mul(cur, step_m, p, inv);
                }
                w_fwd.push(ws);
                half >>= 1;
            }

            let mut w_inv = Vec::with_capacity(log_n);
            let mut half = 1usize;
            while half < n {
                let len = half << 1;
                let step = pow_mod_u64_prime(inv_g, (p - 1) / (len as u64), p);
                let step_m = mont_mul(step, r2, p, inv);
                let mut ws = Vec::with_capacity(half);
                let mut cur = r1;
                for _ in 0..half {
                    ws.push(cur);
                    cur = mont_mul(cur, step_m, p, inv);
                }
                w_inv.push(ws);
                half <<= 1;
            }

            let inv_n = inv_mod_u64_prime(n as u64, p);
            PrimePlan { w_fwd, w_inv, inv_n }
        };

        let lvl = Arc::new(NttLevel {
            plans: [build_prime(0), build_prime(1), build_prime(2)],
        });
        let mut guard = self.levels.lock().unwrap();
        let entry = guard.entry(log_n).or_insert_with(|| Arc::clone(&lvl));
        Arc::clone(entry)
    }
}

fn ntt_fwd_prime(a: &mut [u64], pi: usize, plan: &PrimePlan) {
    let n = a.len();
    let p = NTT_PRIMES[pi];
    let inv = NTT_INVS[pi];
    let r2 = NTT_R2[pi];
    for x in a.iter_mut() {
        *x = mont_mul(*x, r2, p, inv);
    }
    let mut half = n >> 1;
    let mut s = 0usize;
    while half > 0 {
        let len = half << 1;
        let ws = &plan.w_fwd[s];
        let mut start = 0;
        while start < n {
            for j in 0..half {
                let u = a[start + j];
                let v = a[start + j + half];
                let mut sum = u + v;
                if sum >= p {
                    sum -= p;
                }
                let diff = if u >= v { u - v } else { u + p - v };
                a[start + j] = sum;
                a[start + j + half] = mont_mul(diff, ws[j], p, inv);
            }
            start += len;
        }
        half >>= 1;
        s += 1;
    }
}

fn ntt_inv_prime(a: &mut [u64], pi: usize, plan: &PrimePlan) {
    let n = a.len();
    let p = NTT_PRIMES[pi];
    let inv = NTT_INVS[pi];
    let mut half = 1usize;
    let mut s = 0usize;
    while half < n {
        let len = half << 1;
        let ws = &plan.w_inv[s];
        let mut start = 0;
        while start < n {
            for j in 0..half {
                let u = a[start + j];
                let v = mont_mul(a[start + j + half], ws[j], p, inv);
                let mut sum = u + v;
                if sum >= p {
                    sum -= p;
                }
                let diff = if u >= v { u - v } else { u + p - v };
                a[start + j] = sum;
                a[start + j + half] = diff;
            }
            start += len;
        }
        half <<= 1;
        s += 1;
    }
    let inv_n = plan.inv_n;
    for x in a.iter_mut() {
        *x = mont_mul(*x, inv_n, p, inv);
    }
}

#[inline(always)]
fn crt3_reconstruct_add(
    r0: u64,
    r1: u64,
    r2: u64,
    acc0: &mut u64,
    acc1: &mut u64,
    acc2: &mut u64,
) -> u64 {
    let p0 = NTT_PRIMES[0];
    let p1 = NTT_PRIMES[1];
    let p2 = NTT_PRIMES[2];

    let v0 = r0;
    let v0_p1 = v0 % p1;
    let t1 = if r1 >= v0_p1 { r1 - v0_p1 } else { r1 + p1 - v0_p1 };
    let v1 = ((t1 as u128 * INV_P0_P1 as u128) % (p1 as u128)) as u64;

    let v0_p2 = v0 % p2;
    let v1_p0_p2 = ((v1 as u128 * P0_MOD_P2 as u128) % (p2 as u128)) as u64;
    let mut u = v0_p2 + v1_p0_p2;
    if u >= p2 {
        u -= p2;
    }
    let t2 = if r2 >= u { r2 - u } else { r2 + p2 - u };
    let v2 = ((t2 as u128 * INV_P01_P2 as u128) % (p2 as u128)) as u64;

    // C = v0 + v1 * p0 + v2 * (p0 * p1)
    let lo_01 = (v0 as u128) + (v1 as u128) * (p0 as u128);
    let p01_lo = P0_P1_U128 as u64;
    let p01_hi = (P0_P1_U128 >> 64) as u64;
    let prod_lo = (v2 as u128) * (p01_lo as u128);
    let prod_hi = (v2 as u128) * (p01_hi as u128);

    let s0 = (*acc0 as u128) + (lo_01 as u64 as u128) + (prod_lo as u64 as u128);
    let out_limb = s0 as u64;
    let c0 = s0 >> 64;

    let s1 = (*acc1 as u128)
        + (lo_01 >> 64)
        + (prod_lo >> 64)
        + (prod_hi as u64 as u128)
        + c0;
    *acc0 = s1 as u64;
    let c1 = s1 >> 64;

    let s2 = (*acc2 as u128) + (prod_hi >> 64) + c1;
    *acc1 = s2 as u64;
    *acc2 = (s2 >> 64) as u64;

    out_limb
}

fn crt3_collect(r0: &[u64], r1: &[u64], r2: &[u64], out_len: usize) -> BigUint {
    let mut out = Vec::with_capacity(out_len + 3);
    let (mut acc0, mut acc1, mut acc2) = (0u64, 0u64, 0u64);
    for i in 0..out_len {
        let limb = crt3_reconstruct_add(r0[i], r1[i], r2[i], &mut acc0, &mut acc1, &mut acc2);
        out.push(limb);
    }
    while acc0 != 0 || acc1 != 0 || acc2 != 0 {
        out.push(acc0);
        acc0 = acc1;
        acc1 = acc2;
        acc2 = 0;
    }
    BigUint::from_limbs(out)
}

fn ntt_transform_3(a: &[u64], log_n: usize, cache: &NttCache, parallel: bool) -> [Vec<u64>; 3] {
    let n = 1usize << log_n;
    let lvl = cache.get_level(log_n);
    if parallel && log_n >= 16 {
        let mut results: [Vec<u64>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        thread::scope(|s| {
            let mut handles = Vec::with_capacity(3);
            for pi in 0..3 {
                let lvl_ref = &lvl;
                handles.push(s.spawn(move || {
                    let mut buf = vec![0u64; n];
                    let copy_len = a.len().min(n);
                    buf[..copy_len].copy_from_slice(&a[..copy_len]);
                    ntt_fwd_prime(&mut buf, pi, &lvl_ref.plans[pi]);
                    buf
                }));
            }
            for (pi, h) in handles.into_iter().enumerate() {
                results[pi] = h.join().unwrap();
            }
        });
        results
    } else {
        let mut out = [vec![0u64; n], vec![0u64; n], vec![0u64; n]];
        let copy_len = a.len().min(n);
        for pi in 0..3 {
            out[pi][..copy_len].copy_from_slice(&a[..copy_len]);
            ntt_fwd_prime(&mut out[pi], pi, &lvl.plans[pi]);
        }
        out
    }
}

fn ntt_mul_with_cached(
    a: &BigUint,
    b_ntt: &[Vec<u64>; 3],
    b_len: usize,
    log_n: usize,
    cache: &NttCache,
    parallel: bool,
) -> BigUint {
    if a.is_zero() || b_len == 0 {
        return BigUint::zero();
    }
    let n = 1usize << log_n;
    assert!(a.limbs.len() + b_len <= n);
    let lvl = cache.get_level(log_n);
    let out_len = a.limbs.len() + b_len;
    if parallel && log_n >= 16 {
        let mut bufs: [Vec<u64>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        thread::scope(|s| {
            let mut handles = Vec::with_capacity(3);
            for pi in 0..3 {
                let lvl_ref = &lvl;
                let bp = &b_ntt[pi];
                handles.push(s.spawn(move || {
                    let p = NTT_PRIMES[pi];
                    let inv = NTT_INVS[pi];
                    let mut buf = vec![0u64; n];
                    buf[..a.limbs.len()].copy_from_slice(&a.limbs);
                    ntt_fwd_prime(&mut buf, pi, &lvl_ref.plans[pi]);
                    for i in 0..n {
                        buf[i] = mont_mul(buf[i], bp[i], p, inv);
                    }
                    ntt_inv_prime(&mut buf, pi, &lvl_ref.plans[pi]);
                    buf
                }));
            }
            for (pi, h) in handles.into_iter().enumerate() {
                bufs[pi] = h.join().unwrap();
            }
        });
        crt3_collect(&bufs[0], &bufs[1], &bufs[2], out_len)
    } else {
        let mut bufs: [Vec<u64>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        for pi in 0..3 {
            let p = NTT_PRIMES[pi];
            let inv = NTT_INVS[pi];
            let bp = &b_ntt[pi];
            let mut buf = vec![0u64; n];
            buf[..a.limbs.len()].copy_from_slice(&a.limbs);
            ntt_fwd_prime(&mut buf, pi, &lvl.plans[pi]);
            for i in 0..n {
                buf[i] = mont_mul(buf[i], bp[i], p, inv);
            }
            ntt_inv_prime(&mut buf, pi, &lvl.plans[pi]);
            bufs[pi] = buf;
        }
        crt3_collect(&bufs[0], &bufs[1], &bufs[2], out_len)
    }
}

fn ntt_mul(a: &BigUint, b: &BigUint, cache: &NttCache, parallel: bool) -> (BigUint, usize) {
    if a.is_zero() || b.is_zero() {
        return (BigUint::zero(), 0);
    }
    if a.limbs.len().min(b.limbs.len()) <= 64 {
        return (a.mul_schoolbook(b), 0);
    }
    let out_len = a.limbs.len() + b.limbs.len();
    let n = out_len.next_power_of_two();
    let log_n = n.trailing_zeros() as usize;
    let lvl = cache.get_level(log_n);
    let same = std::ptr::eq(a, b);

    if parallel && log_n >= 16 {
        let mut bufs: [Vec<u64>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        thread::scope(|s| {
            let mut handles = Vec::with_capacity(3);
            for pi in 0..3 {
                let lvl_ref = &lvl;
                handles.push(s.spawn(move || {
                    let p = NTT_PRIMES[pi];
                    let inv = NTT_INVS[pi];
                    let mut fa = vec![0u64; n];
                    fa[..a.limbs.len()].copy_from_slice(&a.limbs);
                    ntt_fwd_prime(&mut fa, pi, &lvl_ref.plans[pi]);
                    if same {
                        for i in 0..n {
                            fa[i] = mont_mul(fa[i], fa[i], p, inv);
                        }
                    } else {
                        let mut fb = vec![0u64; n];
                        fb[..b.limbs.len()].copy_from_slice(&b.limbs);
                        ntt_fwd_prime(&mut fb, pi, &lvl_ref.plans[pi]);
                        for i in 0..n {
                            fa[i] = mont_mul(fa[i], fb[i], p, inv);
                        }
                    }
                    ntt_inv_prime(&mut fa, pi, &lvl_ref.plans[pi]);
                    fa
                }));
            }
            for (pi, h) in handles.into_iter().enumerate() {
                bufs[pi] = h.join().unwrap();
            }
        });
        (crt3_collect(&bufs[0], &bufs[1], &bufs[2], out_len), n)
    } else {
        let mut bufs: [Vec<u64>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        let mut fa = vec![0u64; n];
        let mut fb = if same { Vec::new() } else { vec![0u64; n] };
        for pi in 0..3 {
            let p = NTT_PRIMES[pi];
            let inv = NTT_INVS[pi];
            fa.fill(0);
            fa[..a.limbs.len()].copy_from_slice(&a.limbs);
            ntt_fwd_prime(&mut fa, pi, &lvl.plans[pi]);
            if same {
                for i in 0..n {
                    fa[i] = mont_mul(fa[i], fa[i], p, inv);
                }
            } else {
                fb.fill(0);
                fb[..b.limbs.len()].copy_from_slice(&b.limbs);
                ntt_fwd_prime(&mut fb, pi, &lvl.plans[pi]);
                for i in 0..n {
                    fa[i] = mont_mul(fa[i], fb[i], p, inv);
                }
            }
            ntt_inv_prime(&mut fa, pi, &lvl.plans[pi]);
            bufs[pi] = fa.clone();
        }
        (crt3_collect(&bufs[0], &bufs[1], &bufs[2], out_len), n)
    }
}

// ---------------------------------------------------------------------------
// 2. Barrett Modular Reduction (Newton Reciprocal) & Hensel Inversion
// ---------------------------------------------------------------------------

fn compute_barrett_mu(m: &BigUint, cache: &NttCache, parallel: bool) -> BigUint {
    let k = m.limbs.len();
    assert!(k >= 2);
    let lz = m.limbs[k - 1].leading_zeros() as usize;
    // Mn1 = (m << lz) << 64: has k + 1 limbs with top bit set
    let mn1 = m.shl_bits(lz + 64);
    let k1 = k + 1;
    let d1 = *mn1.limbs.last().unwrap();
    let mut x = BigUint::from_u128(u128::MAX / (d1 as u128));
    let mut t = 1usize;

    while t < k1 {
        let t2 = (2 * t).min(k1);
        let dt2 = mn1.shr_limbs(k1 - t2);
        let a = x.shl_limbs(t2 - t);
        let (prod, _) = ntt_mul(&a, &dt2, cache, parallel);
        let mut two_b = BigUint { limbs: vec![0u64; 2 * t2 + 1] };
        two_b.limbs[2 * t2] = 2;
        let diff = two_b.sub_ref(&prod);
        let (ax_new, _) = ntt_mul(&a, &diff, cache, parallel);
        x = ax_new.shr_limbs(2 * t2);
        t = t2;
    }

    // Extra Newton refinement at k1
    let (prod, _) = ntt_mul(&x, &mn1, cache, parallel);
    let mut two_b = BigUint { limbs: vec![0u64; 2 * k1 + 1] };
    two_b.limbs[2 * k1] = 2;
    let diff = two_b.sub_ref(&prod);
    let (x_ref, _) = ntt_mul(&x, &diff, cache, parallel);
    x = x_ref.shr_limbs(2 * k1);

    let mut mu = x.shl_bits(lz).shr_limbs(1);
    let mut chk = ntt_mul(&mu, m, cache, parallel).0;
    let mut target = BigUint { limbs: vec![0u64; 2 * k + 1] };
    target.limbs[2 * k] = 1;
    let mut steps = 0usize;
    while chk.cmp_ref(&target) == Ordering::Greater {
        mu.sub_assign_ref(&BigUint::from_u64(1));
        chk.sub_assign_ref(m);
        steps += 1;
        assert!(steps <= 16);
    }
    loop {
        let rem = target.sub_ref(&chk);
        if rem.cmp_ref(m) != Ordering::Less {
            mu.add_assign_ref(&BigUint::from_u64(1));
            chk.add_assign_ref(m);
            steps += 1;
            assert!(steps <= 16);
        } else {
            break;
        }
    }
    mu
}

struct BarrettCtx {
    m: BigUint,
    k: usize,
    mu: BigUint,
    log_n: usize,
    ntt_m: Option<[Vec<u64>; 3]>,
    ntt_mu: Option<[Vec<u64>; 3]>,
}

impl BarrettCtx {
    fn new(m: BigUint, cache: &NttCache, parallel: bool) -> Self {
        let k = m.limbs.len();
        assert!(k >= 1);
        if k == 1 {
            return Self {
                m,
                k,
                mu: BigUint::zero(),
                log_n: 0,
                ntt_m: None,
                ntt_mu: None,
            };
        }
        let mu = compute_barrett_mu(&m, cache, parallel);
        let max_len = (k + 1) + mu.limbs.len().max(k);
        if k >= 64 {
            let n = max_len.next_power_of_two();
            let log_n = n.trailing_zeros() as usize;
            let ntt_m = Some(ntt_transform_3(&m.limbs, log_n, cache, parallel));
            let ntt_mu = Some(ntt_transform_3(&mu.limbs, log_n, cache, parallel));
            Self {
                m,
                k,
                mu,
                log_n,
                ntt_m,
                ntt_mu,
            }
        } else {
            Self {
                m,
                k,
                mu,
                log_n: 0,
                ntt_m: None,
                ntt_mu: None,
            }
        }
    }

    fn reduce(&self, x: &BigUint, cache: &NttCache, parallel: bool) -> BigUint {
        if x.cmp_ref(&self.m) == Ordering::Less {
            return x.clone();
        }
        if self.k == 1 {
            return BigUint::from_u64(x.mod_u64(self.m.limbs[0]));
        }
        if x.limbs.len() > 2 * self.k {
            // Chunked Horner reduction in base 2^(64*k)
            let mut acc = BigUint::zero();
            let mut idx = x.limbs.len();
            while idx > 0 {
                let start = idx.saturating_sub(self.k);
                let chunk = BigUint::from_limbs(x.limbs[start..idx].to_vec());
                let shifted = if acc.is_zero() {
                    chunk
                } else {
                    acc.shl_limbs(idx - start).add_ref(&chunk)
                };
                acc = self.reduce(&shifted, cache, parallel);
                idx = start;
            }
            return acc;
        }
        let q1 = x.shr_limbs(self.k - 1);
        let q2 = if q1.limbs.len() <= 64 {
            q1.mul_schoolbook(&self.mu)
        } else {
            match &self.ntt_mu {
                Some(ntt_mu) => ntt_mul_with_cached(&q1, ntt_mu, self.mu.limbs.len(), self.log_n, cache, parallel),
                None => q1.mul_schoolbook(&self.mu),
            }
        };
        let q = q2.shr_limbs(self.k + 1);
        let qm = if q.limbs.len() <= 64 {
            q.mul_schoolbook(&self.m)
        } else {
            match &self.ntt_m {
                Some(ntt_m) => ntt_mul_with_cached(&q, ntt_m, self.k, self.log_n, cache, parallel),
                None => q.mul_schoolbook(&self.m),
            }
        };
        let x_lo = x.low_limbs(self.k + 1);
        let qm_lo = qm.low_limbs(self.k + 1);
        let mut r = if x_lo.cmp_ref(&qm_lo) != Ordering::Less {
            x_lo.sub_ref(&qm_lo)
        } else {
            let mut bk1 = BigUint { limbs: vec![0u64; self.k + 2] };
            bk1.limbs[self.k + 1] = 1;
            x_lo.add_ref(&bk1).sub_ref(&qm_lo)
        };
        let mut cnt = 0usize;
        while r.cmp_ref(&self.m) != Ordering::Less {
            r.sub_assign_ref(&self.m);
            cnt += 1;
            assert!(cnt <= 4, "barrett correction loop exceeded 4 steps");
        }
        r
    }

    fn mul_mod(&self, a: &BigUint, b: &BigUint, cache: &NttCache, parallel: bool) -> BigUint {
        if a.is_zero() || b.is_zero() {
            return BigUint::zero();
        }
        let (prod, _) = ntt_mul(a, b, cache, parallel);
        self.reduce(&prod, cache, parallel)
    }

    fn sqr_mod(&self, a: &BigUint, cache: &NttCache, parallel: bool) -> BigUint {
        if a.is_zero() {
            return BigUint::zero();
        }
        let (prod, _) = ntt_mul(a, a, cache, parallel);
        self.reduce(&prod, cache, parallel)
    }

    fn mul_u64_mod(&self, a: &BigUint, c: u64, cache: &NttCache, parallel: bool) -> BigUint {
        if a.is_zero() || c == 0 {
            return BigUint::zero();
        }
        let p = a.mul_u64(c);
        if p.cmp_ref(&self.m) == Ordering::Less {
            p
        } else if self.k == 1 {
            BigUint::from_u64(p.mod_u64(self.m.limbs[0]))
        } else if p.limbs.len() <= self.k + 1 && c <= (1u64 << 30) {
            // Fast O(k) linear quotient reduction when c is small
            let q1 = p.shr_limbs(self.k - 1);
            let q2 = q1.mul_schoolbook(&self.mu);
            let q = q2.shr_limbs(self.k + 1);
            let qm = q.mul_schoolbook(&self.m);
            let mut r = p.sub_ref(&qm);
            while r.cmp_ref(&self.m) != Ordering::Less {
                r.sub_assign_ref(&self.m);
            }
            r
        } else {
            self.reduce(&p, cache, parallel)
        }
    }

    fn add_mod(&self, a: &BigUint, b: &BigUint) -> BigUint {
        let mut s = a.add_ref(b);
        if s.cmp_ref(&self.m) != Ordering::Less {
            s.sub_assign_ref(&self.m);
        }
        s
    }

    fn sub_mod(&self, a: &BigUint, b: &BigUint) -> BigUint {
        if a.cmp_ref(b) != Ordering::Less {
            a.sub_ref(b)
        } else {
            self.m.sub_ref(b).add_ref(a)
        }
    }

    // Exact floor((c << 1024) / m) in O(17 * k) schoolbook time (zero NTTs!)
    fn divmod_shl_bits(&self, c: &BigUint, shift_bits: usize) -> BigUint {
        assert!(shift_bits % 64 == 0);
        assert!(c.cmp_ref(&self.m) == Ordering::Less);
        if c.is_zero() {
            return BigUint::zero();
        }
        let s_limbs = shift_bits / 64;
        let x = c.shl_limbs(s_limbs);
        if self.k == 1 {
            let m0 = self.m.limbs[0] as u128;
            let mut q_limbs = vec![0u64; x.limbs.len()];
            let mut rem = 0u128;
            for i in (0..x.limbs.len()).rev() {
                let cur = (rem << 64) | (x.limbs[i] as u128);
                q_limbs[i] = (cur / m0) as u64;
                rem = cur % m0;
            }
            return BigUint::from_limbs(q_limbs);
        }
        let q1 = x.shr_limbs(self.k - 1);
        let q2 = q1.mul_schoolbook(&self.mu);
        let mut q = q2.shr_limbs(self.k + 1);
        let mut qm = q.mul_schoolbook(&self.m);
        let mut steps = 0usize;
        while qm.cmp_ref(&x) == Ordering::Greater {
            q.sub_assign_ref(&BigUint::from_u64(1));
            qm.sub_assign_ref(&self.m);
            steps += 1;
            assert!(steps <= 8);
        }
        loop {
            let rem = x.sub_ref(&qm);
            if rem.cmp_ref(&self.m) != Ordering::Less {
                q.add_assign_ref(&BigUint::from_u64(1));
                qm.add_assign_ref(&self.m);
                steps += 1;
                assert!(steps <= 8);
            } else {
                break;
            }
        }
        q
    }
}

fn big_pow_u64_exact_small(base: u64, exp: u64, cache: &NttCache, parallel: bool) -> BigUint {
    if exp == 0 {
        return BigUint::from_u64(1);
    }
    if exp == 1 {
        return BigUint::from_u64(base);
    }
    let mut res = BigUint::from_u64(1);
    let bit_len = 64 - exp.leading_zeros();
    for b in (0..bit_len).rev() {
        res = ntt_mul(&res, &res, cache, parallel).0;
        if ((exp >> b) & 1) == 1 {
            res = res.mul_u64(base);
        }
    }
    res
}

fn big_pow_mod_u64(base: u64, exp: u64, ctx: &BarrettCtx, cache: &NttCache, parallel: bool) -> BigUint {
    if exp == 0 {
        return BigUint::from_u64(1);
    }
    let m_bits = ctx.m.bit_length();
    if base <= 1024 {
        let max_bits_est = (exp as f64) * (base as f64).log2();
        if max_bits_est + 4.0 < m_bits as f64 {
            let exact = big_pow_u64_exact_small(base, exp, cache, parallel);
            if exact.cmp_ref(&ctx.m) == Ordering::Less {
                return exact;
            }
            return ctx.reduce(&exact, cache, parallel);
        }
    }
    let mut res = BigUint::from_u64(1);
    let bit_len = 64 - exp.leading_zeros();
    for b in (0..bit_len).rev() {
        if !res.is_zero() && (res.bit_length() * 2) < m_bits {
            res = ntt_mul(&res, &res, cache, parallel).0;
        } else {
            res = ctx.sqr_mod(&res, cache, parallel);
        }
        if ((exp >> b) & 1) == 1 {
            res = ctx.mul_u64_mod(&res, base, cache, parallel);
        }
    }
    res
}

fn big_pow_mod(base: &BigUint, exp: u64, ctx: &BarrettCtx, cache: &NttCache, parallel: bool) -> BigUint {
    if exp == 0 {
        return BigUint::from_u64(1);
    }
    let mut b = ctx.reduce(base, cache, parallel);
    let mut res = BigUint::from_u64(1);
    let mut e = exp;
    while e > 0 {
        if (e & 1) == 1 {
            res = ctx.mul_mod(&res, &b, cache, parallel);
        }
        e >>= 1;
        if e > 0 {
            b = ctx.sqr_mod(&b, cache, parallel);
        }
    }
    res
}

// Quadratic Hensel lifting for a^{-1} mod p^e
fn hensel_inv_prime_power(
    a: &BigUint,
    p: u64,
    e: u64,
    ctx_final: &BarrettCtx,
    cache: &NttCache,
    parallel: bool,
) -> BigUint {
    assert!(e >= 1);
    // Find largest e0 such that p^{e0} < 2^64
    let mut m0 = p as u128;
    let mut e0 = 1u64;
    while e0 < e {
        if let Some(nxt) = m0.checked_mul(p as u128) {
            if nxt < (1u128 << 64) {
                m0 = nxt;
                e0 += 1;
                continue;
            }
        }
        break;
    }
    let a0 = a.mod_u64(m0 as u64) as u128;
    let inv0 = mod_inv_u128(a0, m0) as u64;
    let mut x = BigUint::from_u64(inv0);
    if e0 == e {
        return x;
    }

    // Build exponent chain by halving from e down until <= e0
    let mut exps = Vec::new();
    let mut cur = e;
    while cur > e0 {
        exps.push(cur);
        cur = (cur + 1) >> 1;
    }
    exps.reverse();

    let mut cur_e = e0;
    let mut cur_p_pow = BigUint::from_u64(m0 as u64);
    let two = BigUint::from_u64(2);

    for (idx, &te) in exps.iter().enumerate() {
        let next_m = if te == e {
            ctx_final.m.clone()
        } else if idx == 0 && te < 2 * cur_e - 1 {
            big_pow_u64_exact_small(p, te, cache, parallel)
        } else {
            let mut sq = ntt_mul(&cur_p_pow, &cur_p_pow, cache, parallel).0;
            if te == 2 * cur_e - 1 {
                // Exact division by small prime p
                let mut q_limbs = vec![0u64; sq.limbs.len()];
                let mut rem = 0u128;
                let p128 = p as u128;
                for i in (0..sq.limbs.len()).rev() {
                    let v = (rem << 64) | (sq.limbs[i] as u128);
                    q_limbs[i] = (v / p128) as u64;
                    rem = v % p128;
                }
                assert!(rem == 0);
                sq = BigUint::from_limbs(q_limbs);
            } else {
                assert!(te == 2 * cur_e);
            }
            sq
        };

        if te == e {
            let a_red = ctx_final.reduce(a, cache, parallel);
            let ax = ctx_final.mul_mod(&a_red, &x, cache, parallel);
            let diff = ctx_final.sub_mod(&two, &ax);
            x = ctx_final.mul_mod(&x, &diff, cache, parallel);
            let chk = ctx_final.mul_mod(&a_red, &x, cache, parallel);
            assert!(chk == BigUint::from_u64(1), "Hensel inverse verification failed!");
        } else {
            let loc_ctx = BarrettCtx::new(next_m.clone(), cache, parallel);
            let a_red = loc_ctx.reduce(a, cache, parallel);
            let ax = loc_ctx.mul_mod(&a_red, &x, cache, parallel);
            let diff = loc_ctx.sub_mod(&two, &ax);
            x = loc_ctx.mul_mod(&x, &diff, cache, parallel);
        }
        cur_e = te;
        cur_p_pow = next_m;
    }
    x
}

// ---------------------------------------------------------------------------
// 3. Stirling Weights, Prime-Power Tables & Strict m <= 8 Guard
// ---------------------------------------------------------------------------

fn stirling2_u64(m: usize, b: usize) -> u64 {
    if m == 0 && b == 0 {
        return 1;
    }
    if m == 0 || b == 0 || b > m {
        return 0;
    }
    let mut dp = vec![0u64; b + 1];
    dp[0] = 1;
    for i in 1..=m {
        for j in (1..=i.min(b)).rev() {
            dp[j] = (j as u64) * dp[j] + dp[j - 1];
        }
        dp[0] = 0;
    }
    dp[b]
}

fn a_block_prime_powers(k: usize, m: usize) -> BTreeMap<u64, u64> {
    let mut pe = BTreeMap::new();
    for b in 1..=k.min(m) {
        let exp = stirling2_u64(m, b) << (m - b);
        let mut val = (2 * b + 1) as u64;
        let mut d = 3u64;
        while d * d <= val {
            if val % d == 0 {
                let mut cnt = 0u64;
                while val % d == 0 {
                    val /= d;
                    cnt += 1;
                }
                *pe.entry(d).or_insert(0) += cnt * exp;
            }
            d += 2;
        }
        if val > 1 {
            *pe.entry(val).or_insert(0) += exp;
        }
    }
    pe
}

fn a_block_le8(k: usize, m: usize, cache: &NttCache) -> BigUint {
    assert!(m <= 8, "Strict non-materialization firewall: m={} >= 9", m);
    if m <= 1 {
        return BigUint::from_u64(1);
    }
    let pe = a_block_prime_powers(k, m);
    let mut ans = BigUint::from_u64(1);
    for (p, exp) in pe {
        let pw = big_pow_u64_exact_small(p, exp, cache, false);
        ans = ntt_mul(&ans, &pw, cache, false).0;
    }
    ans
}

#[allow(dead_code)]
fn floor_log2_a(m: usize) -> usize {
    match m {
        9 => FLOOR_LOG2_A9,
        10 => FLOOR_LOG2_A10,
        11 => FLOOR_LOG2_A11,
        _ => panic!("floor_log2_a only defined for m >= 9"),
    }
}

#[allow(dead_code)]
fn u_block_mod_guarded(
    k: usize,
    m: usize,
    p_skip: u64,
    ctx: &BarrettCtx,
    cache: &NttCache,
    parallel: bool,
) -> BigUint {
    if m >= 9 {
        assert!(
            ctx.m.bit_length() < floor_log2_a(m),
            "Firewall violation: mod_bits={} >= floor_log2(A({},{}))={}",
            ctx.m.bit_length(),
            k,
            m,
            floor_log2_a(m)
        );
    }
    let pe = a_block_prime_powers(k, m);
    let mut ans = BigUint::from_u64(1);
    for (q, exp) in pe {
        if q == p_skip {
            continue;
        }
        let qpw = big_pow_mod_u64(q, exp, ctx, cache, parallel);
        ans = ctx.mul_mod(&ans, &qpw, cache, parallel);
    }
    ans
}

// Multiply an already-weighted accumulator `acc` by prime powers `pe` (excluding `p_skip`)
// WITHOUT ever forming isolated u_9, u_10, or u_11.
fn apply_pe_into_acc(
    mut acc: BigUint,
    pe: &BTreeMap<u64, u64>,
    p_skip: u64,
    ctx: &BarrettCtx,
    cache: &NttCache,
    parallel: bool,
) -> BigUint {
    if acc.is_zero() {
        return acc;
    }
    for (&q, &exp) in pe {
        if q == p_skip || exp == 0 {
            continue;
        }
        let qpw = big_pow_mod_u64(q, exp, ctx, cache, parallel);
        acc = ctx.mul_mod(&acc, &qpw, cache, parallel);
    }
    acc
}

// ---------------------------------------------------------------------------
// 4. Colex Orderly Graph Orbits (1-WL + IR) & (12, 11) Clique-Shadow Aggregator
// ---------------------------------------------------------------------------

fn perm_slice_next(p: &mut [usize]) -> bool {
    if p.len() <= 1 {
        return false;
    }
    let mut i = p.len() - 1;
    while i > 0 && p[i - 1] >= p[i] {
        i -= 1;
    }
    if i == 0 {
        return false;
    }
    let mut j = p.len() - 1;
    while p[j] <= p[i - 1] {
        j -= 1;
    }
    p.swap(i - 1, j);
    p[i..].reverse();
    true
}

fn mask_from_order(nc: usize, adj: &[u16], order: &[usize]) -> u64 {
    let mut cur = 0u64;
    let mut idx = 0u32;
    for j in 1..nc {
        let aj = adj[order[j]];
        for i in 0..j {
            if ((aj >> order[i]) & 1) != 0 {
                cur |= 1u64 << idx;
            }
            idx += 1;
        }
    }
    cur
}

fn refine_wl(nc: usize, adj: &[u16], col: &mut [u8]) -> Option<Vec<usize>> {
    let mut sigs = [0u64; 10];
    loop {
        for u in 0..nc {
            let mut au = adj[u];
            let mut s = (col[u] as u64) << 40;
            while au != 0 {
                let v = au.trailing_zeros() as usize;
                s += 1u64 << (4 * (col[v] as u32));
                au &= au - 1;
            }
            sigs[u] = s;
        }
        let mut order: Vec<usize> = (0..nc).collect();
        order.sort_unstable_by_key(|&u| sigs[u]);
        let mut uniq_cnt = 1usize;
        for w in 1..nc {
            if sigs[order[w]] != sigs[order[w - 1]] {
                uniq_cnt += 1;
            }
        }
        if uniq_cnt == nc {
            return Some(order);
        }
        let mut new_col = [0u8; 10];
        let mut cid = 0u8;
        new_col[order[0]] = 0;
        for w in 1..nc {
            if sigs[order[w]] != sigs[order[w - 1]] {
                cid += 1;
            }
            new_col[order[w]] = cid;
        }
        let mut changed = false;
        for u in 0..nc {
            if new_col[u] != col[u] {
                changed = true;
                col[u] = new_col[u];
            }
        }
        if !changed {
            return None;
        }
    }
}

fn ir_search(nc: usize, adj: &[u16], col_in: &[u8], fact: &[u64]) -> (u64, u64) {
    let mut col = [0u8; 10];
    col[..nc].copy_from_slice(&col_in[..nc]);
    if let Some(order) = refine_wl(nc, adj, &mut col) {
        return (mask_from_order(nc, adj, &order), 1);
    }
    let mut max_c = 0u8;
    for &c in &col[..nc] {
        max_c = max_c.max(c);
    }
    let mut groups: Vec<Vec<usize>> = vec![Vec::new(); (max_c as usize) + 1];
    for u in 0..nc {
        groups[col[u] as usize].push(u);
    }
    groups.retain(|g| !g.is_empty());

    let mut prod_sz = 1u64;
    for g in &groups {
        prod_sz = prod_sz.saturating_mul(fact[g.len()]);
    }
    if prod_sz <= 24 {
        // Direct cartesian product of group permutations
        let mut cur_perms: Vec<Vec<usize>> = groups
            .iter()
            .map(|g| {
                let mut sg = g.clone();
                sg.sort_unstable();
                sg
            })
            .collect();
        let mut best = u64::MAX;
        let mut aut = 0u64;
        fn rec_prod(
            gi: usize,
            nc: usize,
            adj: &[u16],
            groups: &mut [Vec<usize>],
            perm: &mut Vec<usize>,
            best: &mut u64,
            aut: &mut u64,
        ) {
            if gi == groups.len() {
                let c = mask_from_order(nc, adj, perm);
                if c < *best {
                    *best = c;
                    *aut = 1;
                } else if c == *best {
                    *aut += 1;
                }
                return;
            }
            let base_len = perm.len();
            let mut g = groups[gi].clone();
            g.sort_unstable();
            loop {
                perm.truncate(base_len);
                perm.extend_from_slice(&g);
                rec_prod(gi + 1, nc, adj, groups, perm, best, aut);
                if !perm_slice_next(&mut g) {
                    break;
                }
            }
            perm.truncate(base_len);
        }
        let mut perm = Vec::with_capacity(nc);
        rec_prod(0, nc, adj, &mut cur_perms, &mut perm, &mut best, &mut aut);
        return (best, aut);
    }

    let tg_idx = (0..groups.len())
        .filter(|&i| groups[i].len() >= 2)
        .min_by_key(|&i| groups[i].len())
        .unwrap();
    let mut best = u64::MAX;
    let mut aut = 0u64;
    let next_c = max_c + 1;
    for &v in &groups[tg_idx] {
        let mut ncol = col;
        ncol[v] = next_c;
        let (c, sub_aut) = ir_search(nc, adj, &ncol, fact);
        if c < best {
            best = c;
            aut = sub_aut;
        } else if c == best {
            aut += sub_aut;
        }
    }
    (best, aut)
}

fn canon_and_aut_ir(nc: usize, adj: &[u16], fact: &[u64]) -> (u64, u64) {
    let mut col = [0u8; 10];
    let mut seen_deg = 0u32;
    let mut all_distinct = true;
    for u in 0..nc {
        let d = adj[u].count_ones() as u8;
        col[u] = d;
        if ((seen_deg >> d) & 1) != 0 {
            all_distinct = false;
        }
        seen_deg |= 1u32 << d;
    }
    if all_distinct {
        let mut order: Vec<usize> = (0..nc).collect();
        order.sort_unstable_by_key(|&u| col[u]);
        return (mask_from_order(nc, adj, &order), 1);
    }
    ir_search(nc, adj, &col, fact)
}

#[derive(Clone)]
struct GraphOrbit {
    mask: u64,
    adj: [u16; 10],
    edges: u32,
    orb_size: u64,
}

fn decode_adj(nc: usize, mask: u64) -> [u16; 10] {
    let mut adj = [0u16; 10];
    let mut idx = 0u32;
    for j in 1..nc {
        for i in 0..j {
            if ((mask >> idx) & 1) != 0 {
                adj[i] |= 1u16 << j;
                adj[j] |= 1u16 << i;
            }
            idx += 1;
        }
    }
    adj
}

fn gen_orbits_max_edges(nv: usize, max_edges: u32) -> Vec<GraphOrbit> {
    if nv == 0 {
        return vec![GraphOrbit {
            mask: 0,
            adj: [0; 10],
            edges: 0,
            orb_size: 1,
        }];
    }
    if nv == 1 {
        return vec![GraphOrbit {
            mask: 0,
            adj: [0; 10],
            edges: 0,
            orb_size: 1,
        }];
    }
    let mut fact = [1u64; 11];
    for i in 1..=10 {
        fact[i] = fact[i - 1] * (i as u64);
    }
    let mut cur_reps = vec![GraphOrbit {
        mask: 0,
        adj: [0; 10],
        edges: 0,
        orb_size: 1,
    }];
    for nc in 2..=nv {
        let fnc = fact[nc];
        let mut map: HashMap<u64, GraphOrbit> = HashMap::new();
        for rep in &cur_reps {
            if rep.edges > max_edges {
                continue;
            }
            let mut degs = [0u32; 10];
            let mut min_d = 99u32;
            for i in 0..(nc - 1) {
                let d = rep.adj[i].count_ones();
                degs[i] = d;
                if d < min_d {
                    min_d = d;
                }
            }
            let md = min_d + 1;
            for ext in 0u16..(1u16 << (nc - 1)) {
                let dn = ext.count_ones();
                if rep.edges + dn > max_edges || dn > md {
                    continue;
                }
                let mut ok = true;
                for i in 0..(nc - 1) {
                    if dn > degs[i] + (((ext >> i) & 1) as u32) {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    continue;
                }
                let mut nadj = rep.adj;
                for i in 0..(nc - 1) {
                    if ((ext >> i) & 1) != 0 {
                        nadj[i] |= 1u16 << (nc - 1);
                    }
                }
                nadj[nc - 1] = ext;
                let (can, aut) = canon_and_aut_ir(nc, &nadj, &fact);
                map.entry(can).or_insert_with(|| GraphOrbit {
                    mask: can,
                    adj: decode_adj(nc, can),
                    edges: can.count_ones(),
                    orb_size: fnc / aut,
                });
            }
        }
        cur_reps = map.into_values().collect();
    }
    cur_reps
}

fn comb_u64(n: usize, k: usize) -> u64 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut num = 1u64;
    for i in 0..k {
        num = num * ((n - i) as u64) / ((i + 1) as u64);
    }
    num
}

fn k_j_bound(m: usize, j: usize) -> usize {
    let mut x = 0usize;
    while x * (x + 1) / 2 <= m {
        x += 1;
    }
    let y = m - x * (x - 1) / 2;
    let c1 = comb_u64(x, j) as usize;
    let c2 = if j >= 1 { comb_u64(y, j - 1) as usize } else { 0 };
    c1 + c2
}

// Fast exact bipartite polynomial: sum_{U' subset U} x^{|U'|} y^{|free_R(U')|}
// Returns Vec<((u8 uc, u8 ha), u64 mult)>
fn bip_dp_2var(u_disj: &[u64], r_all_mask: u64) -> Vec<((u8, u8), u64)> {
    let nu = u_disj.len();
    let mut union_disj = 0u64;
    for &d in u_disj {
        union_disj |= d;
    }
    let r_act_mask = r_all_mask & union_disj;
    let iso_r = (r_all_mask & !r_act_mask).count_ones() as u8;
    if nu == 0 || r_act_mask == 0 {
        let mut out = Vec::with_capacity(nu + 1);
        for uc in 0..=nu {
            out.push(((uc as u8, iso_r), comb_u64(nu, uc)));
        }
        return out;
    }
    if nu <= 15 {
        let na_act = r_act_mask.count_ones() as u8;
        let mut kill_dp = vec![0u64; 1usize << nu];
        for i in 0..nu {
            let bit = 1usize << i;
            let dm = u_disj[i] & r_act_mask;
            for m in 0..bit {
                kill_dp[bit | m] = kill_dp[m] | dm;
            }
        }
        let mut map: BTreeMap<(u8, u8), u64> = BTreeMap::new();
        for m in 0..(1usize << nu) {
            let ha = iso_r + na_act - (kill_dp[m].count_ones() as u8);
            let uc = m.count_ones() as u8;
            *map.entry((uc, ha)).or_insert(0) += 1;
        }
        return map.into_iter().collect();
    }

    // Greedy frontier DP for 16 <= nu <= 35 (r_act_mask fits in u64!)
    let mut u_act = Vec::new();
    for &d in u_disj {
        let dm = d & r_act_mask;
        if dm != 0 {
            u_act.push(dm);
        }
    }
    let iso_u = nu - u_act.len();
    let nu_act = u_act.len();

    let mut r_verts = Vec::new();
    let mut tmp = r_act_mask;
    while tmp != 0 {
        let bit = tmp.trailing_zeros() as usize;
        r_verts.push(bit);
        tmp &= tmp - 1;
    }

    let mut r_deg = [0usize; 64];
    for &dm in &u_act {
        let mut tm = dm;
        while tm != 0 {
            let j = tm.trailing_zeros() as usize;
            r_deg[j] += 1;
            tm &= tm - 1;
        }
    }

    let mut rem_u = vec![true; nu_act];
    let mut order = Vec::with_capacity(nu_act);
    let mut active_r_mask = 0u64;
    for _ in 0..nu_act {
        let mut best_v = 0usize;
        let mut best_key = (i32::MAX, usize::MAX);
        for v in 0..nu_act {
            if !rem_u[v] {
                continue;
            }
            let dm = u_act[v];
            let mut add_cost = 0i32;
            let mut rem_gain = 0i32;
            let mut tm = dm;
            while tm != 0 {
                let j = tm.trailing_zeros() as usize;
                if ((active_r_mask >> j) & 1) == 0 && r_deg[j] > 1 {
                    add_cost += 1;
                }
                if r_deg[j] == 1 {
                    rem_gain += 1;
                }
                tm &= tm - 1;
            }
            let key = (add_cost - rem_gain, dm.count_ones() as usize);
            if key < best_key {
                best_key = key;
                best_v = v;
            }
        }
        order.push(best_v);
        rem_u[best_v] = false;
        let mut tm = u_act[best_v];
        while tm != 0 {
            let j = tm.trailing_zeros() as usize;
            r_deg[j] -= 1;
            if r_deg[j] == 0 {
                active_r_mask &= !(1u64 << j);
            } else {
                active_r_mask |= 1u64 << j;
            }
            tm &= tm - 1;
        }
    }

    let mut fp = [usize::MAX; 64];
    let mut lp = [0usize; 64];
    for (t, &v) in order.iter().enumerate() {
        let mut tm = u_act[v];
        while tm != 0 {
            let j = tm.trailing_zeros() as usize;
            if fp[j] == usize::MAX {
                fp[j] = t;
            }
            lp[j] = t;
            tm &= tm - 1;
        }
    }

    let mut dp: HashMap<u64, HashMap<u16, u64>> = HashMap::new();
    let mut init = HashMap::new();
    init.insert(0u16, 1u64);
    dp.insert(0u64, init);

    for (t, &v) in order.iter().enumerate() {
        let mut aa = 0u64;
        let mut fm = 0u64;
        for &j in &r_verts {
            if fp[j] <= t && t < lp[j] {
                aa |= 1u64 << j;
            }
            if lp[j] == t {
                fm |= 1u64 << j;
            }
        }
        let am = u_act[v];
        let fc = fm.count_ones() as u8;
        let mut nxt: HashMap<u64, HashMap<u16, u64>> = HashMap::with_capacity(dp.len() * 2);
        for (s, poly) in dp {
            let k1 = (s & fm).count_ones() as u8;
            let df1 = fc - k1;
            let ns1 = s & aa;
            let e1 = nxt.entry(ns1).or_insert_with(HashMap::new);
            for (&k_uh, &cnt) in &poly {
                let uc = (k_uh >> 8) as u8;
                let ha = (k_uh & 0xff) as u8 + df1;
                let nk = ((uc as u16) << 8) | (ha as u16);
                *e1.entry(nk).or_insert(0) += cnt;
            }

            let s2 = s | am;
            let k2 = (s2 & fm).count_ones() as u8;
            let df2 = fc - k2;
            let ns2 = s2 & aa;
            let e2 = nxt.entry(ns2).or_insert_with(HashMap::new);
            for (&k_uh, &cnt) in &poly {
                let uc = (k_uh >> 8) as u8 + 1;
                let ha = (k_uh & 0xff) as u8 + df2;
                let nk = ((uc as u16) << 8) | (ha as u16);
                *e2.entry(nk).or_insert(0) += cnt;
            }
        }
        dp = nxt;
    }

    let final_poly = dp.remove(&0u64).unwrap_or_default();
    let mut out: BTreeMap<(u8, u8), u64> = BTreeMap::new();
    for (k_uh, cnt) in final_poly {
        let uc = (k_uh >> 8) as usize;
        let ha = (k_uh & 0xff) as u8 + iso_r;
        if iso_u == 0 {
            *out.entry((uc as u8, ha)).or_insert(0) += cnt;
        } else {
            for iu in 0..=iso_u {
                *out.entry(((uc + iu) as u8, ha)).or_insert(0) += cnt * comb_u64(iso_u, iu);
            }
        }
    }
    out.into_iter().collect()
}

// Key capturing ALL varying layer exponents inside a fixed (r, m) class:
// (e_a4, e_w4, e_a5, e_w5, z_cnt, e_w7, e_7, e_8)
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
struct MonoKey {
    e_a4: u16,
    e_w4: u16,
    e_a5: u16,
    e_w5: u16,
    z_cnt: u16,
    e_w7: u16,
    e_7: u16,
    e_8: u16,
}

fn extract_cliques(t: usize, adj: &[u16; 10]) -> [Vec<u16>; 8] {
    let mut clq: [Vec<u16>; 8] = Default::default();
    if t == 0 {
        return clq;
    }
    // Singletons
    for u in 0..t {
        clq[1].push(1u16 << u);
    }
    for sz in 2..=7 {
        if sz > t {
            break;
        }
        let mut next = Vec::new();
        for &m in &clq[sz - 1] {
            let max_v = 15 - m.leading_zeros() as usize;
            let mut common = (1u16 << t) - 1;
            let mut tmp = m;
            while tmp != 0 {
                let u = tmp.trailing_zeros() as usize;
                common &= adj[u];
                tmp &= tmp - 1;
            }
            let mut cand = common >> (max_v + 1);
            let base_shift = max_v + 1;
            while cand != 0 {
                let off = cand.trailing_zeros() as usize;
                next.push(m | (1u16 << (base_shift + off)));
                cand &= cand - 1;
            }
        }
        clq[sz] = next;
    }
    clq
}

#[allow(dead_code)]
fn process_standard_orbit(
    r: usize,
    m: usize,
    orb_mult: u128,
    adj_h: &[u16; 10],
    out_map: &mut HashMap<MonoKey, u128>,
) {
    let t = 11 - r;
    let clq = extract_cliques(t, adj_h);
    assert!(clq[7].is_empty(), "process_standard_orbit called on K7 orbit!");
    let k3 = &clq[3];
    let k4 = &clq[4];
    let k5 = &clq[5];
    let k6 = &clq[6];
    let h3 = k3.len();
    assert!(h3 <= 56 && k4.len() <= 35 && k5.len() <= 16 && k6.len() <= 2);

    // Precompute containment masks
    let k3_of_k4: Vec<u64> = k4
        .iter()
        .map(|&c4| {
            let mut m3 = 0u64;
            for (i, &c3) in k3.iter().enumerate() {
                if (c3 & c4) == c3 {
                    m3 |= 1u64 << i;
                }
            }
            m3
        })
        .collect();

    let k3_of_k5: Vec<u64> = k5
        .iter()
        .map(|&c5| {
            let mut m3 = 0u64;
            for (i, &c3) in k3.iter().enumerate() {
                if (c3 & c5) == c3 {
                    m3 |= 1u64 << i;
                }
            }
            m3
        })
        .collect();
    let k4_of_k5: Vec<u64> = k5
        .iter()
        .map(|&c5| {
            let mut m4 = 0u64;
            for (i, &c4) in k4.iter().enumerate() {
                if (c4 & c5) == c4 {
                    m4 |= 1u64 << i;
                }
            }
            m4
        })
        .collect();

    let k3_of_k6: Vec<u64> = k6
        .iter()
        .map(|&c6| {
            let mut m3 = 0u64;
            for (i, &c3) in k3.iter().enumerate() {
                if (c3 & c6) == c3 {
                    m3 |= 1u64 << i;
                }
            }
            m3
        })
        .collect();
    let k4_of_k6: Vec<u64> = k6
        .iter()
        .map(|&c6| {
            let mut m4 = 0u64;
            for (i, &c4) in k4.iter().enumerate() {
                if (c4 & c6) == c4 {
                    m4 |= 1u64 << i;
                }
            }
            m4
        })
        .collect();
    let k5_of_k6: Vec<u32> = k6
        .iter()
        .map(|&c6| {
            let mut m5 = 0u32;
            for (i, &c5) in k5.iter().enumerate() {
                if (c5 & c6) == c5 {
                    m5 |= 1u32 << i;
                }
            }
            m5
        })
        .collect();

    let all_k3 = if k3.len() == 64 { u64::MAX } else { (1u64 << k3.len()) - 1 };

    // Deduplicate (d3_mask, d4_mask, z_cnt, y6_cnt, f5_forced_nothing) per orbit
    let mut agg_masks: HashMap<(u64, u64, u16, u16), u64> = HashMap::new();
    for m6 in 0..(1usize << k6.len()) {
        let mut d3_6 = 0u64;
        let mut d4_6 = 0u64;
        let mut f5_m = 0u32;
        for i in 0..k6.len() {
            if ((m6 >> i) & 1) != 0 {
                d3_6 |= k3_of_k6[i];
                d4_6 |= k4_of_k6[i];
                f5_m |= k5_of_k6[i];
            }
        }
        let y6_cnt = m6.count_ones() as u16;
        let mut rem_k5 = Vec::with_capacity(k5.len());
        for i in 0..k5.len() {
            if ((f5_m >> i) & 1) == 0 {
                rem_k5.push(i);
            }
        }
        for m5 in 0..(1usize << rem_k5.len()) {
            let mut d3 = d3_6;
            let mut d4 = d4_6;
            for (bi, &k5i) in rem_k5.iter().enumerate() {
                if ((m5 >> bi) & 1) != 0 {
                    d3 |= k3_of_k5[k5i];
                    d4 |= k4_of_k5[k5i];
                }
            }
            let z_cnt = m5.count_ones() as u16;
            *agg_masks.entry((d3, d4, z_cnt, y6_cnt)).or_insert(0) += 1;
        }
    }

    for ((d3_m, d4_m, z_cnt, y6_cnt), inner_mult) in agg_masks {
        let d3 = d3_m.count_ones() as usize;
        let d4 = d4_m.count_ones() as usize;
        let rem_k3_mask = all_k3 & !d3_m;
        let rem_k3_cnt = h3 - d3;
        let mut u_disj = Vec::with_capacity(k4.len() - d4);
        for (i, &c4_k3) in k3_of_k4.iter().enumerate() {
            if ((d4_m >> i) & 1) == 0 {
                u_disj.push(c4_k3 & rem_k3_mask);
            }
        }
        let poly = bip_dp_2var(&u_disj, rem_k3_mask);
        let mult_base = orb_mult * (inner_mult as u128);
        let e_7 = (d4 as u16) - y6_cnt; // d6 = y6_cnt since y7 = 0
        let e_a4 = (165 - h3) as u16;

        for ((uc, ha), mc) in poly {
            let uc_u = uc as usize;
            let ha_u = ha as usize;
            let bx = rem_k3_cnt - ha_u;
            let base_e8 = d3 + bx;
            let e_a5 = (330 - d4 - uc_u) as u16;
            for j in 0..=ha_u {
                let c_bin = comb_u64(ha_u, j) as u128;
                let e_8 = (base_e8 + ha_u - j) as u16;
                let e_w4 = j as u16;
                let key = MonoKey {
                    e_a4,
                    e_w4,
                    e_a5,
                    e_w5: y6_cnt,
                    z_cnt,
                    e_w7: uc_u as u16,
                    e_7,
                    e_8,
                };
                *out_map.entry(key).or_insert(0) += mult_base * (mc as u128) * c_bin;
            }
        }
    }
    let _ = m;
}

// Compute the canonical S_7-reduced inner polynomial on K_7 (shared by BOTH K_7 orbits at r = 3, m = 21, 22!)
fn compute_k7_shared_poly(cache_stats: &mut usize) -> HashMap<MonoKey, u128> {
    let mut out_map: HashMap<MonoKey, u128> = HashMap::new();
    let h3 = 35usize;
    let e_a4 = (165 - h3) as u16;

    // Case 1: Y_7 = {K_7} (1 choice):
    // d7=1, f6=7, y6=0, d6=7, z=0, d4=35, d3=35, rem_k4=0, rem_k3=0 -> uc=0, ha=0
    {
        let key = MonoKey {
            e_a4,
            e_w4: 1,
            e_a5: (330 + 7 - 35) as u16, // 302
            e_w5: 0,
            z_cnt: 0,
            e_w7: 0,
            e_7: (35 - 7) as u16, // 28
            e_8: (35 - 1) as u16, // 34
        };
        *out_map.entry(key).or_insert(0) += 1;
        *cache_stats += 1;
    }

    // Precompute all 3-subsets and 4-subsets of [7]
    let mut k3 = Vec::with_capacity(35);
    for a in 0..7 {
        for b in (a + 1)..7 {
            for c in (b + 1)..7 {
                k3.push((1u16 << a) | (1u16 << b) | (1u16 << c));
            }
        }
    }
    let mut k4 = Vec::with_capacity(35);
    for a in 0..7 {
        for b in (a + 1)..7 {
            for c in (b + 1)..7 {
                for d in (c + 1)..7 {
                    k4.push((1u16 << a) | (1u16 << b) | (1u16 << c) | (1u16 << d));
                }
            }
        }
    }

    // Case 2: Y_7 = empty, |Y_6| = s in 0..=7, omitting A = {7-s..6} (V = [0..7-s] of size v = 7 - s).
    // A clique c3/c4 is covered by Y_6 iff (c & a_mask) != a_mask; an uncovered c5 contains all of A,
    // so c5 = [7] \ e for an edge e of K_v on [0..v] -> exact S_v graph orbits (total 1,254 subcases)!
    let k3_of_k4: Vec<u64> = k4
        .iter()
        .map(|&c4| {
            let mut m3 = 0u64;
            for (i, &c3) in k3.iter().enumerate() {
                if (c3 & c4) == c3 {
                    m3 |= 1u64 << i;
                }
            }
            m3
        })
        .collect();
    let all_k3 = (1u64 << 35) - 1;
    let full7 = 127u16;

    for s in 0..=7usize {
        let v = 7 - s;
        let y6_mult = comb_u64(7, s) as u128;
        let a_mask = full7 ^ ((1u16 << v) - 1);
        let mut base_d3_m = 0u64;
        for (i, &c3) in k3.iter().enumerate() {
            if (c3 & a_mask) != a_mask {
                base_d3_m |= 1u64 << i;
            }
        }
        let mut base_d4_m = 0u64;
        for (i, &c4) in k4.iter().enumerate() {
            if (c4 & a_mask) != a_mask {
                base_d4_m |= 1u64 << i;
            }
        }

        // Remaining 5-subsets containing all of A = complements of edges of K_v on [0..v]
        let mut z_orbits: Vec<(Vec<u16>, u128)> = Vec::new();
        if v <= 1 {
            z_orbits.push((Vec::new(), 1));
        } else {
            let max_e = (v * (v - 1) / 2) as u32;
            let g_orbs = gen_orbits_max_edges(v, max_e);
            let mut edges_v = Vec::with_capacity(max_e as usize);
            for j in 1..v {
                for i in 0..j {
                    edges_v.push((1u16 << i) | (1u16 << j));
                }
            }
            for go in g_orbs {
                let mut z_vec = Vec::with_capacity(go.edges as usize);
                for ei in 0..(max_e as usize) {
                    if ((go.mask >> ei) & 1) != 0 {
                        z_vec.push(full7 ^ edges_v[ei]);
                    }
                }
                z_orbits.push((z_vec, go.orb_size as u128));
            }
        }

        for (z_vec, z_orb_mult) in z_orbits {
            *cache_stats += 1;
            let mut d3_m = base_d3_m;
            let mut d4_m = base_d4_m;
            for &c5 in &z_vec {
                for (i, &c3) in k3.iter().enumerate() {
                    if (c3 & c5) == c3 {
                        d3_m |= 1u64 << i;
                    }
                }
                for (i, &c4) in k4.iter().enumerate() {
                    if (c4 & c5) == c4 {
                        d4_m |= 1u64 << i;
                    }
                }
            }
            let d3 = d3_m.count_ones() as usize;
            let d4 = d4_m.count_ones() as usize;
            let rem_k3_mask = all_k3 & !d3_m;
            let rem_k3_cnt = h3 - d3;
            let mut u_disj = Vec::with_capacity(35 - d4);
            for (i, &c4_k3) in k3_of_k4.iter().enumerate() {
                if ((d4_m >> i) & 1) == 0 {
                    u_disj.push(c4_k3 & rem_k3_mask);
                }
            }
            let poly = bip_dp_2var(&u_disj, rem_k3_mask);
            let mult_base = y6_mult * z_orb_mult;
            let e_7 = (d4 - s) as u16;
            let e_a5 = (330 - d4) as u16;
            let z_cnt = z_vec.len() as u16;

            for ((uc, ha), mc) in poly {
                let uc_u = uc as usize;
                let ha_u = ha as usize;
                let bx = rem_k3_cnt - ha_u;
                let base_e8 = d3 + bx;
                for j in 0..=ha_u {
                    let c_bin = comb_u64(ha_u, j) as u128;
                    let key = MonoKey {
                        e_a4,
                        e_w4: j as u16,
                        e_a5: e_a5 - (uc_u as u16),
                        e_w5: s as u16,
                        z_cnt,
                        e_w7: uc_u as u16,
                        e_7,
                        e_8: (base_e8 + ha_u - j) as u16,
                    };
                    *out_map.entry(key).or_insert(0) += mult_base * (mc as u128) * c_bin;
                }
            }
        }
    }
    out_map
}

// ---------------------------------------------------------------------------
// 5. Class Evaluator (Zero Materialization for m >= 9, Nested Horner in a_6..a_8 & p)
// ---------------------------------------------------------------------------

struct SmallBlockMod {
    a_pows: Vec<Vec<BigUint>>, // a_pows[m][e] = a_m^e mod M (for m in 6..=8)
    #[allow(dead_code)]
    w4_pows: Vec<BigUint>,
    #[allow(dead_code)]
    w5_pows: Vec<BigUint>,
    w6_pows: Vec<BigUint>,
    w7_pows: Vec<BigUint>,
}

fn build_small_powers(
    a_le8: &[BigUint],
    max_a4: usize,
    max_w4: usize,
    max_a5: usize,
    max_w5: usize,
    max_a6: usize,
    max_w6: usize,
    max_a7: usize,
    max_w7: usize,
    max_a8: usize,
    ctx: &BarrettCtx,
    cache: &NttCache,
    parallel: bool,
) -> SmallBlockMod {
    let make_pows = |base: &BigUint, lim: usize| -> Vec<BigUint> {
        if lim == 0 {
            return Vec::new();
        }
        let b_red = ctx.reduce(base, cache, parallel);
        let mut out = Vec::with_capacity(lim + 1);
        out.push(ctx.reduce(&BigUint::from_u64(1), cache, parallel));
        for i in 1..=lim {
            let nxt = if i == 1 {
                b_red.clone()
            } else {
                ctx.mul_mod(&out[i - 1], &b_red, cache, parallel)
            };
            out.push(nxt);
        }
        out
    };
    let w4 = a_le8[4].sub_ref(&BigUint::from_u64(1));
    let w5 = a_le8[5].sub_ref(&BigUint::from_u64(1));
    let w6 = a_le8[6].sub_ref(&BigUint::from_u64(1));
    let w7 = a_le8[7].sub_ref(&BigUint::from_u64(1));
    let mut a_pows = vec![Vec::new(); 9];
    a_pows[4] = make_pows(&a_le8[4], max_a4);
    a_pows[5] = make_pows(&a_le8[5], max_a5);
    a_pows[6] = make_pows(&a_le8[6], max_a6);
    a_pows[7] = make_pows(&a_le8[7], max_a7);
    a_pows[8] = make_pows(&a_le8[8], max_a8);
    SmallBlockMod {
        a_pows,
        w4_pows: make_pows(&w4, max_w4),
        w5_pows: make_pows(&w5, max_w5),
        w6_pows: make_pows(&w6, max_w6),
        w7_pows: make_pows(&w7, max_w7),
    }
}

fn v_p_rm(r: usize, m: usize, p: u64, vp_tbl: &[BTreeMap<u64, u64>]) -> u64 {
    let mr = (11 - r) * (10 - r) / 2;
    let k3 = k_j_bound(m, 3) as u64;
    let k4 = k_j_bound(m, 4) as u64;
    let k5 = k_j_bound(m, 5) as u64;
    let vp = |mm: usize| *vp_tbl[mm].get(&p).unwrap_or(&0);
    ((11 - r) as u64) * vp(10)
        + (m as u64) * vp(9)
        + ((55 - mr) as u64) * vp(3)
        + (165 - k3) * vp(4)
        + (330 - k4) * vp(5)
        + (462 - k5) * vp(6)
}

fn eval_class_inner_mod(
    r: usize,
    m: usize,
    p: u64,
    e_rem: u64,
    terms: &HashMap<MonoKey, u128>,
    a_le8: &[BigUint],
    vp_tbl: &[BTreeMap<u64, u64>],
    ctx: &BarrettCtx,
    cache: &NttCache,
    parallel: bool,
) -> BigUint {
    if e_rem == 0 || terms.is_empty() {
        return BigUint::zero();
    }
    let k3 = k_j_bound(m, 3) as u16;
    let k4 = k_j_bound(m, 4) as u16;
    let k5 = k_j_bound(m, 5) as u16;
    let base_a4 = 165 - k3;
    let base_a5 = 330 - k4;
    let vp = |mm: usize| *vp_tbl[mm].get(&p).unwrap_or(&0);
    let (v4, v5, v6, v7, v8) = (vp(4), vp(5), vp(6), vp(7), vp(8));

    let mut max_ra4 = 0usize;
    let mut max_w4 = 0usize;
    let mut max_ra5 = 0usize;
    let mut max_w5 = 0usize;
    let mut max_z = 0usize;
    let mut max_w7 = 0usize;
    let mut max_e7 = 0usize;
    let mut max_e8 = 0usize;

    // Group surviving terms by e_8 -> e_7 -> z_cnt -> ew7 -> (ra5, ew5) -> Vec<(ra4, ew4, mult)>
    type Inner4Vec = Vec<(usize, usize, u128)>;
    type Map5 = BTreeMap<(usize, usize), Inner4Vec>;
    type Map7 = BTreeMap<usize, Map5>;
    let mut by_87z: BTreeMap<u16, BTreeMap<u16, BTreeMap<u16, Map7>>> = BTreeMap::new();
    for (&mk, &mult) in terms {
        if mult == 0 {
            continue;
        }
        let ra4 = (mk.e_a4 - base_a4) as usize;
        let ra5 = (mk.e_a5 - base_a5) as usize;
        let ra6 = (k5 - mk.z_cnt) as usize;
        let v_extra = (mk.e_8 as u64) * v8
            + (mk.e_7 as u64) * v7
            + (ra6 as u64) * v6
            + (ra5 as u64) * v5
            + (ra4 as u64) * v4;
        if v_extra >= e_rem {
            continue;
        }
        max_ra4 = max_ra4.max(ra4);
        max_w4 = max_w4.max(mk.e_w4 as usize);
        max_ra5 = max_ra5.max(ra5);
        max_w5 = max_w5.max(mk.e_w5 as usize);
        max_z = max_z.max(mk.z_cnt as usize);
        max_w7 = max_w7.max(mk.e_w7 as usize);
        max_e7 = max_e7.max(mk.e_7 as usize);
        max_e8 = max_e8.max(mk.e_8 as usize);
        by_87z
            .entry(mk.e_8)
            .or_default()
            .entry(mk.e_7)
            .or_default()
            .entry(mk.z_cnt)
            .or_default()
            .entry(mk.e_w7 as usize)
            .or_default()
            .entry((ra5, mk.e_w5 as usize))
            .or_default()
            .push((ra4, mk.e_w4 as usize, mult));
    }

    if by_87z.is_empty() {
        return BigUint::zero();
    }

    // Build exact small unreduced powers for a4, w4, a5, w5 (always <= ~400 limbs total),
    // and modular powers ONLY for a6, w6, a7, w7, a8!
    let make_exact_pows = |base: &BigUint, lim: usize| -> Vec<BigUint> {
        let mut out = Vec::with_capacity(lim + 1);
        out.push(BigUint::from_u64(1));
        for i in 1..=lim {
            if i == 1 {
                out.push(base.clone());
            } else {
                out.push(ntt_mul(&out[i - 1], base, cache, false).0);
            }
        }
        out
    };
    let w4 = a_le8[4].sub_ref(&BigUint::from_u64(1));
    let w5 = a_le8[5].sub_ref(&BigUint::from_u64(1));
    let ex_a4 = make_exact_pows(&a_le8[4], max_ra4);
    let ex_w4 = make_exact_pows(&w4, max_w4);
    let ex_a5 = make_exact_pows(&a_le8[5], max_ra5);
    let ex_w5 = make_exact_pows(&w5, max_w5);

    let pw = build_small_powers(
        a_le8,
        0,
        0,
        0,
        0,
        k5 as usize,
        max_z,
        max_e7,
        max_w7,
        max_e8,
        ctx,
        cache,
        parallel,
    );

    let mut tot = BigUint::zero();
    for (e8, m7) in by_87z {
        let mut s7 = BigUint::zero();
        for (e7, mz) in m7 {
            let mut s6 = BigUint::zero();
            for (z, mw7) in mz {
                let mut cb = BigUint::zero();
                for (ew7, m5) in mw7 {
                    let mut sum5 = BigUint::zero();
                    for ((ra5, ew5), items4) in m5 {
                        let mut sum4 = BigUint::zero();
                        for (ra4, ew4, mult) in items4 {
                            let mut t4 = BigUint::from_u128(mult);
                            if ra4 > 0 {
                                t4 = t4.mul_schoolbook(&ex_a4[ra4]);
                            }
                            if ew4 > 0 {
                                t4 = t4.mul_schoolbook(&ex_w4[ew4]);
                            }
                            sum4.add_assign_ref(&t4);
                        }
                        if !sum4.is_zero() {
                            if ra5 > 0 {
                                sum4 = ntt_mul(&sum4, &ex_a5[ra5], cache, false).0;
                            }
                            if ew5 > 0 {
                                sum4 = ntt_mul(&sum4, &ex_w5[ew5], cache, false).0;
                            }
                            sum5.add_assign_ref(&sum4);
                        }
                    }
                    if !sum5.is_zero() {
                        let mut sum5_red = ctx.reduce(&sum5, cache, parallel);
                        if ew7 > 0 {
                            sum5_red = ctx.mul_mod(&sum5_red, &pw.w7_pows[ew7], cache, parallel);
                        }
                        cb = ctx.add_mod(&cb, &sum5_red);
                    }
                }
                if !cb.is_zero() {
                    let ra6 = (k5 - z) as usize;
                    if z > 0 {
                        cb = ctx.mul_mod(&cb, &pw.w6_pows[z as usize], cache, parallel);
                    }
                    if ra6 > 0 {
                        cb = ctx.mul_mod(&cb, &pw.a_pows[6][ra6], cache, parallel);
                    }
                    s6 = ctx.add_mod(&s6, &cb);
                }
            }
            if !s6.is_zero() {
                if e7 > 0 {
                    s6 = ctx.mul_mod(&s6, &pw.a_pows[7][e7 as usize], cache, parallel);
                }
                s7 = ctx.add_mod(&s7, &s6);
            }
        }
        if !s7.is_zero() {
            if e8 > 0 {
                s7 = ctx.mul_mod(&s7, &pw.a_pows[8][e8 as usize], cache, parallel);
            }
            tot = ctx.add_mod(&tot, &s7);
        }
    }

    if tot.is_zero() {
        return tot;
    }

    // Multiply by w_2^r * w_3^g (exact tiny factors)
    let mr = (11 - r) * (10 - r) / 2;
    let g = mr - m;
    let w2 = a_le8[2].sub_ref(&BigUint::from_u64(1));
    let w3 = a_le8[3].sub_ref(&BigUint::from_u64(1));
    let w2_pow = big_pow_mod(&w2, r as u64, ctx, cache, parallel);
    let w3_pow = big_pow_mod(&w3, g as u64, ctx, cache, parallel);
    tot = ctx.mul_mod(&tot, &w2_pow, cache, parallel);
    tot = ctx.mul_mod(&tot, &w3_pow, cache, parallel);

    // Combine non-p prime exponents of:
    // a_10^{11-r} * a_9^m * a_3^{55-mr} * a_4^{165-k3} * a_5^{330-k4} * a_6^{462-k5}
    // and multiply directly into tot (strict m >= 9 non-materialization!).
    let mut pe_common: BTreeMap<u64, u64> = BTreeMap::new();
    let add_pe = |dst: &mut BTreeMap<u64, u64>, mm: usize, mult_exp: u64| {
        if mult_exp == 0 {
            return;
        }
        for (&q, &e_q) in &vp_tbl[mm] {
            *dst.entry(q).or_insert(0) += mult_exp * e_q;
        }
    };
    add_pe(&mut pe_common, 10, (11 - r) as u64);
    add_pe(&mut pe_common, 9, m as u64);
    add_pe(&mut pe_common, 3, (55 - mr) as u64);
    add_pe(&mut pe_common, 4, (165 - (k3 as usize)) as u64);
    add_pe(&mut pe_common, 5, (330 - (k4 as usize)) as u64);
    add_pe(&mut pe_common, 6, (462 - (k5 as usize)) as u64);

    apply_pe_into_acc(tot, &pe_common, p, ctx, cache, parallel)
}

struct ChannelResult {
    p: u64,
    e_p: u64,
    r_mod: BigUint,
    q0_trunc_mod: BigUint,
    s_big_mod_ck: (u64, u64, u64),
    e_s_red_mod_ck: (u64, u64, u64),
}

fn ck3(x: &BigUint) -> (u64, u64, u64) {
    (x.mod_u64(MOD_1E9P7), x.mod_u64(MOD_2P61M1), x.mod_u64(MOD_998))
}
struct ModulusOutcome {
    r_mod_1e9p7: u64,
    r_mod_2p61m1: u64,
    r_mod_998: u64,
    frac_r_lo_hex: String,
    frac_r_hi_hex: String,
    q0_trunc_mod_1e9p7: u64,
    q0_trunc_mod_2p61m1: u64,
    q0_trunc_mod_998: u64,
    frac_q0_lo_hex: String,
    frac_q0_hi_hex: String,
    channels: Vec<ChannelResult>,
}
fn read_stdin_lines() -> Vec<String> {
    let mut s = String::new();
    io::stdin().read_to_string(&mut s).unwrap();
    s.lines()
        .map(|l| l.trim().to_string())
        .filter(|l| !l.is_empty())
        .collect()
}

fn verify_constants() {
    for pi in 0..3 {
        let p = NTT_PRIMES[pi];
        assert!(p < (1u64 << 62));
        let inv = NTT_INVS[pi];
        assert!((p.wrapping_mul(inv)) == u64::MAX, "bad Montgomery inv");
        assert!(mont_mul(NTT_R2[pi], 1, p, inv) == NTT_R1[pi]);
    }
}

fn format_chans(chs: &[ChannelResult]) -> String {
    let parts: Vec<String> = chs
        .iter()
        .map(|c| {
            let r_ck = ck3(&c.r_mod);
            let q_ck = ck3(&c.q0_trunc_mod);
            format!(
                "{{\"p\":{},\"e\":{},\"s_big_ck\":[{},{},{}],\"e_s_red_ck\":[{},{},{}],\"r_ck\":[{},{},{}],\"q0_trunc_ck\":[{},{},{}]}}",
                c.p, c.e_p,
                c.s_big_mod_ck.0, c.s_big_mod_ck.1, c.s_big_mod_ck.2,
                c.e_s_red_mod_ck.0, c.e_s_red_mod_ck.1, c.e_s_red_mod_ck.2,
                r_ck.0, r_ck.1, r_ck.2,
                q_ck.0, q_ck.1, q_ck.2
            )
        })
        .collect();
    format!("[{}]", parts.join(","))
}

fn format_outcome(o: &ModulusOutcome) -> String {
    format!(
        "{{\"r_mod_1e9p7\":{},\"r_mod_2p61m1\":{},\"r_mod_998\":{},\"frac_r_lo_hex\":\"{}\",\"frac_r_hi_hex\":\"{}\",\"q0_trunc_mod_1e9p7\":{},\"q0_trunc_mod_2p61m1\":{},\"q0_trunc_mod_998\":{},\"frac_q0_lo_hex\":\"{}\",\"frac_q0_hi_hex\":\"{}\",\"channels\":{}}}",
        o.r_mod_1e9p7,
        o.r_mod_2p61m1,
        o.r_mod_998,
        o.frac_r_lo_hex,
        o.frac_r_hi_hex,
        o.q0_trunc_mod_1e9p7,
        o.q0_trunc_mod_2p61m1,
        o.q0_trunc_mod_998,
        o.frac_q0_lo_hex,
        o.frac_q0_hi_hex,
        format_chans(&o.channels)
    )
}
// ---------------------------------------------------------------------------
// 4b. Bounded-bx DFS & Exact (12, 6) Clique-Shadow Aggregator (16 BIG + 14 RED)
// ---------------------------------------------------------------------------

// Direct exact DFS over U' subset U = rem_k4 with |union_{u in U'} u_disj[u]| <= max_bx.
// Returns Vec<((u8 uc, u8 ha), u64 mult)> for all U' with bx <= max_bx (ha = rem_k3_cnt - bx).
fn direct_u_dfs_bounded(u_disj: &[u64], r_all_mask: u64, max_bx: usize) -> Vec<((u8, u8), u64)> {
    let nu = u_disj.len();
    let rem_k3_cnt = r_all_mask.count_ones() as usize;
    let mut act_u: Vec<u64> = Vec::with_capacity(nu);
    for &d in u_disj {
        let dm = d & r_all_mask;
        if dm != 0 {
            act_u.push(dm);
        }
    }
    let iso_u = nu - act_u.len();
    let mut counts: HashMap<(u8, u8), u64> = HashMap::new();

    fn dfs_u(
        pos: usize,
        uc: usize,
        kill: u64,
        max_bx: usize,
        rem_k3_cnt: usize,
        act_u: &[u64],
        counts: &mut HashMap<(u8, u8), u64>,
    ) {
        let bx = kill.count_ones() as usize;
        *counts.entry((uc as u8, (rem_k3_cnt - bx) as u8)).or_insert(0) += 1;
        for nxt in pos..act_u.len() {
            let nk = kill | act_u[nxt];
            if (nk.count_ones() as usize) <= max_bx {
                dfs_u(nxt + 1, uc + 1, nk, max_bx, rem_k3_cnt, act_u, counts);
            }
        }
    }
    dfs_u(0, 0, 0u64, max_bx, rem_k3_cnt, &act_u, &mut counts);

    let mut out: BTreeMap<(u8, u8), u64> = BTreeMap::new();
    for ((uc, ha), cnt) in counts {
        if iso_u == 0 {
            *out.entry((uc, ha)).or_insert(0) += cnt;
        } else {
            for iu in 0..=iso_u {
                *out.entry(((uc as usize + iu) as u8, ha)).or_insert(0) += cnt * comb_u64(iso_u, iu);
            }
        }
    }
    out.into_iter().collect()
}

fn bip_dp_2var_n12_pruned(u_disj: &[u64], r_all_mask: u64, max_bx_opt: Option<usize>) -> Vec<((u8, u8), u64)> {
    let nu = u_disj.len();
    if let Some(mbx) = max_bx_opt {
        if nu > 15 && mbx <= 19 {
            return direct_u_dfs_bounded(u_disj, r_all_mask, mbx);
        }
    }
    bip_dp_2var(u_disj, r_all_mask)
}

fn max_e8_for_n12_class(
    r: usize,
    m: usize,
    t_star: &[(u64, u64); 5],
    vp_tbl: &[BTreeMap<u64, u64>],
) -> Option<usize> {
    let t = 11 - r;
    let mr = t * (t - 1) / 2;
    let k3 = k_j_bound(m, 3).min(comb_u64(t, 3) as usize);
    let k4 = k_j_bound(m, 4).min(comb_u64(t, 4) as usize);
    let k5 = k_j_bound(m, 5).min(comb_u64(t, 5) as usize);
    let mut best: Option<usize> = None;
    for &(p, ep) in t_star {
        let vp = |mm: usize| *vp_tbl[mm].get(&p).unwrap_or(&0);
        let base = (t as u64) * vp(10)
            + (m as u64) * vp(9)
            + ((55 - mr) as u64) * vp(3)
            + ((165 - k3) as u64) * vp(4)
            + ((330 - k4) as u64) * vp(5)
            + ((462 - k5) as u64) * vp(6);
        if base < ep {
            let lim = ((ep - base - 1) / vp(8)) as usize;
            best = Some(match best {
                None => lim,
                Some(b) => b.max(lim),
            });
        }
    }
    best
}

fn emit_inner_n12(
    h3: usize,
    y7_cnt: usize,
    f6_cnt: usize,
    y6_cnt: usize,
    z_cnt: usize,
    d3_m: u64,
    d4_m: u64,
    k3_of_k4: &[u64],
    all_k3: u64,
    max_e8_opt: Option<usize>,
    mult_base: u128,
    out_map: &mut HashMap<MonoKey, u128>,
) {
    let d3 = d3_m.count_ones() as usize;
    let d4 = d4_m.count_ones() as usize;
    assert!(d3 >= y7_cnt && d4 >= f6_cnt + y6_cnt);
    let base_d3 = d3 - y7_cnt;
    let max_bx_opt = match max_e8_opt {
        None => None,
        Some(lim) => {
            if base_d3 > lim {
                return;
            }
            Some(lim - base_d3)
        }
    };
    let rem_k3_mask = all_k3 & !d3_m;
    let rem_k3_cnt = h3 - d3;
    let mut u_disj = Vec::with_capacity(k3_of_k4.len() - d4);
    for (i, &c4_k3) in k3_of_k4.iter().enumerate() {
        if ((d4_m >> i) & 1) == 0 {
            u_disj.push(c4_k3 & rem_k3_mask);
        }
    }
    let poly = bip_dp_2var_n12_pruned(&u_disj, rem_k3_mask, max_bx_opt);
    let e_7 = (d4 - f6_cnt - y6_cnt) as u16;
    let e_a4 = (165 - h3) as u16;

    for ((uc, ha), mc) in poly {
        let uc_u = uc as usize;
        let ha_u = ha as usize;
        let bx = rem_k3_cnt - ha_u;
        let base_e8 = base_d3 + bx;
        if let Some(lim) = max_e8_opt {
            if base_e8 > lim {
                continue;
            }
        }
        let e_a5 = (330 + f6_cnt - d4 - uc_u) as u16;
        let j_min = match max_e8_opt {
            None => 0usize,
            Some(lim) => (base_e8 + ha_u).saturating_sub(lim),
        };
        for j in j_min..=ha_u {
            let c_bin = comb_u64(ha_u, j) as u128;
            let key = MonoKey {
                e_a4,
                e_w4: (y7_cnt + j) as u16,
                e_a5,
                e_w5: y6_cnt as u16,
                z_cnt: z_cnt as u16,
                e_w7: uc_u as u16,
                e_7,
                e_8: (base_e8 + ha_u - j) as u16,
            };
            *out_map.entry(key).or_insert(0) += mult_base * (mc as u128) * c_bin;
        }
    }
}

fn process_n12_standard_orbit_pruned(
    r: usize,
    _m: usize,
    orb_mult: u128,
    adj_h: &[u16; 10],
    max_e8_opt: Option<usize>,
    out_map: &mut HashMap<MonoKey, u128>,
) {
    let t = 11 - r;
    let clq = extract_cliques(t, adj_h);
    assert!(clq[7].is_empty(), "process_n12_standard_orbit_pruned called on K7 orbit!");
    let k3 = &clq[3];
    let k4 = &clq[4];
    let k5 = &clq[5];
    let k6 = &clq[6];
    let h3 = k3.len();
    assert!(h3 <= 64 && k4.len() <= 64 && k6.len() <= 16);

    let k3_of_k4: Vec<u64> = k4.iter().map(|&c4| {
        let mut m3 = 0u64;
        for (i, &c3) in k3.iter().enumerate() { if (c3 & c4) == c3 { m3 |= 1u64 << i; } }
        m3
    }).collect();
    let k3_of_k5: Vec<u64> = k5.iter().map(|&c5| {
        let mut m3 = 0u64;
        for (i, &c3) in k3.iter().enumerate() { if (c3 & c5) == c3 { m3 |= 1u64 << i; } }
        m3
    }).collect();
    let k4_of_k5: Vec<u64> = k5.iter().map(|&c5| {
        let mut m4 = 0u64;
        for (i, &c4) in k4.iter().enumerate() { if (c4 & c5) == c4 { m4 |= 1u64 << i; } }
        m4
    }).collect();
    let k3_of_k6: Vec<u64> = k6.iter().map(|&c6| {
        let mut m3 = 0u64;
        for (i, &c3) in k3.iter().enumerate() { if (c3 & c6) == c3 { m3 |= 1u64 << i; } }
        m3
    }).collect();
    let k4_of_k6: Vec<u64> = k6.iter().map(|&c6| {
        let mut m4 = 0u64;
        for (i, &c4) in k4.iter().enumerate() { if (c4 & c6) == c4 { m4 |= 1u64 << i; } }
        m4
    }).collect();
    let k5_of_k6: Vec<u32> = k6.iter().map(|&c6| {
        let mut m5 = 0u32;
        for (i, &c5) in k5.iter().enumerate() { if (c5 & c6) == c5 { m5 |= 1u32 << i; } }
        m5
    }).collect();

    let all_k3 = if h3 == 64 { u64::MAX } else { (1u64 << h3) - 1 };
    let d3_cap = max_e8_opt.unwrap_or(usize::MAX);
    let mut agg_masks: HashMap<(u64, u64, u16, u16), u64> = HashMap::new();

    for m6 in 0..(1usize << k6.len()) {
        let mut d3_6 = 0u64;
        let mut d4_6 = 0u64;
        let mut f5_m = 0u32;
        for i in 0..k6.len() {
            if ((m6 >> i) & 1) != 0 {
                d3_6 |= k3_of_k6[i];
                d4_6 |= k4_of_k6[i];
                f5_m |= k5_of_k6[i];
            }
        }
        if (d3_6.count_ones() as usize) > d3_cap {
            continue;
        }
        let y6_cnt = m6.count_ones() as u16;
        let rem_k5: Vec<usize> = (0..k5.len()).filter(|&i| ((f5_m >> i) & 1) == 0).collect();

        fn dfs_z(
            pos: usize, d3: u64, d4: u64, z_cnt: u16, d3_cap: usize, y6_cnt: u16,
            rem_k5: &[usize], k3_of_k5: &[u64], k4_of_k5: &[u64],
            agg: &mut HashMap<(u64, u64, u16, u16), u64>,
        ) {
            if pos == rem_k5.len() {
                *agg.entry((d3, d4, z_cnt, y6_cnt)).or_insert(0) += 1;
                return;
            }
            dfs_z(pos + 1, d3, d4, z_cnt, d3_cap, y6_cnt, rem_k5, k3_of_k5, k4_of_k5, agg);
            let idx = rem_k5[pos];
            let nd3 = d3 | k3_of_k5[idx];
            if (nd3.count_ones() as usize) <= d3_cap {
                dfs_z(pos + 1, nd3, d4 | k4_of_k5[idx], z_cnt + 1, d3_cap, y6_cnt, rem_k5, k3_of_k5, k4_of_k5, agg);
            }
        }
        dfs_z(0, d3_6, d4_6, 0, d3_cap, y6_cnt, &rem_k5, &k3_of_k5, &k4_of_k5, &mut agg_masks);
    }

    for ((d3_m, d4_m, z_cnt, y6_cnt), inner_mult) in agg_masks {
        emit_inner_n12(
            h3, 0, 0, y6_cnt as usize, z_cnt as usize,
            d3_m, d4_m, &k3_of_k4, all_k3, max_e8_opt,
            orb_mult * (inner_mult as u128), out_map,
        );
    }
}

// Exact handler for r=3, m=21+d (single K_7 + d edges, d in 0..=5) in n = 12!
fn process_n12_r3_k7_plus_d(
    d: usize,
    orb_mult: u128,
    max_e8_opt: Option<usize>,
    g_orbs7: &[GraphOrbit],
    out_map: &mut HashMap<MonoKey, u128>,
) {
    assert!(d <= 5);
    let mut adj = [0u16; 10];
    for u in 0..7 { adj[u] = 127u16 ^ (1u16 << u); }
    for u in 0..d { adj[u] |= 1u16 << 7; adj[7] |= 1u16 << u; }
    let clq = extract_cliques(8, &adj);
    let k3 = &clq[3];
    let k4 = &clq[4];
    let k5 = &clq[5];
    let k6 = &clq[6];
    assert!(clq[7].len() == 1 && clq[7][0] == 127u16);
    let h3 = k3.len();
    let all_k3 = (1u64 << h3) - 1;
    let d3_cap = max_e8_opt.unwrap_or(usize::MAX);

    let k3_of_k4: Vec<u64> = k4.iter().map(|&c4| {
        let mut m3 = 0u64;
        for (i, &c3) in k3.iter().enumerate() { if (c3 & c4) == c3 { m3 |= 1u64 << i; } }
        m3
    }).collect();
    let k3_of_k5: Vec<u64> = k5.iter().map(|&c5| {
        let mut m3 = 0u64;
        for (i, &c3) in k3.iter().enumerate() { if (c3 & c5) == c3 { m3 |= 1u64 << i; } }
        m3
    }).collect();
    let k4_of_k5: Vec<u64> = k5.iter().map(|&c5| {
        let mut m4 = 0u64;
        for (i, &c4) in k4.iter().enumerate() { if (c4 & c5) == c4 { m4 |= 1u64 << i; } }
        m4
    }).collect();
    let k3_of_k6: Vec<u64> = k6.iter().map(|&c6| {
        let mut m3 = 0u64;
        for (i, &c3) in k3.iter().enumerate() { if (c3 & c6) == c3 { m3 |= 1u64 << i; } }
        m3
    }).collect();
    let k4_of_k6: Vec<u64> = k6.iter().map(|&c6| {
        let mut m4 = 0u64;
        for (i, &c4) in k4.iter().enumerate() { if (c4 & c6) == c4 { m4 |= 1u64 << i; } }
        m4
    }).collect();
    let k5_of_k6: Vec<u32> = k6.iter().map(|&c6| {
        let mut m5 = 0u32;
        for (i, &c5) in k5.iter().enumerate() { if (c5 & c6) == c5 { m5 |= 1u32 << i; } }
        m5
    }).collect();

    // Part A: Y_7 = {K_7} (y7_cnt = 1, base_d3 >= 35 - 1 = 34)
    if 34 <= d3_cap {
        let mut d3_7 = 0u64;
        for (i, &c3) in k3.iter().enumerate() { if (c3 & 127) == c3 { d3_7 |= 1u64 << i; } }
        let mut d4_7 = 0u64;
        for (i, &c4) in k4.iter().enumerate() { if (c4 & 127) == c4 { d4_7 |= 1u64 << i; } }
        let mut rem_k6_idx = Vec::new();
        let mut f6_cnt = 0usize;
        for (i, &c6) in k6.iter().enumerate() {
            if (c6 & 127) == c6 { f6_cnt += 1; } else { rem_k6_idx.push(i); }
        }
        assert!(f6_cnt == 7 && rem_k6_idx.len() <= 1);
        for m6 in 0..(1usize << rem_k6_idx.len()) {
            let mut d3_6 = d3_7;
            let mut d4_6 = d4_7;
            let mut f5_m = 0u32;
            for (i, &c5) in k5.iter().enumerate() { if (c5 & 127) == c5 { f5_m |= 1u32 << i; } }
            for bi in 0..rem_k6_idx.len() {
                if ((m6 >> bi) & 1) != 0 {
                    let ki = rem_k6_idx[bi];
                    d3_6 |= k3_of_k6[ki];
                    d4_6 |= k4_of_k6[ki];
                    f5_m |= k5_of_k6[ki];
                }
            }
            let y6_cnt = m6.count_ones() as usize;
            if (d3_6.count_ones() as usize) - 1 > d3_cap {
                continue;
            }
            let rem_k5: Vec<usize> = (0..k5.len()).filter(|&i| ((f5_m >> i) & 1) == 0).collect();
            for m5 in 0..(1usize << rem_k5.len()) {
                let mut d3 = d3_6;
                let mut d4 = d4_6;
                for bi in 0..rem_k5.len() {
                    if ((m5 >> bi) & 1) != 0 {
                        d3 |= k3_of_k5[rem_k5[bi]];
                        d4 |= k4_of_k5[rem_k5[bi]];
                    }
                }
                emit_inner_n12(
                    h3, 1, f6_cnt, y6_cnt, m5.count_ones() as usize,
                    d3, d4, &k3_of_k4, all_k3, max_e8_opt, orb_mult, out_map,
                );
            }
        }
    }

    // Part B: Y_7 = empty!
    // Fast exact path for d == 5 (m = 26): max_e8 == 19 < 20 => Y_6 = empty ALWAYS, |Z| <= 3!
    if d == 5 {
        assert!(d3_cap < 20, "d=5 d3_cap={} >= 20", d3_cap);
        let mut agg: HashMap<(u64, u64, u16), u64> = HashMap::new();
        fn dfs_d5_z(
            pos: usize, d3: u64, d4: u64, z_cnt: u16, d3_cap: usize,
            k3_of_k5: &[u64], k4_of_k5: &[u64], agg: &mut HashMap<(u64, u64, u16), u64>,
        ) {
            if pos == k3_of_k5.len() {
                *agg.entry((d3, d4, z_cnt)).or_insert(0) += 1;
                return;
            }
            dfs_d5_z(pos + 1, d3, d4, z_cnt, d3_cap, k3_of_k5, k4_of_k5, agg);
            let nd3 = d3 | k3_of_k5[pos];
            if (nd3.count_ones() as usize) <= d3_cap {
                dfs_d5_z(pos + 1, nd3, d4 | k4_of_k5[pos], z_cnt + 1, d3_cap, k3_of_k5, k4_of_k5, agg);
            }
        }
        dfs_d5_z(0, 0, 0, 0, d3_cap, &k3_of_k5, &k4_of_k5, &mut agg);
        for ((d3_m, d4_m, z_cnt), imult) in agg {
            emit_inner_n12(
                h3, 0, 0, 0, z_cnt as usize,
                d3_m, d4_m, &k3_of_k4, all_k3, max_e8_opt, orb_mult * (imult as u128), out_map,
            );
        }
        return;
    }

    // For d in 0..=4: zero external K_6's!
    let mut k6_in_idx = [0usize; 7];
    for (i, &c6) in k6.iter().enumerate() {
        assert!((c6 & 127) == c6);
        let omitted = (127u16 ^ c6).trailing_zeros() as usize;
        k6_in_idx[omitted] = i;
    }

    // Subcase B1: Y_6 != empty via S_d x S_{7-d} symmetry
    for s1 in 0..=d {
        for s2 in 0..=(7 - d) {
            let y6_cnt = s1 + s2;
            if y6_cnt == 0 { continue; }
            let y6_mult = (comb_u64(d, s1) * comb_u64(7 - d, s2)) as u128;
            let mut d3_6 = 0u64;
            let mut d4_6 = 0u64;
            let mut f5_m = 0u32;
            for v in 0..s1 {
                let ki = k6_in_idx[v];
                d3_6 |= k3_of_k6[ki]; d4_6 |= k4_of_k6[ki]; f5_m |= k5_of_k6[ki];
            }
            for v in 0..s2 {
                let ki = k6_in_idx[d + v];
                d3_6 |= k3_of_k6[ki]; d4_6 |= k4_of_k6[ki]; f5_m |= k5_of_k6[ki];
            }
            if (d3_6.count_ones() as usize) > d3_cap { continue; }
            let rem_k5: Vec<usize> = (0..k5.len()).filter(|&i| ((f5_m >> i) & 1) == 0).collect();
            assert!(rem_k5.len() <= 16, "Unexpected rem_k5 len {}", rem_k5.len());
            let mut agg: HashMap<(u64, u64, u16), u64> = HashMap::new();
            fn dfs_b1_z(
                pos: usize, d3: u64, d4: u64, z_cnt: u16, d3_cap: usize,
                rem_k5: &[usize], k3_of_k5: &[u64], k4_of_k5: &[u64],
                agg: &mut HashMap<(u64, u64, u16), u64>,
            ) {
                if pos == rem_k5.len() {
                    *agg.entry((d3, d4, z_cnt)).or_insert(0) += 1;
                    return;
                }
                dfs_b1_z(pos + 1, d3, d4, z_cnt, d3_cap, rem_k5, k3_of_k5, k4_of_k5, agg);
                let ki = rem_k5[pos];
                let nd3 = d3 | k3_of_k5[ki];
                if (nd3.count_ones() as usize) <= d3_cap {
                    dfs_b1_z(pos + 1, nd3, d4 | k4_of_k5[ki], z_cnt + 1, d3_cap, rem_k5, k3_of_k5, k4_of_k5, agg);
                }
            }
            dfs_b1_z(0, d3_6, d4_6, 0, d3_cap, &rem_k5, &k3_of_k5, &k4_of_k5, &mut agg);
            for ((d3_m, d4_m, z_cnt), imult) in agg {
                emit_inner_n12(
                    h3, 0, 0, y6_cnt, z_cnt as usize,
                    d3_m, d4_m, &k3_of_k4, all_k3, max_e8_opt,
                    orb_mult * y6_mult * (imult as u128), out_map,
                );
            }
        }
    }

    // Subcase B2: Y_6 = empty via exact S_7 orbit averaging over C(7, d) choices of D!
    let mut edges7 = Vec::with_capacity(21);
    for j in 1..7 { for i in 0..j { edges7.push((1u16 << i) | (1u16 << j)); } }
    let mut k3_7 = Vec::with_capacity(35);
    for a in 0..7 { for b in (a+1)..7 { for c in (b+1)..7 { k3_7.push((1u16<<a)|(1u16<<b)|(1u16<<c)); } } }
    let mut k4_7 = Vec::with_capacity(35);
    for a in 0..7 { for b in (a+1)..7 { for c in (b+1)..7 { for e in (c+1)..7 { k4_7.push((1u16<<a)|(1u16<<b)|(1u16<<c)|(1u16<<e)); } } } }

    let mut d_subs: Vec<u16> = Vec::new();
    for mask in 0u16..128 {
        if (mask.count_ones() as usize) == d { d_subs.push(mask); }
    }
    let c7d = d_subs.len() as u128;

    // Parallelize Subcase B2 over g_orbs7 across MAX_THREADS with exact symmetry collapse!
    let chunk_g = (g_orbs7.len() + MAX_THREADS - 1) / MAX_THREADS;
    let b2_parts: Vec<HashMap<MonoKey, u128>> = thread::scope(|scope| {
        let mut hs = Vec::new();
        for ch in g_orbs7.chunks(chunk_g.max(1)) {
            let edges7_ref = &edges7;
            let k3_7_ref = &k3_7;
            let k4_7_ref = &k4_7;
            let d_subs_ref = &d_subs;
            hs.push(scope.spawn(move || {
                let mut part_out: HashMap<MonoKey, u128> = HashMap::new();
                for go in ch {
                    let mut z_in = Vec::with_capacity(go.edges as usize);
                    for ei in 0..21 {
                        if ((go.mask >> ei) & 1) != 0 { z_in.push(127u16 ^ edges7_ref[ei]); }
                    }
                    let z_in_cnt = z_in.len();
                    let mut d3_7m = 0u64;
                    for (i, &c3) in k3_7_ref.iter().enumerate() {
                        if z_in.iter().any(|&c5| (c3 & c5) == c3) { d3_7m |= 1u64 << i; }
                    }
                    let d3_7cnt = d3_7m.count_ones() as usize;
                    if d3_7cnt > d3_cap { continue; }
                    let mut d4_7m = 0u64;
                    for (i, &c4) in k4_7_ref.iter().enumerate() {
                        if z_in.iter().any(|&c5| (c4 & c5) == c4) { d4_7m |= 1u64 << i; }
                    }

                    let mut d_groups: Vec<(u16, u128)> = Vec::new();
                    let indep_of_d = d <= 2 || d3_7cnt == 0 || d3_7cnt == 35;
                    if indep_of_d {
                        d_groups.push((d_subs_ref[0], c7d));
                    } else if z_in_cnt == 1 {
                        let c5_0 = z_in[0];
                        let mut by_ov: BTreeMap<u32, (u16, u128)> = BTreeMap::new();
                        for &dm in d_subs_ref {
                            let ov = (dm & c5_0).count_ones();
                            by_ov.entry(ov).and_modify(|e| e.1 += 1).or_insert((dm, 1));
                        }
                        d_groups.extend(by_ov.into_values());
                    } else if d == 3 {
                        let mut in_d3_rep: Option<(u16, u128)> = None;
                        for &dm in d_subs_ref {
                            let pos3 = k3_7_ref.iter().position(|&c3| c3 == dm).unwrap();
                            if ((d3_7m >> pos3) & 1) != 0 {
                                match &mut in_d3_rep {
                                    None => in_d3_rep = Some((dm, 1)),
                                    Some(e) => e.1 += 1,
                                }
                            } else {
                                d_groups.push((dm, 1));
                            }
                        }
                        if let Some(e) = in_d3_rep {
                            d_groups.push(e);
                        }
                    } else {
                        for &dm in d_subs_ref {
                            d_groups.push((dm, 1));
                        }
                    }

                    let mut loc_map: HashMap<MonoKey, u128> = HashMap::new();
                    for (d_mask, g_mult) in d_groups {
                        let mut d_verts = Vec::with_capacity(d);
                        for v in 0..7 { if ((d_mask >> v) & 1) != 0 { d_verts.push(v); } }
                        let mut ext_k3 = Vec::new();
                        for i in 0..d { for j in (i+1)..d { ext_k3.push((1u16 << d_verts[i]) | (1u16 << d_verts[j]) | (1u16 << 7)); } }
                        let mut ext_k4 = Vec::new();
                        for i in 0..d { for j in (i+1)..d { for l in (j+1)..d { ext_k4.push((1u16 << d_verts[i]) | (1u16 << d_verts[j]) | (1u16 << d_verts[l]) | (1u16 << 7)); } } }
                        let has_ext_k5 = d == 4;
                        let ext_c5 = if has_ext_k5 { d_mask | (1u16 << 7) } else { 0u16 };

                        let mut full_k3 = k3_7_ref.clone();
                        full_k3.extend_from_slice(&ext_k3);
                        let mut full_k4 = k4_7_ref.clone();
                        full_k4.extend_from_slice(&ext_k4);
                        let fk3_of_k4: Vec<u64> = full_k4.iter().map(|&c4| {
                            let mut m3 = 0u64;
                            for (i, &c3) in full_k3.iter().enumerate() { if (c3 & c4) == c3 { m3 |= 1u64 << i; } }
                            m3
                        }).collect();
                        let full_all_k3 = (1u64 << full_k3.len()) - 1;

                        emit_inner_n12(
                            full_k3.len(), 0, 0, 0, z_in_cnt,
                            d3_7m, d4_7m, &fk3_of_k4, full_all_k3, max_e8_opt, g_mult, &mut loc_map,
                        );
                        if has_ext_k5 {
                            let mut nd3 = d3_7m;
                            for (i, &c3) in full_k3.iter().enumerate() { if (c3 & ext_c5) == c3 { nd3 |= 1u64 << i; } }
                            let mut nd4 = d4_7m;
                            for (i, &c4) in full_k4.iter().enumerate() { if (c4 & ext_c5) == c4 { nd4 |= 1u64 << i; } }
                            emit_inner_n12(
                                full_k3.len(), 0, 0, 0, z_in_cnt + 1,
                                nd3, nd4, &fk3_of_k4, full_all_k3, max_e8_opt, g_mult, &mut loc_map,
                            );
                        }
                    }

                    let go_mult = go.orb_size as u128;
                    for (k, v) in loc_map {
                        let num = go_mult * v;
                        assert!(num % c7d == 0, "S_7 averaging non-integer at d={}: {} % {}", d, num, c7d);
                        *part_out.entry(k).or_insert(0) += orb_mult * (num / c7d);
                    }
                }
                part_out
            }));
        }
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    for mp in b2_parts {
        for (k, v) in mp {
            *out_map.entry(k).or_insert(0) += v;
        }
    }
}

struct OrbitProfileK6 {
    r1_count: usize,
    r2_count: usize,
    r3_count: usize,
    k7_orbit_count: usize,
    big_classes: BTreeMap<(usize, usize), HashMap<MonoKey, u128>>,
    red_classes: BTreeMap<(usize, usize), HashMap<MonoKey, u128>>,
}

fn build_n12_k6_profiles(
    t_star: &[(u64, u64); 5],
    vp_tbl: &[BTreeMap<u64, u64>],
) -> OrbitProfileK6 {
    let mut big_classes: BTreeMap<(usize, usize), HashMap<MonoKey, u128>> = BTreeMap::new();
    for m in 5..=8 { big_classes.insert((1, m), HashMap::new()); }
    for m in 13..=17 { big_classes.insert((2, m), HashMap::new()); }
    for m in 20..=26 { big_classes.insert((3, m), HashMap::new()); }

    // 1. r = 1, m = 5..=8 (t = 10, 685 orbits)
    let t1 = Instant::now();
    let orbs10 = gen_orbits_max_edges(10, 8);
    let mut r1_count = 0usize;
    for go in orbs10 {
        let m = go.edges as usize;
        if (5..=8).contains(&m) {
            r1_count += 1;
            let mult = (12 * comb_u64(11, 1) * go.orb_size) as u128;
            let lim = max_e8_for_n12_class(1, m, t_star, vp_tbl);
            process_n12_standard_orbit_pruned(1, m, mult, &go.adj, lim, big_classes.get_mut(&(1, m)).unwrap());
        }
    }
    assert!(r1_count == 685, "Expected 685 r1 orbits, got {}", r1_count);
    eprintln!("[orbits_k6] r=1 (m=5..8): {} orbs in {:.2}s", r1_count, t1.elapsed().as_secs_f64());

    // 2. r = 2, m = 13..=17 (t = 9, 108,058 orbits)
    let t2 = Instant::now();
    let orbs9 = gen_orbits_max_edges(9, 17);
    let r2_orbs: Vec<GraphOrbit> = orbs9.into_iter().filter(|go| (13..=17).contains(&(go.edges as usize))).collect();
    let r2_count = r2_orbs.len();
    assert!(r2_count == 108_058, "Expected 108058 r2 orbits, got {}", r2_count);
    let r2_lims: [Option<usize>; 18] = std::array::from_fn(|m| {
        if (13..=17).contains(&m) { max_e8_for_n12_class(2, m, t_star, vp_tbl) } else { None }
    });
    let chunk2 = (r2_count + MAX_THREADS - 1) / MAX_THREADS;
    let r2_parts: Vec<BTreeMap<usize, HashMap<MonoKey, u128>>> = thread::scope(|s| {
        let mut hs = Vec::new();
        for ch in r2_orbs.chunks(chunk2.max(1)) {
            hs.push(s.spawn(move || {
                let mut loc: BTreeMap<usize, HashMap<MonoKey, u128>> = (13..=17).map(|m| (m, HashMap::new())).collect();
                for go in ch {
                    let m = go.edges as usize;
                    let mult = (12 * comb_u64(11, 2) * go.orb_size) as u128;
                    process_n12_standard_orbit_pruned(2, m, mult, &go.adj, r2_lims[m], loc.get_mut(&m).unwrap());
                }
                loc
            }));
        }
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    for part in r2_parts {
        for (m, mp) in part {
            let dst = big_classes.get_mut(&(2, m)).unwrap();
            for (k, v) in mp { *dst.entry(k).or_insert(0) += v; }
        }
    }
    eprintln!("[orbits_k6] r=2 (m=13..17): {} orbs in {:.2}s", r2_count, t2.elapsed().as_secs_f64());

    // 3. r = 3, m = 20..=26 (t = 8, g = 2..=8 -> 434 orbits, 6 K_7 orbits!)
    let t3 = Instant::now();
    let orbs8 = gen_orbits_max_edges(8, 8);
    let r3_orbs: Vec<GraphOrbit> = orbs8.into_iter().filter(|go| (2..=8).contains(&(go.edges as usize))).collect();
    let r3_count = r3_orbs.len();
    assert!(r3_count == 434, "Expected 434 r3 orbits, got {}", r3_count);
    let g_orbs7 = gen_orbits_max_edges(7, 21);
    assert!(g_orbs7.len() == 1044);
    let r3_lims: [Option<usize>; 27] = std::array::from_fn(|m| {
        if (20..=26).contains(&m) { max_e8_for_n12_class(3, m, t_star, vp_tbl) } else { None }
    });

    let mut k7_orbit_count = 0usize;
    let mut r3_non_k7: Vec<(usize, u128, [u16; 10])> = Vec::new();
    for go in r3_orbs {
        let g = go.edges as usize;
        let m = 28 - g;
        let mut adj_h = [0u16; 10];
        for u in 0..8 { adj_h[u] = 255u16 ^ (1u16 << u) ^ go.adj[u]; }
        let clq = extract_cliques(8, &adj_h);
        let mult = (12 * comb_u64(11, 3) * go.orb_size) as u128;
        if !clq[7].is_empty() {
            k7_orbit_count += 1;
            assert!(clq[7].len() == 1);
            let d = m - 21;
            process_n12_r3_k7_plus_d(d, mult, r3_lims[m], &g_orbs7, big_classes.get_mut(&(3, m)).unwrap());
        } else {
            r3_non_k7.push((m, mult, adj_h));
        }
    }
    assert!(k7_orbit_count == 6, "Expected 6 K7 orbits for D_12(6), got {}", k7_orbit_count);

    let chunk3 = (r3_non_k7.len() + MAX_THREADS - 1) / MAX_THREADS;
    let r3_parts: Vec<BTreeMap<usize, HashMap<MonoKey, u128>>> = thread::scope(|s| {
        let mut hs = Vec::new();
        for ch in r3_non_k7.chunks(chunk3.max(1)) {
            hs.push(s.spawn(move || {
                let mut loc: BTreeMap<usize, HashMap<MonoKey, u128>> = (20..=26).map(|m| (m, HashMap::new())).collect();
                for &(m, mult, ref adj_h) in ch {
                    process_n12_standard_orbit_pruned(3, m, mult, adj_h, r3_lims[m], loc.get_mut(&m).unwrap());
                }
                loc
            }));
        }
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    for part in r3_parts {
        for (m, mp) in part {
            let dst = big_classes.get_mut(&(3, m)).unwrap();
            for (k, v) in mp { *dst.entry(k).or_insert(0) += v; }
        }
    }
    eprintln!("[orbits_k6] r=3 (m=20..26): {} orbs ({} K7) in {:.2}s", r3_count, k7_orbit_count, t3.elapsed().as_secs_f64());

    // 4. RED classes (14 classes r = 7..=11, identical to D_12(11))
    let mut red_classes: BTreeMap<(usize, usize), HashMap<MonoKey, u128>> = BTreeMap::new();
    let red_specs: [(usize, usize); 5] = [(7, 5), (8, 3), (9, 1), (10, 0), (11, 0)];
    for &(r, m_max) in &red_specs {
        let t = 11 - r;
        let orbs_t = gen_orbits_max_edges(t, m_max as u32);
        for m in 0..=m_max { red_classes.insert((r, m), HashMap::new()); }
        for go in orbs_t {
            let m = go.edges as usize;
            if m <= m_max {
                let mult = (12 * comb_u64(11, r) * go.orb_size) as u128;
                process_n12_standard_orbit_pruned(r, m, mult, &go.adj, None, red_classes.get_mut(&(r, m)).unwrap());
            }
        }
    }

    OrbitProfileK6 {
        r1_count,
        r2_count,
        r3_count,
        k7_orbit_count,
        big_classes,
        red_classes,
    }
}

fn solve_n12_k6_modulus(
    exps: &[(u64, u64); 5],
    prof: &OrbitProfileK6,
    a_le8: &[BigUint],
    vp_tbl: &[BTreeMap<u64, u64>],
    pe_e: &BTreeMap<u64, u64>,
    cache: &NttCache,
    keep_ctxs: bool,
) -> (ModulusOutcome, Vec<Option<BarrettCtx>>) {
    let mut chans: Vec<ChannelResult> = Vec::with_capacity(5);
    let mut ms: Vec<BigUint> = Vec::with_capacity(5);
    let mut ctxs: Vec<Option<BarrettCtx>> = Vec::with_capacity(5);
    let mut saved_ctxs: Vec<Option<BarrettCtx>> = (0..5).map(|_| None).collect();

    for &(p, e_p) in exps {
        let tch = Instant::now();
        let m_full = big_pow_u64_exact_small(p, e_p, cache, true);
        let ctx_full = BarrettCtx::new(m_full, cache, true);
        let inv64 = hensel_inv_prime_power(&BigUint::from_u64(64), p, e_p, &ctx_full, cache, true);
        let dt_setup = tch.elapsed().as_secs_f64();

        let mut pow_cache: HashMap<u64, BigUint> = HashMap::new();
        let mut get_ppow = |exp: u64| -> BigUint {
            if let Some(v) = pow_cache.get(&exp) { return v.clone(); }
            let v = big_pow_u64_exact_small(p, exp, cache, true);
            pow_cache.insert(exp, v.clone());
            v
        };

        let tbig = Instant::now();
        let mut surv_big: Vec<(u64, usize, usize)> = Vec::new();
        for &(r, m) in prof.big_classes.keys() {
            let v_cl = v_p_rm(r, m, p, vp_tbl);
            if v_cl < e_p { surv_big.push((v_cl, r, m)); }
        }
        surv_big.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)).then_with(|| a.2.cmp(&b.2)));

        let s_big_mod_p = if surv_big.is_empty() {
            BigUint::zero()
        } else {
            let mut acc = BigUint::zero();
            let mut prev_v = surv_big[0].0;
            for (idx, &(v_cl, r, m)) in surv_big.iter().enumerate() {
                let e_rem = e_p - v_cl;
                let m_loc = get_ppow(e_rem);
                assert!(m_loc.bit_length() < FLOOR_LOG2_A10, "BIG non-mat violation at p={}^{}", p, e_rem);
                let ctx_loc = BarrettCtx::new(m_loc, cache, true);
                if idx > 0 && prev_v > v_cl {
                    let p_gap = big_pow_mod_u64(p, prev_v - v_cl, &ctx_loc, cache, true);
                    acc = ctx_loc.mul_mod(&acc, &p_gap, cache, true);
                }
                let val = eval_class_inner_mod(
                    r, m, p, e_rem, &prof.big_classes[&(r, m)], a_le8, vp_tbl, &ctx_loc, cache, true,
                );
                acc = ctx_loc.add_mod(&acc, &val);
                prev_v = v_cl;
            }
            let e_rem_last = e_p - prev_v;
            let ctx_last = BarrettCtx::new(get_ppow(e_rem_last), cache, true);
            acc = ctx_last.mul_u64_mod(&acc, 8, cache, true);
            let p_vmin = get_ppow(prev_v);
            ntt_mul(&acc, &p_vmin, cache, true).0
        };
        let dt_big = tbig.elapsed().as_secs_f64();

        let tred = Instant::now();
        let vp_e = *pe_e.get(&p).unwrap_or(&0);
        let e_red = e_p.saturating_sub(vp_e);
        let e_s_red_mod_p = if e_red == 0 {
            BigUint::zero()
        } else {
            let mut surv_red: Vec<(u64, usize, usize)> = Vec::new();
            for &(r, m) in prof.red_classes.keys() {
                let v_cl = v_p_rm(r, m, p, vp_tbl);
                if v_cl < e_red { surv_red.push((v_cl, r, m)); }
            }
            surv_red.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)).then_with(|| a.2.cmp(&b.2)));
            let m_red = get_ppow(e_red);
            assert!(m_red.bit_length() < FLOOR_LOG2_A11, "RED non-mat violation at p={}^{}", p, e_red);
            let ctx_red = BarrettCtx::new(m_red, cache, true);
            let mut acc_red = BigUint::zero();
            if !surv_red.is_empty() {
                let mut prev_v = surv_red[0].0;
                for (idx, &(v_cl, r, m)) in surv_red.iter().enumerate() {
                    let e_rem = e_red - v_cl;
                    let ctx_loc = BarrettCtx::new(get_ppow(e_rem), cache, true);
                    if idx > 0 && prev_v > v_cl {
                        let p_gap = big_pow_mod_u64(p, prev_v - v_cl, &ctx_loc, cache, true);
                        acc_red = ctx_loc.mul_mod(&acc_red, &p_gap, cache, true);
                    }
                    let val = eval_class_inner_mod(
                        r, m, p, e_rem, &prof.red_classes[&(r, m)], a_le8, vp_tbl, &ctx_loc, cache, true,
                    );
                    acc_red = ctx_loc.add_mod(&acc_red, &val);
                    prev_v = v_cl;
                }
                if prev_v > 0 {
                    acc_red = ntt_mul(&acc_red, &get_ppow(prev_v), cache, true).0;
                    acc_red = ctx_red.reduce(&acc_red, cache, true);
                }
            }
            let d_act = {
                let p2 = big_pow_mod(&a_le8[2], 11, &ctx_red, cache, true);
                let p3 = big_pow_mod(&a_le8[3], 55, &ctx_red, cache, true);
                let p4 = big_pow_mod(&a_le8[4], 165, &ctx_red, cache, true);
                let p5 = big_pow_mod(&a_le8[5], 330, &ctx_red, cache, true);
                let p6 = big_pow_mod(&a_le8[6], 462, &ctx_red, cache, true);
                let mut d = ctx_red.mul_mod(&p2, &p3, cache, true);
                d = ctx_red.mul_mod(&d, &p4, cache, true);
                d = ctx_red.mul_mod(&d, &p5, cache, true);
                ctx_red.mul_mod(&d, &p6, cache, true)
            };
            acc_red = ctx_red.sub_mod(&acc_red, &d_act);
            acc_red = apply_pe_into_acc(acc_red, pe_e, p, &ctx_red, cache, true);
            ntt_mul(&acc_red, &get_ppow(vp_e), cache, true).0
        };
        let dt_red = tred.elapsed().as_secs_f64();

        assert!(s_big_mod_p.cmp_ref(&ctx_full.m) == Ordering::Less);
        assert!(e_s_red_mod_p.cmp_ref(&ctx_full.m) == Ordering::Less);
        let r_mod = ctx_full.sub_mod(&s_big_mod_p, &e_s_red_mod_p);
        let q0_trunc_mod = ctx_full.mul_mod(&r_mod, &inv64, cache, true);
        eprintln!(
            "[n12_k6] p={}^{}: setup={:.2}s big={:.2}s ({} classes) red={:.2}s",
            p, e_p, dt_setup, dt_big, surv_big.len(), dt_red
        );
        chans.push(ChannelResult {
            p, e_p, r_mod, q0_trunc_mod,
            s_big_mod_ck: ck3(&s_big_mod_p),
            e_s_red_mod_ck: ck3(&e_s_red_mod_p),
        });
        ms.push(ctx_full.m.clone());
        ctxs.push(Some(ctx_full));
    }

    let mut idx_ord: Vec<usize> = (0..5).collect();
    idx_ord.sort_by_key(|&i| ms[i].limbs.len());
    let mut v_r: Vec<BigUint> = Vec::with_capacity(5);
    let mut v_q: Vec<BigUint> = Vec::with_capacity(5);
    let mut sum_r_lo = BigUint::zero();
    let mut sum_q_lo = BigUint::zero();

    for (pos, &i) in idx_ord.iter().enumerate() {
        let p_i = exps[i].0;
        let e_i = exps[i].1;
        let ctx_i = ctxs[i].take().unwrap();
        let tg = Instant::now();
        let mut mj_reds = vec![BigUint::zero(); 5];
        for j in 0..5 {
            if j != i { mj_reds[j] = ctx_i.reduce(&ms[j], cache, true); }
        }
        let mut pp_prefix = Vec::with_capacity(pos + 1);
        pp_prefix.push(BigUint::from_u64(1));
        for j_pos in 0..pos {
            let j = idx_ord[j_pos];
            let nxt = ctx_i.mul_mod(pp_prefix.last().unwrap(), &mj_reds[j], cache, true);
            pp_prefix.push(nxt);
        }
        let inv_pp = if pos == 0 {
            BigUint::from_u64(1)
        } else {
            hensel_inv_prime_power(&pp_prefix[pos], p_i, e_i, &ctx_i, cache, true)
        };
        let inv_cof = if pos + 1 == idx_ord.len() {
            inv_pp.clone()
        } else {
            let mut cof = BigUint::from_u64(1);
            for &j in &idx_ord {
                if j != i { cof = ctx_i.mul_mod(&cof, &mj_reds[j], cache, true); }
            }
            hensel_inv_prime_power(&cof, p_i, e_i, &ctx_i, cache, true)
        };
        let mut cur_r = BigUint::zero();
        let mut cur_q = BigUint::zero();
        for j_pos in 0..pos {
            let vj_r = ctx_i.reduce(&v_r[j_pos], cache, true);
            let vj_q = ctx_i.reduce(&v_q[j_pos], cache, true);
            cur_r = ctx_i.add_mod(&cur_r, &ctx_i.mul_mod(&vj_r, &pp_prefix[j_pos], cache, true));
            cur_q = ctx_i.add_mod(&cur_q, &ctx_i.mul_mod(&vj_q, &pp_prefix[j_pos], cache, true));
        }
        v_r.push(ctx_i.mul_mod(&ctx_i.sub_mod(&chans[i].r_mod, &cur_r), &inv_pp, cache, true));
        v_q.push(ctx_i.mul_mod(&ctx_i.sub_mod(&chans[i].q0_trunc_mod, &cur_q), &inv_pp, cache, true));
        let c_r = ctx_i.mul_mod(&chans[i].r_mod, &inv_cof, cache, true);
        let c_q = ctx_i.mul_mod(&chans[i].q0_trunc_mod, &inv_cof, cache, true);
        sum_r_lo.add_assign_ref(&ctx_i.divmod_shl_bits(&c_r, 1024));
        sum_q_lo.add_assign_ref(&ctx_i.divmod_shl_bits(&c_q, 1024));
        eprintln!("[garner_k6] pos={} p={}^{} done in {:.2}s", pos, p_i, e_i, tg.elapsed().as_secs_f64());
        if keep_ctxs { saved_ctxs[i] = Some(ctx_i); }
    }

    let fold_garner = |v_digs: &[BigUint], mod_ck: u64| -> u64 {
        let mut x = 0u128;
        let mut prod = 1u128;
        let m128 = mod_ck as u128;
        for (pos, &i) in idx_ord.iter().enumerate() {
            let vm = v_digs[pos].mod_u64(mod_ck) as u128;
            x = (x + vm * prod) % m128;
            let mm = ms[i].mod_u64(mod_ck) as u128;
            prod = (prod * mm) % m128;
        }
        x as u64
    };
    let frac_r_lo = BigUint::from_limbs((0..16).map(|li| *sum_r_lo.limbs.get(li).unwrap_or(&0)).collect());
    let frac_q0_lo = BigUint::from_limbs((0..16).map(|li| *sum_q_lo.limbs.get(li).unwrap_or(&0)).collect());
    let frac_r_hi = frac_r_lo.add_ref(&BigUint::from_u64(5));
    let frac_q0_hi = frac_q0_lo.add_ref(&BigUint::from_u64(5));

    let out = ModulusOutcome {
        r_mod_1e9p7: fold_garner(&v_r, MOD_1E9P7),
        r_mod_2p61m1: fold_garner(&v_r, MOD_2P61M1),
        r_mod_998: fold_garner(&v_r, MOD_998),
        frac_r_lo_hex: frac_r_lo.to_hex(),
        frac_r_hi_hex: frac_r_hi.to_hex(),
        q0_trunc_mod_1e9p7: fold_garner(&v_q, MOD_1E9P7),
        q0_trunc_mod_2p61m1: fold_garner(&v_q, MOD_2P61M1),
        q0_trunc_mod_998: fold_garner(&v_q, MOD_998),
        frac_q0_lo_hex: frac_q0_lo.to_hex(),
        frac_q0_hi_hex: frac_q0_hi.to_hex(),
        channels: chans,
    };
    (out, saved_ctxs)
}

fn main() {
    verify_constants();
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(|s| s.as_str()).unwrap_or("help");
    let cache = NttCache::new();

    match cmd {
        "verify_small" => {
            // Self-test 1: direct_u_dfs_bounded vs bip_dp_2var on K_6 (15x20)
            let mut adj6 = [0u16; 10];
            for u in 0..6 { adj6[u] = 63u16 ^ (1u16 << u); }
            let clq6 = extract_cliques(6, &adj6);
            let k3_of_k4_6: Vec<u64> = clq6[4].iter().map(|&c4| {
                let mut m3 = 0u64;
                for (i, &c3) in clq6[3].iter().enumerate() { if (c3 & c4) == c3 { m3 |= 1u64 << i; } }
                m3
            }).collect();
            let all_k3_6 = (1u64 << 20) - 1;
            let full_k6 = bip_dp_2var(&k3_of_k4_6, all_k3_6);
            for lim in [0usize, 4, 8, 12, 16, 19] {
                let dfs_p = direct_u_dfs_bounded(&k3_of_k4_6, all_k3_6, lim);
                let ref_p: Vec<((u8, u8), u64)> = full_k6.iter().copied().filter(|&((_, ha), _)| 20 - (ha as usize) <= lim).collect();
                assert!(dfs_p == ref_p, "direct_u_dfs_bounded mismatch on K_6 at lim={}", lim);
            }
            // Self-test 2: process_n12_r3_k7_plus_d(d=0, 1) exact match against compute_k7_shared_poly!
            let g_orbs7 = gen_orbits_max_edges(7, 21);
            let mut cs = 0usize;
            let ref_k7 = compute_k7_shared_poly(&mut cs);
            let mut d0_map = HashMap::new();
            process_n12_r3_k7_plus_d(0, 1, None, &g_orbs7, &mut d0_map);
            assert!(d0_map == ref_k7, "K_7+0 mismatch vs compute_k7_shared_poly!");
            let mut d1_map = HashMap::new();
            process_n12_r3_k7_plus_d(1, 1, None, &g_orbs7, &mut d1_map);
            assert!(d1_map == ref_k7, "K_7+1 mismatch vs compute_k7_shared_poly!");
            println!("{{\"dfs_k6_exact_match\":true,\"k7_d0_d1_exact_match\":true}}");
        }
        "prove" => {
            let lines = read_stdin_lines();
            assert!(lines.len() >= 10, "Expected 5 T_* exps + 5 T_*' exps");
            let primes = [3u64, 5, 7, 11, 13];
            let mut t_star = [(0u64, 0u64); 5];
            let mut t_prime = [(0u64, 0u64); 5];
            for i in 0..5 {
                t_star[i] = (primes[i], lines[i].parse().unwrap());
                t_prime[i] = (primes[i], lines[5 + i].parse().unwrap());
                assert!(t_prime[i].1 <= t_star[i].1);
            }

            let t0 = Instant::now();
            let a_le8: Vec<BigUint> = (0..=8).map(|m| a_block_le8(6, m, &cache)).collect();
            let vp_tbl: Vec<BTreeMap<u64, u64>> = (0..=11)
                .map(|m| if m <= 1 { BTreeMap::new() } else { a_block_prime_powers(6, m) })
                .collect();
            let mut pe_e = vp_tbl[11].clone();
            *pe_e.get_mut(&3).unwrap() -= 1; // E = A(6, 11) / 3

            let prof = build_n12_k6_profiles(&t_star, &vp_tbl);
            let t_orb = t0.elapsed().as_secs_f64();

            let t1 = Instant::now();
            let (out_star, _) = solve_n12_k6_modulus(&t_star, &prof, &a_le8, &vp_tbl, &pe_e, &cache, false);
            let dt_star = t1.elapsed().as_secs_f64();

            let t2 = Instant::now();
            let (out_prime, prime_ctxs) = solve_n12_k6_modulus(&t_prime, &prof, &a_le8, &vp_tbl, &pe_e, &cache, true);
            let dt_prime = t2.elapsed().as_secs_f64();

            let mut dual_ok = true;
            for i in 0..5 {
                let ctx_p2 = prime_ctxs[i].as_ref().unwrap();
                let r_red = ctx_p2.reduce(&out_star.channels[i].r_mod, &cache, true);
                let q_red = ctx_p2.reduce(&out_star.channels[i].q0_trunc_mod, &cache, true);
                if r_red != out_prime.channels[i].r_mod || q_red != out_prime.channels[i].q0_trunc_mod {
                    dual_ok = false;
                }
            }
            assert!(dual_ok, "Dual-modulus channel consistency failed for D_12(6)!");

            println!(
                "{{\"orbit_sec\":{:.6},\"t_star_sec\":{:.6},\"t_prime_sec\":{:.6},\"total_sec\":{:.6},\"r1_orbits\":{},\"r2_orbits\":{},\"r3_orbits\":{},\"total_orbits\":{},\"k7_orbits\":{},\"dual_modulus_channel_consistency\":{},\"T_star\":{},\"T_prime\":{}}}",
                t_orb, dt_star, dt_prime, t0.elapsed().as_secs_f64(),
                prof.r1_count, prof.r2_count, prof.r3_count,
                prof.r1_count + prof.r2_count + prof.r3_count,
                prof.k7_orbit_count, dual_ok,
                format_outcome(&out_star),
                format_outcome(&out_prime)
            );
        }
        _ => {
            eprintln!("Usage: n12_k6_ntt <verify_small|prove>");
            std::process::exit(1);
        }
    }
}
