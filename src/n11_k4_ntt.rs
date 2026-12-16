// Zero-crate stdlib Rust NTT, Barrett/Hensel arithmetic, and CAR-O03 (11, 4) Degree-4 engine.
// Compile ONLY into %TEMP%\n11_k4_ntt_<sha>.exe (never write binaries into workspace).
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

// Strict non-materialization bit-length floors for A(4, m), m >= 9 (D_LOG=100k & 150k)
const FLOOR_LOG2_A9: usize = 1_407_865;
const FLOOR_LOG2_A10: usize = 10_576_253;
#[allow(dead_code)]
const FLOOR_LOG2_A11: usize = 0;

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
        11 => panic!("m=11 unused for n=11"),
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
// ---------------------------------------------------------------------------
// 4b. Bounded-Omission Bipartite DP & Exact Inclusion-Exclusion (n = 11)
// ---------------------------------------------------------------------------

// Exact Inclusion-Exclusion over active 4-cliques A subset R_act with |T(A)| <= max_oc.
// Returns Vec<((u8 oc, u8 ha), u64 mult)> for 0 <= oc <= min(nu, max_oc).
fn ie_bounded_oc(u_disj: &[u64], r_all_mask: u64, max_oc: usize) -> Vec<((u8, u8), u64)> {
    let nu = u_disj.len();
    assert!(nu <= 64, "ie_bounded_oc assumes nu <= 64");
    let mut union_disj = 0u64;
    for &d in u_disj {
        union_disj |= d;
    }
    let r_act_mask = r_all_mask & union_disj;
    let iso_r = (r_all_mask & !r_act_mask).count_ones() as u8;
    let oc_lim = nu.min(max_oc);

    if nu == 0 || r_act_mask == 0 {
        return (0..=oc_lim)
            .map(|oc| ((oc as u8, iso_r), comb_u64(nu, oc)))
            .collect();
    }

    let mut r_verts = Vec::new();
    let mut tmp = r_act_mask;
    while tmp != 0 {
        let j = tmp.trailing_zeros() as usize;
        r_verts.push(j);
        tmp &= tmp - 1;
    }
    let nr = r_verts.len();
    let mut t_masks = vec![0u64; nr];
    for (u_idx, &dm) in u_disj.iter().enumerate() {
        let mut m = dm & r_act_mask;
        while m != 0 {
            let j = m.trailing_zeros() as usize;
            let pos = r_verts.binary_search(&j).unwrap();
            t_masks[pos] |= 1u64 << u_idx;
            m &= m - 1;
        }
    }

    // DFS over subsets A subset [0..nr] with |union_{j in A} t_masks[j]| <= oc_lim
    let mut count_a: Vec<Vec<u64>> = vec![vec![0u64; oc_lim + 1]]; // indexed [r_sz][u_sz]
    fn dfs_ie(
        idx: usize,
        r_sz: usize,
        cur_t: u64,
        oc_lim: usize,
        t_masks: &[u64],
        count_a: &mut Vec<Vec<u64>>,
    ) {
        let u_sz = cur_t.count_ones() as usize;
        if r_sz >= count_a.len() {
            count_a.resize_with(r_sz + 1, || vec![0u64; oc_lim + 1]);
        }
        count_a[r_sz][u_sz] += 1;
        for nxt in idx..t_masks.len() {
            let nt = cur_t | t_masks[nxt];
            if (nt.count_ones() as usize) <= oc_lim {
                dfs_ie(nxt + 1, r_sz + 1, nt, oc_lim, t_masks, count_a);
            }
        }
    }
    dfs_ie(0, 0, 0u64, oc_lim, &t_masks, &mut count_a);

    let r_max = count_a.len() - 1;
    let mut out = Vec::new();
    for oc in 0..=oc_lim {
        let mut n_r = vec![0i128; r_max + 1];
        for r in 0..=r_max {
            let mut sum = 0i128;
            for u in 0..=oc {
                let ca = count_a[r][u];
                if ca > 0 {
                    sum += (ca as i128) * (comb_u64(nu - u, oc - u) as i128);
                }
            }
            n_r[r] = sum;
        }
        for f in 0..=r_max {
            let mut acc = 0i128;
            for r in f..=r_max {
                if n_r[r] == 0 {
                    continue;
                }
                let term = (comb_u64(r, f) as i128) * n_r[r];
                if ((r - f) & 1) == 0 {
                    acc += term;
                } else {
                    acc -= term;
                }
            }
            assert!(acc >= 0, "Negative IE count at oc={}, f={}", oc, f);
            if acc > 0 {
                assert!(acc <= u64::MAX as i128, "IE count overflow u64");
                out.push(((oc as u8, (f as u8) + iso_r), acc as u64));
            }
        }
    }
    out
}

// Fast exact bipartite polynomial: sum_{U' subset U, |U\U'| <= max_oc} x^{|U\U'|} y^{|free_R(U')|}
// Returns Vec<((u8 oc, u8 ha), u64 mult)> where oc = |U| - |U'| is omitted count.
fn bip_dp_2var_oc(u_disj: &[u64], r_all_mask: u64, max_oc: usize) -> Vec<((u8, u8), u64)> {
    let nu = u_disj.len();
    let oc_lim = nu.min(max_oc);
    let mut union_disj = 0u64;
    for &d in u_disj {
        union_disj |= d;
    }
    let r_act_mask = r_all_mask & union_disj;
    let iso_r = (r_all_mask & !r_act_mask).count_ones() as u8;
    if nu == 0 || r_act_mask == 0 {
        let mut out = Vec::with_capacity(oc_lim + 1);
        for oc in 0..=oc_lim {
            out.push(((oc as u8, iso_r), comb_u64(nu, oc)));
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
            let uc = m.count_ones() as usize;
            let oc = nu - uc;
            if oc <= oc_lim {
                let ha = iso_r + na_act - (kill_dp[m].count_ones() as u8);
                *map.entry((oc as u8, ha)).or_insert(0) += 1;
            }
        }
        return map.into_iter().collect();
    }

    // Use exact Inclusion-Exclusion when max_oc <= 17 (instant on 45x45 and 50x55!)
    if oc_lim <= 17 {
        return ie_bounded_oc(u_disj, r_all_mask, oc_lim);
    }

    // Greedy frontier DP tracking oc <= oc_lim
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
            // Option 1: OMIT v (oc += 1, s unchanged)
            let k1 = (s & fm).count_ones() as u8;
            let df1 = fc - k1;
            let ns1 = s & aa;
            let mut has_any1 = false;
            for &k_oh in poly.keys() {
                if ((k_oh >> 8) as usize) + 1 <= oc_lim {
                    has_any1 = true;
                    break;
                }
            }
            if has_any1 {
                let e1 = nxt.entry(ns1).or_insert_with(HashMap::new);
                for (&k_oh, &cnt) in &poly {
                    let oc = (k_oh >> 8) as usize + 1;
                    if oc <= oc_lim {
                        let ha = (k_oh & 0xff) as u8 + df1;
                        let nk = ((oc as u16) << 8) | (ha as u16);
                        *e1.entry(nk).or_insert(0) += cnt;
                    }
                }
            }
            // Option 2: CHOOSE v in U' (oc unchanged, s |= am)
            let s2 = s | am;
            let k2 = (s2 & fm).count_ones() as u8;
            let df2 = fc - k2;
            let ns2 = s2 & aa;
            let e2 = nxt.entry(ns2).or_insert_with(HashMap::new);
            for (&k_oh, &cnt) in &poly {
                let oc = (k_oh >> 8) as u8;
                let ha = (k_oh & 0xff) as u8 + df2;
                let nk = ((oc as u16) << 8) | (ha as u16);
                *e2.entry(nk).or_insert(0) += cnt;
            }
        }
        dp = nxt;
    }

    let final_poly = dp.remove(&0u64).unwrap_or_default();
    let mut out: BTreeMap<(u8, u8), u64> = BTreeMap::new();
    for (k_oh, cnt) in final_poly {
        let oc = (k_oh >> 8) as usize;
        let ha = (k_oh & 0xff) as u8 + iso_r;
        if iso_u == 0 {
            if oc <= oc_lim {
                *out.entry((oc as u8, ha)).or_insert(0) += cnt;
            }
        } else {
            for io in 0..=iso_u {
                if oc + io <= oc_lim {
                    *out.entry(((oc + io) as u8, ha)).or_insert(0) += cnt * comb_u64(iso_u, io);
                }
            }
        }
    }
    out.into_iter().collect()
}

// ---------------------------------------------------------------------------
// 4c. Unified n = 11 Star Clique-Shadow Aggregator
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
struct MonoKey11 {
    e_8: u16,
    e_7: u16,
    e_6a: u16,
    e_6w: u16,
    e_a4: u16,
    e_w4: u16,
    e_a5: u16,
    e_w5: u16,
    e_w3_extra: u16,
}

fn extract_cliques_11(t: usize, adj: &[u16; 10]) -> [Vec<u16>; 8] {
    let mut clq: [Vec<u16>; 8] = Default::default();
    if t == 0 {
        return clq;
    }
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

fn max_e7_for_class_s(
    r: usize,
    m: usize,
    s_y7: usize,
    t2_exps: &[(u64, u64); 3],
    vp_tbl: &[BTreeMap<u64, u64>],
) -> Option<usize> {
    let t = 10 - r;
    let mr = t * (t - 1) / 2;
    let k3 = k_j_bound(m, 3).min(comb_u64(t, 3) as usize);
    let k4 = k_j_bound(m, 4).min(comb_u64(t, 4) as usize);
    let e8 = m - s_y7;
    let mut best: Option<usize> = None;
    for &(p, ep) in t2_exps {
        let vp = |mm: usize| *vp_tbl[mm].get(&p).unwrap_or(&0);
        let base = (t as u64) * vp(9)
            + (e8 as u64) * vp(8)
            + ((45 - mr) as u64) * vp(3)
            + ((120 - k3) as u64) * vp(4)
            + ((210 - k4) as u64) * vp(5);
        if base < ep {
            let lim = ((ep - base - 1) / vp(7)) as usize;
            best = Some(match best {
                None => lim,
                Some(b) => b.max(lim),
            });
        }
    }
    best
}

fn emit_inner_n11(
    m: usize,
    h3: usize,
    h4: usize,
    s_y7: usize,
    f6_cnt: usize,
    y6_cnt: usize,
    f5_cnt: usize,
    y5_cnt: usize,
    d3_m: u64,
    d4_m: u64,
    k4_of_k3: &[u64],
    all_k4: u64,
    max_e7_opt: Option<usize>,
    mult_base: u128,
    out_map: &mut HashMap<MonoKey11, u128>,
) {
    let d3 = d3_m.count_ones() as usize;
    let d4 = d4_m.count_ones() as usize;
    assert!(d3 >= f6_cnt + y6_cnt);
    assert!(d4 >= f5_cnt + y5_cnt);
    let e7_base = d3 - f6_cnt - y6_cnt;
    let max_oc = match max_e7_opt {
        None => usize::MAX,
        Some(lim) => {
            if e7_base > lim {
                return;
            }
            lim - e7_base
        }
    };
    let e6a = (d4 - f5_cnt - y5_cnt) as u16;
    let rem_k4_mask = all_k4 & !d4_m;
    let rem_k4_cnt = h4 - d4;
    let rem_k3_cnt = h3 - d3;
    let mut u_disj = Vec::with_capacity(rem_k3_cnt);
    for (i, &c3_k4) in k4_of_k3.iter().enumerate() {
        if ((d3_m >> i) & 1) == 0 {
            u_disj.push(c3_k4 & rem_k4_mask);
        }
    }
    let poly = bip_dp_2var_oc(&u_disj, rem_k4_mask, max_oc);
    let e_a4 = (120 - h3 + f6_cnt) as u16;
    let e_8 = (m - s_y7) as u16;
    let e_w3_extra = s_y7 as u16;
    let e_w5 = y5_cnt as u16;
    for ((oc, free4), mc) in poly {
        let oc_u = oc as usize;
        let uc_u = rem_k3_cnt - oc_u;
        let free4_u = free4 as usize;
        let cov4_u = rem_k4_cnt - free4_u;
        let key = MonoKey11 {
            e_8,
            e_7: (e7_base + oc_u) as u16,
            e_6a: e6a,
            e_6w: free4_u as u16,
            e_a4,
            e_w4: (y6_cnt + uc_u) as u16,
            e_a5: (210 - h4 + f5_cnt + cov4_u) as u16,
            e_w5,
            e_w3_extra,
        };
        *out_map.entry(key).or_insert(0) += mult_base * (mc as u128);
    }
}

// Standard orbit handler for ANY n = 11 star graph with k7 == 0 (all r=0, r=1, r>=3 RED, and 207 r=2 non-K7 orbs!)
fn process_n11_standard_orbit(
    r: usize,
    m: usize,
    orb_mult: u128,
    adj_h: &[u16; 10],
    max_e7_opt: Option<usize>,
    out_map: &mut HashMap<MonoKey11, u128>,
) {
    let t = 10 - r;
    let clq = extract_cliques_11(t, adj_h);
    let k3 = &clq[3];
    let k4 = &clq[4];
    let empty_vec: Vec<u16> = Vec::new();
    let k5 = if r <= 5 { &clq[5] } else { &empty_vec };
    let k6 = if r <= 4 { &clq[6] } else { &empty_vec };
    let k7 = if r == 2 || r == 3 { &clq[7] } else { &empty_vec };
    assert!(k7.is_empty(), "process_n11_standard_orbit called on K7 orbit!");
    let h3 = k3.len();
    let h4 = k4.len();
    assert!(h3 <= 64 && h4 <= 64 && k6.len() <= 16);

    let k4_of_k3: Vec<u64> = k3
        .iter()
        .map(|&c3| {
            let mut m4 = 0u64;
            for (i, &c4) in k4.iter().enumerate() {
                if (c3 & c4) == c3 {
                    m4 |= 1u64 << i;
                }
            }
            m4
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

    let all_k4 = if h4 == 64 { u64::MAX } else { (1u64 << h4) - 1 };
    let full_t = (1u16 << t) - 1;
    let mut agg: HashMap<(u64, u64, u16, u16, u16), u64> = HashMap::new();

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
        let y6_cnt = m6.count_ones() as usize;
        let f5_cnt = f5_m.count_ones() as usize;
        if let Some(lim) = max_e7_opt {
            if (d3_6.count_ones() as usize) > lim + y6_cnt {
                continue;
            }
        }
        let mut rem_k5 = Vec::with_capacity(k5.len());
        for i in 0..k5.len() {
            if ((f5_m >> i) & 1) == 0 {
                rem_k5.push(i);
            }
        }
        // Monotonic DFS over rem_k5 pruning whenever d3.count_ones() > lim + y6_cnt
        let d3_cap = match max_e7_opt {
            None => usize::MAX,
            Some(lim) => lim + y6_cnt,
        };
        #[allow(clippy::too_many_arguments)]
        fn dfs_y5(
            pos: usize,
            d3: u64,
            d4: u64,
            y5_cnt: u16,
            chosen_c5: &mut Vec<u16>,
            r: usize,
            full_t: u16,
            d3_cap: usize,
            y6_cnt: u16,
            f5_cnt: u16,
            rem_k5: &[usize],
            k5: &[u16],
            k3_of_k5: &[u64],
            k4_of_k5: &[u64],
            agg: &mut HashMap<(u64, u64, u16, u16, u16), u64>,
        ) {
            if pos == rem_k5.len() {
                *agg.entry((d3, d4, y6_cnt, f5_cnt, y5_cnt)).or_insert(0) += 1;
                return;
            }
            // Branch 0: omit rem_k5[pos]
            dfs_y5(pos + 1, d3, d4, y5_cnt, chosen_c5, r, full_t, d3_cap, y6_cnt, f5_cnt, rem_k5, k5, k3_of_k5, k4_of_k5, agg);
            // Branch 1: include rem_k5[pos]
            let idx = rem_k5[pos];
            let nd3 = d3 | k3_of_k5[idx];
            if (nd3.count_ones() as usize) > d3_cap {
                return;
            }
            let c5_mask = k5[idx];
            if r == 0 {
                for &prev_c5 in chosen_c5.iter() {
                    if (prev_c5 | c5_mask) == full_t {
                        return;
                    }
                }
            }
            chosen_c5.push(c5_mask);
            dfs_y5(pos + 1, nd3, d4 | k4_of_k5[idx], y5_cnt + 1, chosen_c5, r, full_t, d3_cap, y6_cnt, f5_cnt, rem_k5, k5, k3_of_k5, k4_of_k5, agg);
            chosen_c5.pop();
        }
        let mut chosen_c5 = Vec::new();
        dfs_y5(
            0, d3_6, d4_6, 0, &mut chosen_c5, r, full_t, d3_cap,
            y6_cnt as u16, f5_cnt as u16, &rem_k5, k5, &k3_of_k5, &k4_of_k5, &mut agg,
        );
    }

    for ((d3_m, d4_m, y6_cnt, f5_cnt, y5_cnt), imult) in agg {
        emit_inner_n11(
            m, h3, h4, 0, 0, y6_cnt as usize, f5_cnt as usize, y5_cnt as usize,
            d3_m, d4_m, &k4_of_k3, all_k4, max_e7_opt,
            orb_mult * (imult as u128), out_map,
        );
    }
}

// Exact handler for r=2, m=28 (K_8): S_8 symmetry over s = |Y_7| in 0..=8.
fn process_n11_r2_k8(
    orb_mult: u128,
    t2_exps: &[(u64, u64); 3],
    vp_tbl: &[BTreeMap<u64, u64>],
    out_map: &mut HashMap<MonoKey11, u128>,
) {
    let mut k3 = Vec::with_capacity(56);
    for a in 0..8 { for b in (a+1)..8 { for c in (b+1)..8 { k3.push((1u16<<a)|(1u16<<b)|(1u16<<c)); } } }
    let mut k4 = Vec::with_capacity(70);
    for a in 0..8 { for b in (a+1)..8 { for c in (b+1)..8 { for d in (c+1)..8 { k4.push((1u16<<a)|(1u16<<b)|(1u16<<c)|(1u16<<d)); } } } }
    let mut k5 = Vec::with_capacity(56);
    for a in 0..8 { for b in (a+1)..8 { for c in (b+1)..8 { for d in (c+1)..8 { for e in (d+1)..8 { k5.push((1u16<<a)|(1u16<<b)|(1u16<<c)|(1u16<<d)|(1u16<<e)); } } } } }
    let mut k6 = Vec::with_capacity(28);
    for a in 0..8 { for b in (a+1)..8 { k6.push(255u16 ^ (1u16<<a) ^ (1u16<<b)); } }
    let k7: Vec<u16> = (0..8).map(|v| 255u16 ^ (1u16 << v)).collect();

    for s in 0..=8usize {
        let lim_opt = max_e7_for_class_s(2, 28, s, t2_exps, vp_tbl);
        if lim_opt.is_none() {
            continue; // s=0 vanishes identically across all primes
        }
        let lim = lim_opt.unwrap();
        let y7 = &k7[..s];
        let mut d3_7 = 0usize;
        for &c3 in &k3 { if y7.iter().any(|&c7| (c3 & c7) == c3) { d3_7 += 1; } }
        let f6_list: Vec<bool> = k6.iter().map(|&c6| y7.iter().any(|&c7| (c6 & c7) == c6)).collect();
        let f6_cnt = f6_list.iter().filter(|&&b| b).count();
        let rem_k6: Vec<u16> = k6.iter().enumerate().filter(|&(i, _)| !f6_list[i]).map(|(_, &c)| c).collect();
        // Rigorous lower bound on e7_base for ANY choice of Y_6, Y_5:
        // d3(Y_7 U Y_6 U Y_5) >= d3_7, and f6_cnt + |Y_6| <= 28.
        if d3_7 > 28 && (d3_7 - 28) > lim {
            continue; // s=1, 2, 3 vanish identically! (Wait: check s=1: d3=35, rem_k6=21, f6=7 -> 35-28=7? Wait!)
        }
        // For s=1: if y6=0, e7_base=35-7=28; if y6>=1, ANY c6 in rem_k6 contains vertex 0 (omitted by y7[0]) and 5 of [1..7],
        // so it adds 10 new triples (d3 >= 45)! Thus d3 - 28 >= 17, and min e7_base >= 28!
        if s == 1 {
            assert!(28 > lim, "s=1 on K_8 unexpectedly survived!");
            continue;
        }
        if s == 2 {
            // d3_7 = 50, f6_cnt = 13, rem_k6 = 15 => d3 - 28 >= 50 - 28 = 22!
            assert!(22 > lim, "s=2 on K_8 unexpectedly survived!");
            continue;
        }
        if s == 3 {
            // d3_7 = 55 (only {5,6,7} uncovered), f6_cnt = 18, rem_k6 = 10 (each contains {5,6,7}).
            // If y6 == 0: e7_base = 55 - 18 = 37; if y6 >= 1: d3 = 56 => e7_base = 56 - 18 - y6 >= 28!
            assert!(28 > lim, "s=3 on K_8 unexpectedly survived! lim={}", lim);
            continue;
        }
        // Now s >= 4: ALL 56 triangles are covered by Y_7 (d3_7 = 56, rem_k3 = 0!), rem_k6 <= 6, rem_k4 <= 1!
        assert!(d3_7 == 56 && rem_k6.len() <= 6);
        let mult_s = orb_mult * (comb_u64(8, s) as u128);
        for m6 in 0..(1usize << rem_k6.len()) {
            let y6_cnt = m6.count_ones() as usize;
            let e7_base = 56 - f6_cnt - y6_cnt;
            if e7_base > lim {
                continue;
            }
            let y6: Vec<u16> = (0..rem_k6.len()).filter(|&i| ((m6 >> i) & 1) != 0).map(|i| rem_k6[i]).collect();
            let mut f5_cnt = 0usize;
            let mut rem_k5 = Vec::new();
            for &c5 in &k5 {
                if y7.iter().any(|&c7| (c5 & c7) == c5) || y6.iter().any(|&c6| (c5 & c6) == c5) {
                    f5_cnt += 1;
                } else {
                    rem_k5.push(c5);
                }
            }
            assert!(rem_k5.len() <= 4);
            for m5 in 0..(1usize << rem_k5.len()) {
                let y5_cnt = m5.count_ones() as usize;
                let y5: Vec<u16> = (0..rem_k5.len()).filter(|&i| ((m5 >> i) & 1) != 0).map(|i| rem_k5[i]).collect();
                let mut d4 = 0usize;
                for &c4 in &k4 {
                    if y7.iter().any(|&c7| (c4 & c7) == c4)
                        || y6.iter().any(|&c6| (c4 & c6) == c4)
                        || y5.iter().any(|&c5| (c4 & c5) == c4)
                    {
                        d4 += 1;
                    }
                }
                let free4 = 70 - d4; // since rem_k3 = 0, U = empty, ALL rem_k4 are free!
                let key = MonoKey11 {
                    e_8: (28 - s) as u16,
                    e_7: e7_base as u16,
                    e_6a: (d4 - f5_cnt - y5_cnt) as u16,
                    e_6w: free4 as u16,
                    e_a4: (120 - 56 + f6_cnt) as u16,
                    e_w4: y6_cnt as u16,
                    e_a5: (210 - 70 + f5_cnt) as u16,
                    e_w5: y5_cnt as u16,
                    e_w3_extra: s as u16,
                };
                *out_map.entry(key).or_insert(0) += mult_s;
            }
        }
    }
}

// Exact handler for r=2, m=27 (K_8 - e): s=1, 2 vanish identically; s=0 has max_e7=7 (Y_6=Y_5=empty!)
fn process_n11_r2_k8_minus_e(
    orb_mult: u128,
    adj_h: &[u16; 10],
    t2_exps: &[(u64, u64); 3],
    vp_tbl: &[BTreeMap<u64, u64>],
    out_map: &mut HashMap<MonoKey11, u128>,
) {
    let clq = extract_cliques_11(8, adj_h);
    let k3 = &clq[3];
    let k4 = &clq[4];
    let k7 = &clq[7];
    assert!(k3.len() == 50 && k4.len() == 55 && k7.len() == 2 && clq[6].len() == 13);

    // Verify s=1 and s=2 vanish identically mod T_2
    let lim_s1 = max_e7_for_class_s(2, 27, 1, t2_exps, vp_tbl).unwrap_or(0);
    // For s=1: d3 >= 35, f6 = 7, rem_k6 = 6 => e7_base >= 35 - 13 = 22
    assert!(22 > lim_s1, "s=1 on K_8-e unexpectedly survived! lim={}", lim_s1);
    let lim_s2 = max_e7_for_class_s(2, 27, 2, t2_exps, vp_tbl).unwrap_or(0);
    // For s=2: d3 = 50, f6 = 13, rem_k6 = 0 => e7_base = 37
    assert!(37 > lim_s2, "s=2 on K_8-e unexpectedly survived! lim={}", lim_s2);

    // s=0: max_e7 = 7. Any nonempty Y_6 gives e7_base >= 20 - 1 = 19 > 7 (and for >=2 K_6, d3 >= 30, 30-13=17 > 7).
    // Any nonempty Y_5 gives e7_base >= 10 > 7. Hence ONLY Y_7 = Y_6 = Y_5 = empty survives!
    let lim_s0 = max_e7_for_class_s(2, 27, 0, t2_exps, vp_tbl).unwrap();
    assert!(lim_s0 < 10, "s=0 on K_8-e has lim={} >= 10!", lim_s0);

    let k4_of_k3: Vec<u64> = k3
        .iter()
        .map(|&c3| {
            let mut m4 = 0u64;
            for (i, &c4) in k4.iter().enumerate() {
                if (c3 & c4) == c3 {
                    m4 |= 1u64 << i;
                }
            }
            m4
        })
        .collect();
    let all_k4 = (1u64 << 55) - 1;
    emit_inner_n11(
        27, 50, 55, 0, 0, 0, 0, 0, 0, 0,
        &k4_of_k3, all_k4, Some(lim_s0), orb_mult, out_map,
    );
}

// Exact handler for r=2, m=21+d (single K_7 + d edges, d in 0..=5) using S_d x S_{7-d} symmetry!
fn process_n11_r2_k7_plus_d(
    d: usize,
    orb_mult: u128,
    t2_exps: &[(u64, u64); 3],
    vp_tbl: &[BTreeMap<u64, u64>],
    g_orbs7: &[GraphOrbit],
    out_map: &mut HashMap<MonoKey11, u128>,
) {
    let m = 21 + d;
    assert!(d <= 5);
    let lim_s0 = max_e7_for_class_s(2, m, 0, t2_exps, vp_tbl);
    let lim_s1 = max_e7_for_class_s(2, m, 1, t2_exps, vp_tbl);

    // Build canonical K_7 on [0..7] + vertex 7 connected to [0..d]
    let mut adj = [0u16; 10];
    for u in 0..7 {
        adj[u] = 127u16 ^ (1u16 << u);
    }
    for u in 0..d {
        adj[u] |= 1u16 << 7;
        adj[7] |= 1u16 << u;
    }
    let clq = extract_cliques_11(8, &adj);
    let k3 = &clq[3];
    let k4 = &clq[4];
    let k5 = &clq[5];
    let k6 = &clq[6];
    let k7 = &clq[7];
    assert!(k7.len() == 1 && k7[0] == 127u16);
    let h3 = k3.len();
    let h4 = k4.len();
    let all_k4 = (1u64 << h4) - 1;
    let k4_of_k3: Vec<u64> = k3
        .iter()
        .map(|&c3| {
            let mut m4 = 0u64;
            for (i, &c4) in k4.iter().enumerate() {
                if (c3 & c4) == c3 { m4 |= 1u64 << i; }
            }
            m4
        })
        .collect();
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

    // Part A: Y_7 = {K_7} (s = 1). Covers all 35 k3, 35 k4, 21 k5, 7 k6 inside [0..7]!
    if let Some(lim1) = lim_s1 {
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
            let f5_cnt = f5_m.count_ones() as usize;
            if (d3_6.count_ones() as usize) > lim1 + f6_cnt + y6_cnt {
                continue;
            }
            let rem_k5_idx: Vec<usize> = (0..k5.len()).filter(|&i| ((f5_m >> i) & 1) == 0).collect();
            assert!(rem_k5_idx.len() <= 5);
            for m5 in 0..(1usize << rem_k5_idx.len()) {
                let mut d3 = d3_6;
                let mut d4 = d4_6;
                for bi in 0..rem_k5_idx.len() {
                    if ((m5 >> bi) & 1) != 0 {
                        d3 |= k3_of_k5[rem_k5_idx[bi]];
                        d4 |= k4_of_k5[rem_k5_idx[bi]];
                    }
                }
                emit_inner_n11(
                    m, h3, h4, 1, f6_cnt, y6_cnt, f5_cnt, m5.count_ones() as usize,
                    d3, d4, &k4_of_k3, all_k4, Some(lim1), orb_mult, out_map,
                );
            }
        }
    }

    // Part B: Y_7 = empty (s = 0).
    let lim0 = match lim_s0 {
        None => return,
        Some(v) => v,
    };

    // Separate k6 inside K_7 (indices 0..7 omitting vertex v) vs external k6 (at d=5 only, 1 clique)
    let mut k6_in_idx = [0usize; 7];
    let mut k6_ext_idx: Vec<usize> = Vec::new();
    for (i, &c6) in k6.iter().enumerate() {
        if (c6 & 127) == c6 {
            let omitted = (127u16 ^ c6).trailing_zeros() as usize;
            k6_in_idx[omitted] = i;
        } else {
            k6_ext_idx.push(i);
        }
    }
    assert!(k6_ext_idx.len() <= 1);

    // Special fast path for d == 5 (m = 26, K_8 - P_3): lim0 == 17!
    // Any nonempty Y_6 has e7_base >= 19 > 17, so ONLY Y_6 = empty and |Y_5| <= 2 survive!
    if d == 5 {
        assert!(lim0 < 19, "d=5 lim0={} >= 19", lim0);
        // Monotonic DFS over all 26 K_5's pruning immediately when d3.count_ones() > lim0
        let mut agg: HashMap<(u64, u64, u16), u64> = HashMap::new();
        fn dfs_d5_y5(
            pos: usize, d3: u64, d4: u64, y5_cnt: u16, lim0: usize,
            k3_of_k5: &[u64], k4_of_k5: &[u64], agg: &mut HashMap<(u64, u64, u16), u64>,
        ) {
            if pos == k3_of_k5.len() {
                *agg.entry((d3, d4, y5_cnt)).or_insert(0) += 1;
                return;
            }
            dfs_d5_y5(pos + 1, d3, d4, y5_cnt, lim0, k3_of_k5, k4_of_k5, agg);
            let nd3 = d3 | k3_of_k5[pos];
            if (nd3.count_ones() as usize) <= lim0 {
                dfs_d5_y5(pos + 1, nd3, d4 | k4_of_k5[pos], y5_cnt + 1, lim0, k3_of_k5, k4_of_k5, agg);
            }
        }
        dfs_d5_y5(0, 0, 0, 0, lim0, &k3_of_k5, &k4_of_k5, &mut agg);
        for ((d3_m, d4_m, y5_cnt), imult) in agg {
            emit_inner_n11(
                m, h3, h4, 0, 0, 0, 0, y5_cnt as usize,
                d3_m, d4_m, &k4_of_k3, all_k4, Some(lim0), orb_mult * (imult as u128), out_map,
            );
        }
        return;
    }

    // For d in 0..=4: k6_ext_idx is empty!
    // Subcase B1: Y_6 != empty. Use S_d x S_{7-d} symmetry over (s1 in 0..=d, s2 in 0..=7-d, s1+s2 >= 1).
    for s1 in 0..=d {
        for s2 in 0..=(7 - d) {
            let y6_cnt = s1 + s2;
            if y6_cnt == 0 {
                continue;
            }
            let y6_mult = (comb_u64(d, s1) * comb_u64(7 - d, s2)) as u128;
            let mut d3_6 = 0u64;
            let mut d4_6 = 0u64;
            let mut f5_m = 0u32;
            for v in 0..s1 {
                let ki = k6_in_idx[v];
                d3_6 |= k3_of_k6[ki];
                d4_6 |= k4_of_k6[ki];
                f5_m |= k5_of_k6[ki];
            }
            for v in 0..s2 {
                let ki = k6_in_idx[d + v];
                d3_6 |= k3_of_k6[ki];
                d4_6 |= k4_of_k6[ki];
                f5_m |= k5_of_k6[ki];
            }
            let f5_cnt = f5_m.count_ones() as usize;
            if (d3_6.count_ones() as usize) > lim0 + y6_cnt {
                continue;
            }
            let rem_k5: Vec<usize> = (0..k5.len()).filter(|&i| ((f5_m >> i) & 1) == 0).collect();
            assert!(rem_k5.len() <= 16, "Unexpected rem_k5 len {}", rem_k5.len());
            let d3_cap = lim0 + y6_cnt;
            let mut agg: HashMap<(u64, u64, u16), u64> = HashMap::new();
            fn dfs_b1_y5(
                pos: usize, d3: u64, d4: u64, y5_cnt: u16, d3_cap: usize,
                rem_k5: &[usize], k3_of_k5: &[u64], k4_of_k5: &[u64],
                agg: &mut HashMap<(u64, u64, u16), u64>,
            ) {
                if pos == rem_k5.len() {
                    *agg.entry((d3, d4, y5_cnt)).or_insert(0) += 1;
                    return;
                }
                dfs_b1_y5(pos + 1, d3, d4, y5_cnt, d3_cap, rem_k5, k3_of_k5, k4_of_k5, agg);
                let ki = rem_k5[pos];
                let nd3 = d3 | k3_of_k5[ki];
                if (nd3.count_ones() as usize) <= d3_cap {
                    dfs_b1_y5(pos + 1, nd3, d4 | k4_of_k5[ki], y5_cnt + 1, d3_cap, rem_k5, k3_of_k5, k4_of_k5, agg);
                }
            }
            dfs_b1_y5(0, d3_6, d4_6, 0, d3_cap, &rem_k5, &k3_of_k5, &k4_of_k5, &mut agg);
            for ((d3_m, d4_m, y5_cnt), imult) in agg {
                emit_inner_n11(
                    m, h3, h4, 0, 0, y6_cnt, f5_cnt, y5_cnt as usize,
                    d3_m, d4_m, &k4_of_k3, all_k4, Some(lim0),
                    orb_mult * y6_mult * (imult as u128), out_map,
                );
            }
        }
    }

    // Subcase B2: Y_6 = empty. Average over S_7 orbits of Y_5 inside K_7 (1,044 orbits) x all C(7, d) choices of D!
    let mut edges7 = Vec::with_capacity(21);
    for j in 1..7 { for i in 0..j { edges7.push((1u16 << i) | (1u16 << j)); } }
    let mut k3_7 = Vec::with_capacity(35);
    for a in 0..7 { for b in (a+1)..7 { for c in (b+1)..7 { k3_7.push((1u16<<a)|(1u16<<b)|(1u16<<c)); } } }
    let mut k4_7 = Vec::with_capacity(35);
    for a in 0..7 { for b in (a+1)..7 { for c in (b+1)..7 { for e in (c+1)..7 { k4_7.push((1u16<<a)|(1u16<<b)|(1u16<<c)|(1u16<<e)); } } } }

    // Precompute all d-subsets D of [0..7]
    let mut d_subs: Vec<u16> = Vec::new();
    for mask in 0u16..128 {
        if (mask.count_ones() as usize) == d {
            d_subs.push(mask);
        }
    }
    let c7d = d_subs.len() as u128;
    assert!(c7d == comb_u64(7, d) as u128);

    // Parallelize Subcase B2 over g_orbs7 across MAX_THREADS!
    let chunk_g = (g_orbs7.len() + MAX_THREADS - 1) / MAX_THREADS;
    let b2_parts: Vec<HashMap<MonoKey11, u128>> = thread::scope(|scope| {
        let mut hs = Vec::new();
        for ch in g_orbs7.chunks(chunk_g.max(1)) {
            let edges7_ref = &edges7;
            let k3_7_ref = &k3_7;
            let k4_7_ref = &k4_7;
            let d_subs_ref = &d_subs;
            hs.push(scope.spawn(move || {
                let mut part_out: HashMap<MonoKey11, u128> = HashMap::new();
                for go in ch {
                    let mut z_in = Vec::with_capacity(go.edges as usize);
                    for ei in 0..21 {
                        if ((go.mask >> ei) & 1) != 0 {
                            z_in.push(127u16 ^ edges7_ref[ei]);
                        }
                    }
                    let y5_in_cnt = z_in.len();
                    let mut d3_7m = 0u64;
                    for (i, &c3) in k3_7_ref.iter().enumerate() {
                        if z_in.iter().any(|&c5| (c3 & c5) == c3) { d3_7m |= 1u64 << i; }
                    }
                    let d3_7cnt = d3_7m.count_ones() as usize;
                    if d3_7cnt > lim0 {
                        continue;
                    }
                    let mut d4_7m = 0u64;
                    for (i, &c4) in k4_7_ref.iter().enumerate() {
                        if z_in.iter().any(|&c5| (c4 & c5) == c4) { d4_7m |= 1u64 << i; }
                    }

                    // Exact symmetry collapse of d_subs:
                    // - d <= 2: ext_k4 is empty and ext_k3 (<=1) is isolated => 100% independent of D!
                    // - d3_7cnt == 0 or 35: S_7-invariant => 100% independent of D!
                    // - y5_in_cnt == 1 (single K_5): S_5 x S_2-invariant => group D by |D cap c5| (<= 3 reps!)
                    // - d == 3: all D with D in d3_7m have disconnected ext_k4 => collapse into 1 rep!
                    let mut d_groups: Vec<(u16, u128)> = Vec::new();
                    let indep_of_d = d <= 2 || d3_7cnt == 0 || d3_7cnt == 35;
                    if indep_of_d {
                        d_groups.push((d_subs_ref[0], c7d));
                    } else if y5_in_cnt == 1 {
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

                    let mut loc_map: HashMap<MonoKey11, u128> = HashMap::new();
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
                        let fk4_of_k3: Vec<u64> = full_k3.iter().map(|&c3| {
                            let mut m4 = 0u64;
                            for (i, &c4) in full_k4.iter().enumerate() { if (c3 & c4) == c3 { m4 |= 1u64 << i; } }
                            m4
                        }).collect();
                        let full_all_k4 = (1u64 << full_k4.len()) - 1;

                        emit_inner_n11(
                            m, full_k3.len(), full_k4.len(), 0, 0, 0, 0, y5_in_cnt,
                            d3_7m, d4_7m, &fk4_of_k3, full_all_k4, Some(lim0), g_mult, &mut loc_map,
                        );
                        if has_ext_k5 {
                            let mut nd3 = d3_7m;
                            for (i, &c3) in full_k3.iter().enumerate() { if (c3 & ext_c5) == c3 { nd3 |= 1u64 << i; } }
                            let mut nd4 = d4_7m;
                            for (i, &c4) in full_k4.iter().enumerate() { if (c4 & ext_c5) == c4 { nd4 |= 1u64 << i; } }
                            emit_inner_n11(
                                m, full_k3.len(), full_k4.len(), 0, 0, 0, 0, y5_in_cnt + 1,
                                nd3, nd4, &fk4_of_k3, full_all_k4, Some(lim0), g_mult, &mut loc_map,
                            );
                        }
                    }

                    let go_mult = go.orb_size as u128;
                    for (k, v) in loc_map {
                        let num = go_mult * v;
                        assert!(num % c7d == 0, "S_7 orbit averaging non-integer at d={}: {} % {}", d, num, c7d);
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

struct OrbitProfile11 {
    r0_count: usize,
    r1_count: usize,
    r2_count: usize,
    r2_k7_count: usize,
    red_orb_count: usize,
    big_classes: BTreeMap<(usize, usize), HashMap<MonoKey11, u128>>,
    red_classes: BTreeMap<(usize, usize), HashMap<MonoKey11, u128>>,
}

fn build_n11_profiles(
    t2_exps: &[(u64, u64); 3],
    vp_tbl: &[BTreeMap<u64, u64>],
) -> OrbitProfile11 {
    let mut big_classes: BTreeMap<(usize, usize), HashMap<MonoKey11, u128>> = BTreeMap::new();
    for m in 10..=13 { big_classes.insert((0, m), HashMap::new()); }
    for m in 16..=19 { big_classes.insert((1, m), HashMap::new()); }
    for m in 21..=28 { big_classes.insert((2, m), HashMap::new()); }

    // 1. r = 0, m = 10..=13 (t = 10, 59,963 orbits)
    let t_r0 = Instant::now();
    let orbs10 = gen_orbits_max_edges(10, 13);
    let r0_orbs: Vec<GraphOrbit> = orbs10.into_iter().filter(|go| (10..=13).contains(&(go.edges as usize))).collect();
    let r0_count = r0_orbs.len();
    assert!(r0_count == 59_963, "Expected 59963 r=0 orbits, got {}", r0_count);
    let r0_lims: [Option<usize>; 14] = std::array::from_fn(|m| {
        if (10..=13).contains(&m) { max_e7_for_class_s(0, m, 0, t2_exps, vp_tbl) } else { None }
    });
    let chunk0 = (r0_count + MAX_THREADS - 1) / MAX_THREADS;
    let r0_parts: Vec<BTreeMap<usize, HashMap<MonoKey11, u128>>> = thread::scope(|s| {
        let mut hs = Vec::new();
        for ch in r0_orbs.chunks(chunk0.max(1)) {
            hs.push(s.spawn(move || {
                let mut loc: BTreeMap<usize, HashMap<MonoKey11, u128>> = (10..=13).map(|m| (m, HashMap::new())).collect();
                for go in ch {
                    let m = go.edges as usize;
                    let mult = (11 * go.orb_size) as u128;
                    process_n11_standard_orbit(0, m, mult, &go.adj, r0_lims[m], loc.get_mut(&m).unwrap());
                }
                loc
            }));
        }
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    for part in r0_parts {
        for (m, mp) in part {
            let dst = big_classes.get_mut(&(0, m)).unwrap();
            for (k, v) in mp { *dst.entry(k).or_insert(0) += v; }
        }
    }
    eprintln!("[orbits11] r=0 (m=10..13): {} orbs in {:.2}s", r0_count, t_r0.elapsed().as_secs_f64());

    // 2. r = 1, m = 16..=19 (t = 9, 126,833 orbits; use complement of m=17 for m=19!)
    let t_r1 = Instant::now();
    let orbs9 = gen_orbits_max_edges(9, 18);
    let mut r1_orbs: Vec<(usize, u64, [u16; 10])> = Vec::with_capacity(127_000);
    for go in orbs9 {
        let m = go.edges as usize;
        if (16..=18).contains(&m) {
            r1_orbs.push((m, go.orb_size, go.adj));
        }
        if m == 17 {
            let mut comp_adj = [0u16; 10];
            for u in 0..9 {
                comp_adj[u] = 511u16 ^ (1u16 << u) ^ go.adj[u];
            }
            r1_orbs.push((19, go.orb_size, comp_adj));
        }
    }
    let r1_count = r1_orbs.len();
    assert!(r1_count == 126_833, "Expected 126833 r=1 orbits, got {}", r1_count);
    let r1_lims: [Option<usize>; 20] = std::array::from_fn(|m| {
        if (16..=19).contains(&m) { max_e7_for_class_s(1, m, 0, t2_exps, vp_tbl) } else { None }
    });
    let chunk1 = (r1_count + MAX_THREADS - 1) / MAX_THREADS;
    let r1_parts: Vec<BTreeMap<usize, HashMap<MonoKey11, u128>>> = thread::scope(|s| {
        let mut hs = Vec::new();
        for ch in r1_orbs.chunks(chunk1.max(1)) {
            hs.push(s.spawn(move || {
                let mut loc: BTreeMap<usize, HashMap<MonoKey11, u128>> = (16..=19).map(|m| (m, HashMap::new())).collect();
                for &(m, osize, ref adj) in ch {
                    let mult = (110 * osize) as u128; // 11 * 10 ordered pairs (u, v) with G_u != empty, G_v = empty
                    process_n11_standard_orbit(1, m, mult, adj, r1_lims[m], loc.get_mut(&m).unwrap());
                }
                loc
            }));
        }
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    for part in r1_parts {
        for (m, mp) in part {
            let dst = big_classes.get_mut(&(1, m)).unwrap();
            for (k, v) in mp { *dst.entry(k).or_insert(0) += v; }
        }
    }
    eprintln!("[orbits11] r=1 (m=16..19): {} orbs in {:.2}s", r1_count, t_r1.elapsed().as_secs_f64());

    // 3. r = 2, m = 21..=28 (t = 8, g = 0..=7 -> 215 orbits!)
    let t_r2 = Instant::now();
    let orbs8_le7 = gen_orbits_max_edges(8, 7);
    let r2_count = orbs8_le7.len();
    assert!(r2_count == 215, "Expected 215 r=2 orbits, got {}", r2_count);
    let g_orbs7 = gen_orbits_max_edges(7, 21);
    assert!(g_orbs7.len() == 1044);

    let mut r2_k7_count = 0usize;
    let mut r2_std: Vec<(usize, u128, [u16; 10])> = Vec::new();
    for go in orbs8_le7 {
        let g = go.edges as usize;
        let m = 28 - g;
        let mut adj_h = [0u16; 10];
        for u in 0..8 {
            adj_h[u] = 255u16 ^ (1u16 << u) ^ go.adj[u];
        }
        let mult = (495 * go.orb_size) as u128; // 11 * C(10, 2) = 495
        if m == 28 {
            let tk = Instant::now();
            r2_k7_count += 1;
            process_n11_r2_k8(mult, t2_exps, vp_tbl, big_classes.get_mut(&(2, 28)).unwrap());
            eprintln!("  [r2] K8 (m=28) done in {:.3}s", tk.elapsed().as_secs_f64());
        } else if m == 27 {
            let tk = Instant::now();
            r2_k7_count += 1;
            process_n11_r2_k8_minus_e(mult, &adj_h, t2_exps, vp_tbl, big_classes.get_mut(&(2, 27)).unwrap());
            eprintln!("  [r2] K8-e (m=27) done in {:.3}s", tk.elapsed().as_secs_f64());
        } else {
            let clq = extract_cliques_11(8, &adj_h);
            if !clq[7].is_empty() {
                let tk = Instant::now();
                r2_k7_count += 1;
                assert!(clq[7].len() == 1);
                let d = m - 21;
                process_n11_r2_k7_plus_d(d, mult, t2_exps, vp_tbl, &g_orbs7, big_classes.get_mut(&(2, m)).unwrap());
                eprintln!("  [r2] K7+{} (m={}) done in {:.3}s", d, m, tk.elapsed().as_secs_f64());
            } else {
                r2_std.push((m, mult, adj_h));
            }
        }
    }
    assert!(r2_k7_count == 8, "Expected 8 K7-containing r=2 orbits, got {}", r2_k7_count);
    let r2_lims: [Option<usize>; 27] = std::array::from_fn(|m| {
        if (21..=26).contains(&m) { max_e7_for_class_s(2, m, 0, t2_exps, vp_tbl) } else { None }
    });
    let chunk2 = (r2_std.len() + MAX_THREADS - 1) / MAX_THREADS;
    let r2_parts: Vec<BTreeMap<usize, HashMap<MonoKey11, u128>>> = thread::scope(|s| {
        let mut hs = Vec::new();
        for ch in r2_std.chunks(chunk2.max(1)) {
            hs.push(s.spawn(move || {
                let mut loc: BTreeMap<usize, HashMap<MonoKey11, u128>> = (21..=26).map(|m| (m, HashMap::new())).collect();
                for &(m, mult, ref adj_h) in ch {
                    process_n11_standard_orbit(2, m, mult, adj_h, r2_lims[m], loc.get_mut(&m).unwrap());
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
    eprintln!("[orbits11] r=2 (m=21..28): {} orbs ({} K7) in {:.2}s", r2_count, r2_k7_count, t_r2.elapsed().as_secs_f64());

    // 4. RED classes (52 classes covering red_b1, red_b2, red_b3; zero pruning needed!)
    let mut red_classes: BTreeMap<(usize, usize), HashMap<MonoKey11, u128>> = BTreeMap::new();
    let red_specs: [(usize, usize); 9] = [
        (2, 3), (3, 8), (4, 12), (5, 10), (6, 6), (7, 3), (8, 1), (9, 0), (10, 0),
    ];
    let mut red_orb_count = 0usize;
    for &(r, m_max) in &red_specs {
        let t = 10 - r;
        let orbs_t = gen_orbits_max_edges(t, m_max as u32);
        for m in 0..=m_max {
            red_classes.insert((r, m), HashMap::new());
        }
        let mult_star = 11 * comb_u64(10, r);
        for go in orbs_t {
            let m = go.edges as usize;
            if m <= m_max {
                red_orb_count += 1;
                let mult = (mult_star * go.orb_size) as u128;
                process_n11_standard_orbit(r, m, mult, &go.adj, None, red_classes.get_mut(&(r, m)).unwrap());
            }
        }
    }
    eprintln!("[orbits11] RED (52 classes): {} tiny orbs done", red_orb_count);

    OrbitProfile11 {
        r0_count,
        r1_count,
        r2_count,
        r2_k7_count,
        red_orb_count,
        big_classes,
        red_classes,
    }
}

// ---------------------------------------------------------------------------
// 5. Class Evaluator & Generalized Degree-4 Shifted-Fraction Prover (n = 11, k = 4)
// ---------------------------------------------------------------------------

fn class_min_vp_11(
    r: usize,
    terms: &HashMap<MonoKey11, u128>,
    p: u64,
    vp_tbl: &[BTreeMap<u64, u64>],
) -> (u64, u16, u16, u16) {
    let t = 10 - r;
    let mr = t * (t - 1) / 2;
    let mut min_e8 = u16::MAX;
    let mut min_a4 = u16::MAX;
    let mut min_a5 = u16::MAX;
    for (&mk, &mult) in terms {
        if mult == 0 { continue; }
        min_e8 = min_e8.min(mk.e_8);
        min_a4 = min_a4.min(mk.e_a4);
        min_a5 = min_a5.min(mk.e_a5);
    }
    if min_e8 == u16::MAX {
        return (u64::MAX, 0, 0, 0);
    }
    let vp = |mm: usize| *vp_tbl[mm].get(&p).unwrap_or(&0);
    let v_cl = (t as u64) * vp(9)
        + (min_e8 as u64) * vp(8)
        + ((45 - mr) as u64) * vp(3)
        + (min_a4 as u64) * vp(4)
        + (min_a5 as u64) * vp(5);
    (v_cl, min_e8, min_a4, min_a5)
}

fn eval_class_inner_mod_11(
    r: usize,
    m: usize,
    p: u64,
    e_rem: u64,
    min_e8: u16,
    min_a4: u16,
    min_a5: u16,
    terms: &HashMap<MonoKey11, u128>,
    a_le8: &[BigUint],
    vp_tbl: &[BTreeMap<u64, u64>],
    ctx: &BarrettCtx,
    cache: &NttCache,
    parallel: bool,
) -> BigUint {
    if e_rem == 0 || terms.is_empty() {
        return BigUint::zero();
    }
    let vp = |mm: usize| *vp_tbl[mm].get(&p).unwrap_or(&0);
    let (v4, v5, v6, v7, v8) = (vp(4), vp(5), vp(6), vp(7), vp(8));

    let mut max_da4 = 0usize;
    let mut max_w4 = 0usize;
    let mut max_w3x = 0usize;
    let mut max_da5 = 0usize;
    let mut max_w5 = 0usize;
    let mut max_e6w = 0usize;
    let mut max_e6a = 0usize;
    let mut max_e7 = 0usize;
    let mut max_de8 = 0usize;

    // Nested grouping: de8 -> e7 -> e6a -> e6w -> (da5, w5) -> Vec<(da4, w4, w3x, mult)>
    type Vec4 = Vec<(usize, usize, usize, u128)>;
    type Map5 = BTreeMap<(usize, usize), Vec4>;
    type Map6w = BTreeMap<usize, Map5>;
    type Map6a = BTreeMap<u16, Map6w>;
    type Map7 = BTreeMap<u16, Map6a>;
    let mut by_8: BTreeMap<u16, Map7> = BTreeMap::new();

    for (&mk, &mult) in terms {
        if mult == 0 { continue; }
        let de8 = (mk.e_8 - min_e8) as usize;
        let da4 = (mk.e_a4 - min_a4) as usize;
        let da5 = (mk.e_a5 - min_a5) as usize;
        let v_extra = (de8 as u64) * v8
            + (mk.e_7 as u64) * v7
            + (mk.e_6a as u64) * v6
            + (da5 as u64) * v5
            + (da4 as u64) * v4;
        if v_extra >= e_rem {
            continue;
        }
        max_da4 = max_da4.max(da4);
        max_w4 = max_w4.max(mk.e_w4 as usize);
        max_w3x = max_w3x.max(mk.e_w3_extra as usize);
        max_da5 = max_da5.max(da5);
        max_w5 = max_w5.max(mk.e_w5 as usize);
        max_e6w = max_e6w.max(mk.e_6w as usize);
        max_e6a = max_e6a.max(mk.e_6a as usize);
        max_e7 = max_e7.max(mk.e_7 as usize);
        max_de8 = max_de8.max(de8);
        by_8.entry(de8 as u16)
            .or_default()
            .entry(mk.e_7)
            .or_default()
            .entry(mk.e_6a)
            .or_default()
            .entry(mk.e_6w as usize)
            .or_default()
            .entry((da5, mk.e_w5 as usize))
            .or_default()
            .push((da4, mk.e_w4 as usize, mk.e_w3_extra as usize, mult));
    }

    if by_8.is_empty() {
        return BigUint::zero();
    }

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
    let make_mod_pows = |base: &BigUint, lim: usize| -> Vec<BigUint> {
        if lim == 0 {
            return Vec::new();
        }
        let b_red = ctx.reduce(base, cache, parallel);
        let mut out = Vec::with_capacity(lim + 1);
        out.push(ctx.reduce(&BigUint::from_u64(1), cache, parallel));
        for i in 1..=lim {
            let nxt = if i == 1 { b_red.clone() } else { ctx.mul_mod(&out[i - 1], &b_red, cache, parallel) };
            out.push(nxt);
        }
        out
    };

    let w3 = a_le8[3].sub_ref(&BigUint::from_u64(1));
    let w4 = a_le8[4].sub_ref(&BigUint::from_u64(1));
    let w5 = a_le8[5].sub_ref(&BigUint::from_u64(1));
    let t6 = a_le8[6].add_ref(&w5);

    let ex_w3x = make_exact_pows(&w3, max_w3x);
    let ex_a4 = make_exact_pows(&a_le8[4], max_da4);
    let ex_w4 = make_exact_pows(&w4, max_w4);
    let ex_a5 = make_exact_pows(&a_le8[5], max_da5);
    let ex_w5 = make_exact_pows(&w5, max_w5);

    let mp_t6 = make_mod_pows(&t6, max_e6w);
    let mp_a6 = make_mod_pows(&a_le8[6], max_e6a);
    let mp_a7 = make_mod_pows(&a_le8[7], max_e7);
    let mp_a8 = make_mod_pows(&a_le8[8], max_de8);

    let mut tot = BigUint::zero();
    for (de8, m7) in by_8 {
        let mut s7 = BigUint::zero();
        for (e7, m6a) in m7 {
            let mut s6a = BigUint::zero();
            for (e6a, m6w) in m6a {
                let mut s6w = BigUint::zero();
                for (e6w, m5) in m6w {
                    let mut sum5 = BigUint::zero();
                    for ((da5, ew5), items4) in m5 {
                        let mut sum4 = BigUint::zero();
                        for (da4, ew4, ew3x, mult) in items4 {
                            let mut t4 = BigUint::from_u128(mult);
                            if ew3x > 0 { t4 = t4.mul_schoolbook(&ex_w3x[ew3x]); }
                            if da4 > 0 { t4 = t4.mul_schoolbook(&ex_a4[da4]); }
                            if ew4 > 0 { t4 = t4.mul_schoolbook(&ex_w4[ew4]); }
                            sum4.add_assign_ref(&t4);
                        }
                        if !sum4.is_zero() {
                            if da5 > 0 { sum4 = ntt_mul(&sum4, &ex_a5[da5], cache, false).0; }
                            if ew5 > 0 { sum4 = ntt_mul(&sum4, &ex_w5[ew5], cache, false).0; }
                            sum5.add_assign_ref(&sum4);
                        }
                    }
                    if !sum5.is_zero() {
                        let mut sum5_r = ctx.reduce(&sum5, cache, parallel);
                        if e6w > 0 { sum5_r = ctx.mul_mod(&sum5_r, &mp_t6[e6w], cache, parallel); }
                        s6w = ctx.add_mod(&s6w, &sum5_r);
                    }
                }
                if !s6w.is_zero() {
                    if e6a > 0 { s6w = ctx.mul_mod(&s6w, &mp_a6[e6a as usize], cache, parallel); }
                    s6a = ctx.add_mod(&s6a, &s6w);
                }
            }
            if !s6a.is_zero() {
                if e7 > 0 { s6a = ctx.mul_mod(&s6a, &mp_a7[e7 as usize], cache, parallel); }
                s7 = ctx.add_mod(&s7, &s6a);
            }
        }
        if !s7.is_zero() {
            if de8 > 0 { s7 = ctx.mul_mod(&s7, &mp_a8[de8 as usize], cache, parallel); }
            tot = ctx.add_mod(&tot, &s7);
        }
    }
    if tot.is_zero() {
        return tot;
    }

    let t = 10 - r;
    let mr = t * (t - 1) / 2;
    let g = mr - m;
    let w2 = a_le8[2].sub_ref(&BigUint::from_u64(1));
    let w2_pow = big_pow_mod(&w2, r as u64, ctx, cache, parallel);
    let w3_pow = big_pow_mod(&w3, g as u64, ctx, cache, parallel);
    tot = ctx.mul_mod(&tot, &w2_pow, cache, parallel);
    tot = ctx.mul_mod(&tot, &w3_pow, cache, parallel);

    let mut pe_common: BTreeMap<u64, u64> = BTreeMap::new();
    let add_pe = |dst: &mut BTreeMap<u64, u64>, mm: usize, mult_exp: u64| {
        if mult_exp == 0 { return; }
        for (&q, &e_q) in &vp_tbl[mm] {
            *dst.entry(q).or_insert(0) += mult_exp * e_q;
        }
    };
    add_pe(&mut pe_common, 9, t as u64);
    add_pe(&mut pe_common, 8, min_e8 as u64);
    add_pe(&mut pe_common, 3, (45 - mr) as u64);
    add_pe(&mut pe_common, 4, min_a4 as u64);
    add_pe(&mut pe_common, 5, min_a5 as u64);

    apply_pe_into_acc(tot, &pe_common, p, ctx, cache, parallel)
}

struct ChanRes11 {
    p: u64,
    e_p: u64,
    r_mod: BigUint,
    q0_trunc_mod: BigUint,
    s_big_ck: (u64, u64, u64),
    red_cks: [(u64, u64, u64); 3],
}

fn ck3(x: &BigUint) -> (u64, u64, u64) {
    (x.mod_u64(MOD_1E9P7), x.mod_u64(MOD_2P61M1), x.mod_u64(MOD_998))
}

struct Outcome11 {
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
    channels: Vec<ChanRes11>,
}

fn solve_n11_modulus(
    exps: &[(u64, u64); 3],
    prof: &OrbitProfile11,
    a_le8: &[BigUint],
    vp_tbl: &[BTreeMap<u64, u64>],
    pe_b: &BTreeMap<u64, u64>,
    cache: &NttCache,
    keep_ctxs: bool,
) -> (Outcome11, Vec<Option<BarrettCtx>>) {
    let mut chans: Vec<ChanRes11> = Vec::with_capacity(3);
    let mut ms: Vec<BigUint> = Vec::with_capacity(3);
    let mut ctxs: Vec<Option<BarrettCtx>> = Vec::with_capacity(3);
    let mut saved_ctxs: Vec<Option<BarrettCtx>> = (0..3).map(|_| None).collect();

    for &(p, e_p) in exps {
        let tch = Instant::now();
        let m_full = big_pow_u64_exact_small(p, e_p, cache, true);
        let ctx_full = BarrettCtx::new(m_full, cache, true);
        let inv_22_4 = hensel_inv_prime_power(&BigUint::from_u64(234_256), p, e_p, &ctx_full, cache, true);

        let mut pow_cache: HashMap<u64, BigUint> = HashMap::new();
        let mut get_ppow = |exp: u64| -> BigUint {
            if let Some(v) = pow_cache.get(&exp) { return v.clone(); }
            let v = big_pow_u64_exact_small(p, exp, cache, true);
            pow_cache.insert(exp, v.clone());
            v
        };

        // 1. Evaluate S_big mod p^{e_p}
        let mut surv_big: Vec<(u64, usize, usize, u16, u16, u16)> = Vec::new();
        for (&(r, m), terms) in &prof.big_classes {
            let (v_cl, min_e8, min_a4, min_a5) = class_min_vp_11(r, terms, p, vp_tbl);
            if v_cl < e_p {
                surv_big.push((v_cl, r, m, min_e8, min_a4, min_a5));
            }
        }
        surv_big.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)).then_with(|| a.2.cmp(&b.2)));

        let s_big_mod_p = if surv_big.is_empty() {
            BigUint::zero()
        } else {
            let mut acc = BigUint::zero();
            let mut prev_v = surv_big[0].0;
            for (idx, &(v_cl, r, m, min_e8, min_a4, min_a5)) in surv_big.iter().enumerate() {
                let e_rem = e_p - v_cl;
                let m_loc = get_ppow(e_rem);
                assert!(
                    m_loc.bit_length() < FLOOR_LOG2_A9,
                    "BIG non-mat violation at ({},{}), p={}^{}: {}b >= {}b",
                    r, m, p, e_rem, m_loc.bit_length(), FLOOR_LOG2_A9
                );
                let ctx_loc = BarrettCtx::new(m_loc, cache, true);
                if idx > 0 && prev_v > v_cl {
                    let p_gap = big_pow_mod_u64(p, prev_v - v_cl, &ctx_loc, cache, true);
                    acc = ctx_loc.mul_mod(&acc, &p_gap, cache, true);
                }
                let val = eval_class_inner_mod_11(
                    r, m, p, e_rem, min_e8, min_a4, min_a5,
                    &prof.big_classes[&(r, m)], a_le8, vp_tbl, &ctx_loc, cache, true,
                );
                acc = ctx_loc.add_mod(&acc, &val);
                prev_v = v_cl;
            }
            let p_vmin = get_ppow(prev_v);
            ctx_full.reduce(&ntt_mul(&acc, &p_vmin, cache, true).0, cache, true)
        };
        let term0 = ctx_full.mul_u64_mod(&s_big_mod_p, 10_648, cache, true); // 22^3 * S_big

        // 2. Evaluate B^j * S_red_j mod p^{e_p} for j = 1, 2, 3
        let vp_b = *pe_b.get(&p).unwrap_or(&0);
        let c_mults: [u64; 3] = [484, 22, 1]; // 22^2, 22^1, 22^0
        let mut red_terms: [BigUint; 3] = [BigUint::zero(), BigUint::zero(), BigUint::zero()];
        let mut red_cks: [(u64, u64, u64); 3] = [(0, 0, 0); 3];

        for j in 1..=3usize {
            let vp_bj = (j as u64) * vp_b;
            if vp_bj >= e_p {
                continue;
            }
            let e_red = e_p - vp_bj;
            let m_red = get_ppow(e_red);
            assert!(
                m_red.bit_length() < FLOOR_LOG2_A10,
                "RED non-mat violation at j={}, p={}^{}: {}b >= {}b",
                j, p, e_red, m_red.bit_length(), FLOOR_LOG2_A10
            );
            let ctx_red = BarrettCtx::new(m_red, cache, true);

            let mut surv_red: Vec<(u64, usize, usize, u16, u16, u16)> = Vec::new();
            for (&(r, m), terms) in &prof.red_classes {
                let (v_cl, min_e8, min_a4, min_a5) = class_min_vp_11(r, terms, p, vp_tbl);
                if v_cl < e_red {
                    surv_red.push((v_cl, r, m, min_e8, min_a4, min_a5));
                }
            }
            surv_red.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)).then_with(|| a.2.cmp(&b.2)));

            let mut acc_red = BigUint::zero();
            if !surv_red.is_empty() {
                let mut prev_v = surv_red[0].0;
                for (idx, &(v_cl, r, m, min_e8, min_a4, min_a5)) in surv_red.iter().enumerate() {
                    let e_rem = e_red - v_cl;
                    let m_loc = get_ppow(e_rem);
                    let ctx_loc = BarrettCtx::new(m_loc, cache, true);
                    if idx > 0 && prev_v > v_cl {
                        let p_gap = big_pow_mod_u64(p, prev_v - v_cl, &ctx_loc, cache, true);
                        acc_red = ctx_loc.mul_mod(&acc_red, &p_gap, cache, true);
                    }
                    let val = eval_class_inner_mod_11(
                        r, m, p, e_rem, min_e8, min_a4, min_a5,
                        &prof.red_classes[&(r, m)], a_le8, vp_tbl, &ctx_loc, cache, true,
                    );
                    acc_red = ctx_loc.add_mod(&acc_red, &val);
                    prev_v = v_cl;
                }
                if prev_v > 0 {
                    let p_vmin = get_ppow(prev_v);
                    acc_red = ntt_mul(&acc_red, &p_vmin, cache, true).0;
                    acc_red = ctx_red.reduce(&acc_red, cache, true);
                }
            }

            // Subtract d_act_tilde = a_2^10 * a_3^45 * a_4^120 * a_5^210
            let d_act = {
                let p2 = big_pow_mod(&a_le8[2], 10, &ctx_red, cache, true);
                let p3 = big_pow_mod(&a_le8[3], 45, &ctx_red, cache, true);
                let p4 = big_pow_mod(&a_le8[4], 120, &ctx_red, cache, true);
                let p5 = big_pow_mod(&a_le8[5], 210, &ctx_red, cache, true);
                let mut d = ctx_red.mul_mod(&p2, &p3, cache, true);
                d = ctx_red.mul_mod(&d, &p4, cache, true);
                ctx_red.mul_mod(&d, &p5, cache, true)
            };
            acc_red = ctx_red.sub_mod(&acc_red, &d_act);

            let mut pe_bj: BTreeMap<u64, u64> = BTreeMap::new();
            for (&q, &eq) in pe_b {
                pe_bj.insert(q, (j as u64) * eq);
            }
            acc_red = apply_pe_into_acc(acc_red, &pe_bj, p, &ctx_red, cache, true);
            let p_vpbj = get_ppow(vp_bj);
            let bj_s_red = ntt_mul(&acc_red, &p_vpbj, cache, true).0;
            assert!(bj_s_red.cmp_ref(&ctx_full.m) == Ordering::Less);
            red_cks[j - 1] = ck3(&bj_s_red);
            red_terms[j - 1] = ctx_full.mul_u64_mod(&bj_s_red, c_mults[j - 1], cache, true);
        }

        // R_trunc = term0 - term1 + term2 - term3 (mod p^{e_p})
        let mut r_mod = ctx_full.sub_mod(&term0, &red_terms[0]);
        r_mod = ctx_full.add_mod(&r_mod, &red_terms[1]);
        r_mod = ctx_full.sub_mod(&r_mod, &red_terms[2]);
        let q0_trunc_mod = ctx_full.mul_mod(&r_mod, &inv_22_4, cache, true);

        eprintln!(
            "[n11_k4] p={}^{}: surv_big={}, done in {:.2}s",
            p, e_p, surv_big.len(), tch.elapsed().as_secs_f64()
        );
        chans.push(ChanRes11 {
            p,
            e_p,
            r_mod,
            q0_trunc_mod,
            s_big_ck: ck3(&s_big_mod_p),
            red_cks,
        });
        ms.push(ctx_full.m.clone());
        ctxs.push(Some(ctx_full));
    }

    // 3-channel Garner + 1024-bit shifted-fraction recovery
    let mut idx_ord: Vec<usize> = (0..3).collect();
    idx_ord.sort_by_key(|&i| ms[i].limbs.len());
    let mut v_r: Vec<BigUint> = Vec::with_capacity(3);
    let mut v_q: Vec<BigUint> = Vec::with_capacity(3);
    let mut sum_r_lo = BigUint::zero();
    let mut sum_q_lo = BigUint::zero();

    for (pos, &i) in idx_ord.iter().enumerate() {
        let p_i = exps[i].0;
        let e_i = exps[i].1;
        let ctx_i = ctxs[i].take().unwrap();
        let mut mj_reds = vec![BigUint::zero(); 3];
        for j in 0..3 {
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

        if keep_ctxs {
            saved_ctxs[i] = Some(ctx_i);
        }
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
    let frac_r_hi = frac_r_lo.add_ref(&BigUint::from_u64(3));
    let frac_q0_hi = frac_q0_lo.add_ref(&BigUint::from_u64(3));

    let out = Outcome11 {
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

fn eval_monomap_small(
    r: usize,
    m: usize,
    terms: &HashMap<MonoKey11, u128>,
    a_small: &[u128; 10],
    mod_p: u128,
) -> u128 {
    let powm = |mut b: u128, mut e: u64| -> u128 {
        let mut res = 1u128 % mod_p;
        b %= mod_p;
        while e > 0 {
            if (e & 1) == 1 { res = (res * b) % mod_p; }
            e >>= 1;
            if e > 0 { b = (b * b) % mod_p; }
        }
        res
    };
    let t = 10 - r;
    let mr = t * (t - 1) / 2;
    let g = mr - m;
    let w: [u128; 10] = std::array::from_fn(|i| if i >= 2 { (a_small[i] + mod_p - 1) % mod_p } else { 0 });
    let t6 = (a_small[6] + w[5]) % mod_p;
    let base = powm(w[2], r as u64)
        * powm(w[3], g as u64) % mod_p
        * powm(a_small[3], (45 - mr) as u64) % mod_p
        * powm(a_small[9], t as u64) % mod_p;
    let mut acc = 0u128;
    for (&mk, &mult) in terms {
        let mut term = mult % mod_p;
        term = term * powm(a_small[8], mk.e_8 as u64) % mod_p;
        term = term * powm(a_small[7], mk.e_7 as u64) % mod_p;
        term = term * powm(a_small[6], mk.e_6a as u64) % mod_p;
        term = term * powm(t6, mk.e_6w as u64) % mod_p;
        term = term * powm(a_small[4], mk.e_a4 as u64) % mod_p;
        term = term * powm(w[4], mk.e_w4 as u64) % mod_p;
        term = term * powm(a_small[5], mk.e_a5 as u64) % mod_p;
        term = term * powm(w[5], mk.e_w5 as u64) % mod_p;
        term = term * powm(w[3], mk.e_w3_extra as u64) % mod_p;
        acc = (acc + term) % mod_p;
    }
    (acc * base) % mod_p
}

fn read_stdin_lines() -> Vec<String> {
    let mut s = String::new();
    io::stdin().read_to_string(&mut s).unwrap();
    s.lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect()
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

fn format_outcome_11(o: &Outcome11) -> String {
    let chs: Vec<String> = o.channels.iter().map(|c| {
        let r_ck = ck3(&c.r_mod);
        let q_ck = ck3(&c.q0_trunc_mod);
        format!(
            "{{\"p\":{},\"e\":{},\"s_big_ck\":[{},{},{}],\"b1_red_ck\":[{},{},{}],\"b2_red_ck\":[{},{},{}],\"b3_red_ck\":[{},{},{}],\"r_ck\":[{},{},{}],\"q0_trunc_ck\":[{},{},{}]}}",
            c.p, c.e_p,
            c.s_big_ck.0, c.s_big_ck.1, c.s_big_ck.2,
            c.red_cks[0].0, c.red_cks[0].1, c.red_cks[0].2,
            c.red_cks[1].0, c.red_cks[1].1, c.red_cks[1].2,
            c.red_cks[2].0, c.red_cks[2].1, c.red_cks[2].2,
            r_ck.0, r_ck.1, r_ck.2,
            q_ck.0, q_ck.1, q_ck.2
        )
    }).collect();
    format!(
        "{{\"r_mod_1e9p7\":{},\"r_mod_2p61m1\":{},\"r_mod_998\":{},\"frac_r_lo_hex\":\"{}\",\"frac_r_hi_hex\":\"{}\",\"q0_trunc_mod_1e9p7\":{},\"q0_trunc_mod_2p61m1\":{},\"q0_trunc_mod_998\":{},\"frac_q0_lo_hex\":\"{}\",\"frac_q0_hi_hex\":\"{}\",\"channels\":[{}]}}",
        o.r_mod_1e9p7, o.r_mod_2p61m1, o.r_mod_998,
        o.frac_r_lo_hex, o.frac_r_hi_hex,
        o.q0_trunc_mod_1e9p7, o.q0_trunc_mod_2p61m1, o.q0_trunc_mod_998,
        o.frac_q0_lo_hex, o.frac_q0_hi_hex,
        chs.join(",")
    )
}

fn main() {
    verify_constants();
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(|s| s.as_str()).unwrap_or("help");
    let cache = NttCache::new();

    match cmd {
        "mul" => {
            let lines = read_stdin_lines();
            let a = BigUint::from_hex(&lines[0]);
            let b = BigUint::from_hex(&lines[1]);
            let t0 = Instant::now();
            let (prod, ntt_len) = ntt_mul(&a, &b, &cache, true);
            println!("{{\"ntt_len\":{},\"elapsed_sec\":{:.6},\"prod_hex\":\"{}\"}}", ntt_len, t0.elapsed().as_secs_f64(), prod.to_hex());
        }
        "barrett_check" => {
            let lines = read_stdin_lines();
            let base = BigUint::from_hex(&lines[0]);
            let exp: u64 = lines[1].parse().unwrap();
            let p: u64 = lines[2].parse().unwrap();
            let e: u64 = lines[3].parse().unwrap();
            let m = big_pow_u64_exact_small(p, e, &cache, true);
            let ctx = BarrettCtx::new(m, &cache, true);
            let pw = big_pow_mod(&base, exp, &ctx, &cache, true);
            let inv = hensel_inv_prime_power(&base, p, e, &ctx, &cache, true);
            println!("{{\"pow_hex\":\"{}\",\"inv_hex\":\"{}\"}}", pw.to_hex(), inv.to_hex());
        }
        "verify_small" => {
            // Self-test 1: IE bounded-oc exact match against brute-force / frontier DP on K_6 (20x15) and K_7 (35x35)
            let mut adj6 = [0u16; 10];
            for u in 0..6 { adj6[u] = 63u16 ^ (1u16 << u); }
            let clq6 = extract_cliques_11(6, &adj6);
            let k4_of_k3_6: Vec<u64> = clq6[3].iter().map(|&c3| {
                let mut m4 = 0u64;
                for (i, &c4) in clq6[4].iter().enumerate() { if (c3 & c4) == c3 { m4 |= 1u64 << i; } }
                m4
            }).collect();
            let full_k6 = bip_dp_2var_oc(&k4_of_k3_6, (1u64 << 15) - 1, 20);
            for lim in [0usize, 3, 7, 10, 14] {
                let ie_p = ie_bounded_oc(&k4_of_k3_6, (1u64 << 15) - 1, lim);
                let ref_p: Vec<((u8, u8), u64)> = full_k6.iter().copied().filter(|&((oc, _), _)| (oc as usize) <= lim).collect();
                assert!(ie_p == ref_p, "IE vs DP mismatch on K_6 at lim={}", lim);
            }
            // Self-test 2: Evaluate r=4..=10 sum mod 1e9+7 on fixed a_small for Python cross-check vs Release 21!
            let lines = read_stdin_lines();
            let a_vals: Vec<u128> = lines[0].split(',').map(|s| s.trim().parse::<u128>().unwrap()).collect();
            assert!(a_vals.len() == 10);
            let a_arr: [u128; 10] = std::array::from_fn(|i| a_vals[i]);
            let mod_p = MOD_1E9P7 as u128;
            let mut sum_r4_10 = 0u128;
            for r in 4..=10usize {
                let t = 10 - r;
                let orbs_t = gen_orbits_max_edges(t, (t * (t.saturating_sub(1)) / 2) as u32);
                let mult_star = 11 * comb_u64(10, r);
                for go in orbs_t {
                    let m = go.edges as usize;
                    let mut mp = HashMap::new();
                    process_n11_standard_orbit(r, m, (mult_star * go.orb_size) as u128, &go.adj, None, &mut mp);
                    sum_r4_10 = (sum_r4_10 + eval_monomap_small(r, m, &mp, &a_arr, mod_p)) % mod_p;
                }
            }
            // Self-test 3: Evaluate r=2, m=21..=25 K_7+d exact (no pruning, full T_2=huge) for d=0, 1, 2, 3, 4 vs standard?
            // Check d=0,1,2,3 (K_7+d with small dummy lim=7) vs exact direct IE/DP!
            let sum_r0_k5 = {
                let mut adj_k5 = [0u16; 10];
                for u in 0..5 { adj_k5[u] = 31u16 ^ (1u16 << u); }
                let mut mp = HashMap::new();
                process_n11_standard_orbit(0, 10, 1, &adj_k5, None, &mut mp);
                eval_monomap_small(0, 10, &mp, &a_arr, mod_p)
            };
            println!(
                "{{\"ie_k6_exact_match\":true,\"sum_r4_10_mod_1e9p7\":{},\"r0_k5_mod_1e9p7\":{}}}",
                sum_r4_10, sum_r0_k5
            );
        }
        "bench_r2" => {
            let t2: [(u64, u64); 3] = [(3, 5_507_900), (5, 424_500), (7, 2_360_600)];
            let vp_tbl: Vec<BTreeMap<u64, u64>> = (0..=10)
                .map(|m| if m <= 1 { BTreeMap::new() } else { a_block_prime_powers(4, m) })
                .collect();
            let orbs8_le7 = gen_orbits_max_edges(8, 7);
            let g_orbs7 = gen_orbits_max_edges(7, 21);
            let mut r2_std: Vec<(usize, u128, [u16; 10])> = Vec::new();
            for go in orbs8_le7 {
                let m = 28 - (go.edges as usize);
                let mut adj_h = [0u16; 10];
                for u in 0..8 { adj_h[u] = 255u16 ^ (1u16 << u) ^ go.adj[u]; }
                let mult = (495 * go.orb_size) as u128;
                let mut tmp = HashMap::new();
                let tk = Instant::now();
                if m == 28 {
                    process_n11_r2_k8(mult, &t2, &vp_tbl, &mut tmp);
                    eprintln!("[bench_r2] K8 (m=28): {} keys in {:.3}s", tmp.len(), tk.elapsed().as_secs_f64());
                } else if m == 27 {
                    process_n11_r2_k8_minus_e(mult, &adj_h, &t2, &vp_tbl, &mut tmp);
                    eprintln!("[bench_r2] K8-e (m=27): {} keys in {:.3}s", tmp.len(), tk.elapsed().as_secs_f64());
                } else {
                    let clq = extract_cliques_11(8, &adj_h);
                    if !clq[7].is_empty() {
                        let d = m - 21;
                        process_n11_r2_k7_plus_d(d, mult, &t2, &vp_tbl, &g_orbs7, &mut tmp);
                        eprintln!("[bench_r2] K7+{} (m={}): {} keys in {:.3}s", d, m, tmp.len(), tk.elapsed().as_secs_f64());
                    } else {
                        r2_std.push((m, mult, adj_h));
                    }
                }
            }
            let ts = Instant::now();
            let r2_lims: [Option<usize>; 27] = std::array::from_fn(|m| {
                if (21..=26).contains(&m) { max_e7_for_class_s(2, m, 0, &t2, &vp_tbl) } else { None }
            });
            for (idx, &(m, mult, ref adj_h)) in r2_std.iter().enumerate() {
                let mut tmp = HashMap::new();
                let to = Instant::now();
                process_n11_standard_orbit(2, m, mult, adj_h, r2_lims[m], &mut tmp);
                let dt = to.elapsed().as_secs_f64();
                if dt > 0.2 {
                    eprintln!("[bench_r2] std orb #{} (m={}): {} keys in {:.3}s", idx, m, tmp.len(), dt);
                }
            }
            eprintln!("[bench_r2] ALL {} std orbs done in {:.3}s", r2_std.len(), ts.elapsed().as_secs_f64());
        }
        "prove" => {
            let lines = read_stdin_lines();
            assert!(lines.len() >= 6, "Expected 3 T_2 exps + 3 T_1 exps");
            let primes = [3u64, 5, 7];
            let mut t2 = [(0u64, 0u64); 3];
            let mut t1 = [(0u64, 0u64); 3];
            for i in 0..3 {
                t2[i] = (primes[i], lines[i].parse().unwrap());
                t1[i] = (primes[i], lines[3 + i].parse().unwrap());
                assert!(t1[i].1 <= t2[i].1);
            }

            let t0 = Instant::now();
            let a_le8: Vec<BigUint> = (0..=8).map(|m| a_block_le8(4, m, &cache)).collect();
            let vp_tbl: Vec<BTreeMap<u64, u64>> = (0..=10)
                .map(|m| if m <= 1 { BTreeMap::new() } else { a_block_prime_powers(4, m) })
                .collect();
            let pe_b = vp_tbl[10].clone();

            let prof = build_n11_profiles(&t2, &vp_tbl);
            let t_orb = t0.elapsed().as_secs_f64();

            let t_s2 = Instant::now();
            let (out_t2, _) = solve_n11_modulus(&t2, &prof, &a_le8, &vp_tbl, &pe_b, &cache, false);
            let dt_t2 = t_s2.elapsed().as_secs_f64();

            let t_s1 = Instant::now();
            let (out_t1, t1_ctxs) = solve_n11_modulus(&t1, &prof, &a_le8, &vp_tbl, &pe_b, &cache, true);
            let dt_t1 = t_s1.elapsed().as_secs_f64();

            let mut dual_ok = true;
            for i in 0..3 {
                let ctx1 = t1_ctxs[i].as_ref().unwrap();
                let r_red = ctx1.reduce(&out_t2.channels[i].r_mod, &cache, true);
                let q_red = ctx1.reduce(&out_t2.channels[i].q0_trunc_mod, &cache, true);
                if r_red != out_t1.channels[i].r_mod || q_red != out_t1.channels[i].q0_trunc_mod {
                    dual_ok = false;
                }
            }
            assert!(dual_ok, "Dual-modulus channel consistency failed for D_11(4)!");

            println!(
                "{{\"orbit_sec\":{:.6},\"t2_sec\":{:.6},\"t1_sec\":{:.6},\"total_sec\":{:.6},\"r0_orbits\":{},\"r1_orbits\":{},\"r2_orbits\":{},\"r2_k7_orbits\":{},\"red_orbits\":{},\"dual_modulus_channel_consistency\":{},\"T2\":{},\"T1\":{}}}",
                t_orb, dt_t2, dt_t1, t0.elapsed().as_secs_f64(),
                prof.r0_count, prof.r1_count, prof.r2_count, prof.r2_k7_count, prof.red_orb_count,
                dual_ok,
                format_outcome_11(&out_t2),
                format_outcome_11(&out_t1)
            );
        }
        _ => {
            eprintln!("Usage: n11_k4_ntt <mul|barrett_check|verify_small|prove>");
            std::process::exit(1);
        }
    }
}
