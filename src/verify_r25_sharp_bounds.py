#!/usr/bin/env python3
"""Independent verification of Companion Release 25 sharp bounds and regressions.

Pure Python stdlib only. Rejects optimized execution (python -O).
Strict isolated-block non-materialization: exact integers A(k, m) (or A(k, m)/p)
with m >= 9 are NEVER formed. Blocks with m >= 9 enter only through exponent
vectors, modular exponentiation pow(b, e, mod), algebraic cancellation, or
pure-integer D_LOG logarithm brackets.

Verifies:
  1. Degree-independent shifted-fraction criterion:
       R = S_big - B (M')^{-1} Z (mod T),  L = T / gcd(B, T),
       R == c q - S_small (mod T),  R_trunc == c^{d-1} R (mod T),
     across 3,600 randomized admissible cases (d = 2..7 plus general T not
     dividing B^d) and the strict interval-improvement example
     c = 8, B = 9, T = 81, S = 35, q in [1, 3].
  2. Sharp (10, 1) obstruction: exact Q = floor(2 W_0 / (3^256 + 20)) bracketed
     without forming 3^256 (12,655 bits), J(8, 26) < Q < J(7, 42) (12,628 bits),
     Q // F(10, 33) == 399, F(9, 54) // Q == 336, gcd(F(i, h), M'(10, 1)) = 1,
     and Kruskal-Katona kappa_6(8) = 26, kappa_6(10) = 33.
  3. Stronger (10, 2) direct modulus T_direct = 3^6000 * 5^171228: exact
     integer-power proof T_direct > q_{max,tight}(10, 2) > 3^6000 * 5^171227,
     high-precision (80-digit) Decimal log2, cutoff 16,164, grouped identity
     L_5 - (15/2) V = 1536 r + 256 u + 32 f, Kruskal-Katona maximum 120 < 152
     over u + 6r <= 57, u >= kappa_7(r), edge-sector lower bound, and explicit
     63-member 4-set witness (i = 63, h = 126, v_3 = 6144, L_5 = 16128).
  4. Independent p = 5 nested red-sum regression check: directly reconstructs
     all surviving labeled residual graphs for (11, 4) j = 2, 3 (T_2 and T_1)
     and (12, 6) j = 1 (T_* and T_*') modulo folded prime powers via a
     self-tested Montgomery multi-exponentiation context, confirming all 18
     three-modulus checksums against the frozen Rust JSON certificates.
  5. Vandermonde shift order check: ord(I + delta) on (Z / 2^a Z)^h equals
     2^{a + floor(log_2(h - 1))} for a = 1..5, h = 2..6 (including 64 at
     a = 4, h = 5 and 16 | binom(64, j) for j = 1..4).
  6. Exact M'(10, 2) logarithm and 10^6-scale bracket check confirming outward
     rounding 76,191.191159 -> 76,191.192.

Default --out writes to the system temporary directory; deterministic JSON
(no timestamps or host paths).
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import os
import random
import sys
import tempfile
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

BASE_DIR = Path(__file__).resolve().parents[1]
DATA_DIR = BASE_DIR / "data"
FROZEN_OUT = DATA_DIR / "results_r25_sharp_bounds.json"
CK_MODS = (1_000_000_007, (1 << 61) - 1, 998_244_353)
D_LOG = 100_000


def _require(cond: object, msg: str = "Verification check failed") -> None:
    """Enforce an invariant unconditionally."""
    if not cond:
        raise RuntimeError(msg)


def _reject_locked_out(out_path: Path, *, allow_target: Path | None = None) -> None:
    """Refuse to overwrite locked data/results_*.json or data_manifest_sha256.json."""
    if not DATA_DIR.is_dir():
        return
    locked = list(DATA_DIR.glob("results_*.json")) + [DATA_DIR / "data_manifest_sha256.json"]
    if out_path.exists():
        for lp in locked:
            if lp.exists() and os.path.samefile(out_path, lp):
                if allow_target is not None and allow_target.exists() and os.path.samefile(out_path, allow_target):
                    continue
                raise RuntimeError(f"Refusing to overwrite locked release artifact: {lp}")
    resolved = out_path.resolve(strict=False)
    for lp in locked:
        if resolved == lp.resolve(strict=False):
            if allow_target is not None and resolved == allow_target.resolve(strict=False):
                continue
            raise RuntimeError(f"Refusing to write to locked release artifact path: {lp}")


@lru_cache(maxsize=None)
def stirling2(m: int, b: int) -> int:
    if m == 0 and b == 0:
        return 1
    if m <= 0 or b <= 0 or b > m:
        return 0
    dp = [0] * (b + 1)
    dp[0] = 1
    for i in range(1, m + 1):
        for j in range(min(i, b), 0, -1):
            dp[j] = j * dp[j] + dp[j - 1]
        dp[0] = 0
    return dp[b]


def factor_odd(val: int) -> dict[int, int]:
    out: dict[int, int] = {}
    d = 3
    while d * d <= val:
        while val % d == 0:
            out[d] = out.get(d, 0) + 1
            val //= d
        d += 2
    if val > 1:
        out[val] = out.get(val, 0) + 1
    return out


@lru_cache(maxsize=None)
def _block_pe_cached(k: int, m: int) -> tuple[tuple[int, int], ...]:
    if m <= 1:
        return ((3, 1),) if (m == 1 and k >= 1) else ()
    pe: dict[int, int] = {}
    for b in range(1, min(k, m) + 1):
        exp = stirling2(m, b) << (m - b)
        for p, cnt in factor_odd(2 * b + 1).items():
            pe[p] = pe.get(p, 0) + cnt * exp
    return tuple(sorted(pe.items()))


def a_block_pe(k: int, m: int) -> dict[int, int]:
    return dict(_block_pe_cached(k, m))


def vp(k: int, m: int, p: int) -> int:
    return a_block_pe(k, m).get(p, 0)


def pe_add(dst: dict[int, int], src: dict[int, int], mult: int = 1) -> None:
    if mult <= 0:
        return
    for p, e in src.items():
        if e:
            dst[p] = dst.get(p, 0) + mult * e


def a_block_small(k: int, m: int) -> int:
    if not (0 <= m <= 8):
        raise ValueError(f"Non-materialization guard: m={m} must satisfy 0 <= m <= 8")
    res = 1
    for p, e in a_block_pe(k, m).items():
        res *= pow(p, e)
    return res


FORBIDDEN_BLOCK_VECTORS: frozenset[tuple[tuple[int, int], ...]] = frozenset(
    vec
    for _k in range(1, 14)
    for _m in range(9, 15)
    for vec in (
        [_block_pe_cached(_k, _m)]
        + [
            tuple(sorted((p, e - (1 if p == q else 0)) for p, e in _block_pe_cached(_k, _m) if e - (1 if p == q else 0)))
            for q, _ in _block_pe_cached(_k, _m)
        ]
    )
)


def form_pe(pe: dict[int, int]) -> int:
    """Materialize a prime-power product after rejecting any A(k, m) or A(k, m)/p with m >= 9."""
    key = tuple(sorted((p, e) for p, e in pe.items() if e > 0))
    _require(key not in FORBIDDEN_BLOCK_VECTORS, f"Refusing to materialize forbidden block vector {key}")
    res = 1
    for p, e in key:
        res *= pow(p, e)
    return res


@lru_cache(maxsize=None)
def int_log2_bounds(base: int, d_log: int) -> tuple[int, int]:
    bl = pow(base, d_log).bit_length()
    return bl - 1, bl


def kk_shadow(m: int, r: int) -> int:
    """Exact Kruskal-Katona lower shadow of m r-subsets (cascade representation)."""
    if m <= 0:
        return 0
    rem = m
    total = 0
    cur_r = r
    while rem > 0 and cur_r > 0:
        a = cur_r
        while math.comb(a + 1, cur_r) <= rem:
            a += 1
        rem -= math.comb(a, cur_r)
        total += math.comb(a, cur_r - 1)
        cur_r -= 1
    return total


def k_j_bound(m: int, j: int) -> int:
    rem = m
    a2 = 0
    while math.comb(a2 + 1, 2) <= rem:
        a2 += 1
    rem -= math.comb(a2, 2)
    return math.comb(a2, j) + (math.comb(rem, j - 1) if rem >= j - 1 else 0)


def dec_log2_pe(pe: dict[int, int], *, extra_int: int = 1, extra_pow: int = 0, digits: int = 50) -> str:
    """Compute log2(extra_int^extra_pow * prod p^e) using 90-digit working precision."""
    with localcontext() as ctx:
        ctx.prec = 90
        ln2 = Decimal(2).ln()
        val = sum((Decimal(e) * Decimal(p).ln() for p, e in pe.items() if e), Decimal(0))
        if extra_pow:
            val += Decimal(extra_pow) * Decimal(extra_int).ln()
        res = val / ln2
        return f"{res:.{digits}f}"


# ---------------------------------------------------------------------------
# 1. Degree-independent shifted-fraction criterion
# ---------------------------------------------------------------------------


def verify_degree_independent_criterion() -> dict[str, Any]:
    """Verify R = S_big - B (M')^{-1} Z mod T and R_trunc = c^{d-1} R mod T."""
    rng = random.Random(20261216)
    trunc_cases = 0
    general_cases = 0

    for d in range(2, 8):
        for _ in range(500):
            # Pick coprime c, B with B having 1..3 small prime factors so T | B^d is nontrivial
            b_primes = rng.sample([3, 5, 7, 11, 13], k=rng.randint(1, 3))
            b_exps = {p: rng.randint(1, 3) for p in b_primes}
            b_val = 1
            for p, e in b_exps.items():
                b_val *= p**e
            while True:
                c_val = rng.randint(1, 40)
                if math.gcd(c_val, b_val) == 1:
                    break
            t_val = 1
            for p, e in b_exps.items():
                t_val *= p ** rng.randint(1, d * e)
            m_prime = c_val + b_val
            _require(math.gcd(m_prime, t_val) == 1, "gcd(M', T) != 1")

            q_val = rng.randint(1, 200)
            s_val = m_prime * q_val
            s_small = rng.randint(-500, 500)
            s_omit = rng.randint(-20, 20) * t_val
            s_big = s_val - s_small - s_omit

            l_mod = t_val // math.gcd(b_val, t_val)
            z_val = s_val + rng.randint(-50, 50) * l_mod
            inv_mp_l = pow(m_prime, -1, l_mod)
            r_new = (s_big - b_val * ((inv_mp_l * z_val) % l_mod)) % t_val
            _require(r_new == (c_val * q_val - s_small) % t_val, "Degree-independent congruence failed")

            # Compare against Theorem 1 degree-d R_trunc using independent Z_j mod L_j
            r_trunc = (pow(c_val, d - 1, t_val) * s_big) % t_val
            for j in range(1, d):
                bj = b_val**j
                lj = t_val // math.gcd(bj, t_val)
                zj = s_val + rng.randint(-50, 50) * lj
                sign = -1 if (j % 2 == 1) else 1
                r_trunc = (r_trunc + sign * pow(c_val, d - 1 - j, t_val) * bj * zj) % t_val
            _require(r_trunc == (pow(c_val, d - 1, t_val) * r_new) % t_val, "R_trunc != c^{d-1} R mod T")
            trunc_cases += 1

    # General T NOT required to divide any power of B (only gcd(M', T) = 1)
    while general_cases < 600:
        c_val = rng.randint(1, 60)
        b_val = rng.randint(2, 120)
        t_val = rng.randint(3, 5000)
        m_prime = c_val + b_val
        if math.gcd(m_prime, t_val) != 1:
            continue
        q_val = rng.randint(1, 500)
        s_val = m_prime * q_val
        s_small = rng.randint(-1000, 1000)
        s_omit = rng.randint(-10, 10) * t_val
        s_big = s_val - s_small - s_omit
        l_mod = t_val // math.gcd(b_val, t_val)
        z_val = s_val + rng.randint(-50, 50) * l_mod
        inv_mp_l = pow(m_prime, -1, l_mod)
        r_new = (s_big - b_val * ((inv_mp_l * z_val) % l_mod)) % t_val
        _require(r_new == (c_val * q_val - s_small) % t_val, "General-T degree-independent congruence failed")
        general_cases += 1

    # Strict interval-improvement example: c=8, B=9, T=81, S=35, q in [1, 3]
    c_ex, b_ex, t_ex, s_ex, q_lo, q_hi = 8, 9, 81, 35, 1, 3
    mp_ex = c_ex + b_ex
    l_ex = t_ex // math.gcd(b_ex, t_ex)
    _require(mp_ex == 17 and l_ex == 9 and math.gcd(mp_ex, t_ex) == 1, "Example parameters mismatch")
    inv_ex = pow(mp_ex, -1, l_ex)
    r_ex = (s_ex - b_ex * ((inv_ex * s_ex) % l_ex)) % t_ex
    r_trunc_ex = (c_ex * s_ex - b_ex * s_ex) % t_ex
    _require(r_ex == 26 and r_trunc_ex == 46 and (c_ex * r_ex) % t_ex == r_trunc_ex, "Example residues mismatch")
    new_iv_lo, new_iv_hi = c_ex * q_lo, c_ex * q_hi
    trunc_iv_lo, trunc_iv_hi = c_ex * c_ex * q_lo, c_ex * c_ex * q_hi
    new_contains_r = any(x % t_ex == r_ex for x in range(new_iv_lo, new_iv_hi + 1))
    trunc_hits = [x for x in range(trunc_iv_lo, trunc_iv_hi + 1) if x % t_ex == r_trunc_ex]
    _require(not new_contains_r and trunc_hits == [127], "Strict improvement example failed")
    _require(s_ex % mp_ex != 0, "S must not be divisible by M'")

    return {
        "degrees_tested": [2, 3, 4, 5, 6, 7],
        "t_divides_bd_cases": trunc_cases,
        "general_coprime_t_cases": general_cases,
        "total_randomized_cases": trunc_cases + general_cases,
        "all_passed": True,
        "strict_improvement_example": {
            "c": c_ex,
            "B": b_ex,
            "T": t_ex,
            "L": l_ex,
            "M_prime": mp_ex,
            "S": s_ex,
            "q_interval": [q_lo, q_hi],
            "R": r_ex,
            "new_interval": [new_iv_lo, new_iv_hi],
            "R_in_new_interval_mod_T": new_contains_r,
            "R_trunc_deg2": r_trunc_ex,
            "trunc_interval": [trunc_iv_lo, trunc_iv_hi],
            "trunc_interval_witnesses_mod_T": trunc_hits,
        },
    }


# ---------------------------------------------------------------------------
# 2. Sharp (10, 1) obstruction (i >= 8 two-channel, i >= 10 arbitrary modulus)
# ---------------------------------------------------------------------------


def verify_sharp_n10_k1() -> dict[str, Any]:
    """Verify sharp (10, 1) thresholds without materializing A(1, 9) = 3^256."""
    a5 = a_block_small(1, 5)
    w4 = a_block_small(1, 4) - 1
    t5 = 2 * a5 - 1
    _require(a5 == 3**16 and t5 == 86_093_441 and w4 == 6_560, "Unexpected (10, 1) weights")
    _require(a_block_pe(1, 9) == {3: 256}, "Unexpected A(1, 9) exponent vector")

    # Verify M'(10, 1) = 3^256 + 20 (since gcd(3^256, 20) = 1) and 3^256 > 2^405 > 20 * 2^400
    lo3, _ = int_log2_bounds(3, D_LOG)
    _require(256 * lo3 > 405 * D_LOG, "3^256 > 2^405 bracket failed")
    _require(math.gcd(pow(3, 256, 20), 20) == 1, "gcd(3^256, 20) != 1")

    # X = 2 * 3^5888 * t5^126; Q = floor(2 * 3^6144 * t5^126 / (3^256 + 20))
    # Since 1 < (3^256 + 20) / 3^256 < 1 + 2^-400, we have X - (X >> 400) - 2 <= Q <= X - 1
    x_val = 2 * form_pe({3: 5888}) * pow(t5, 126)
    q_hi = x_val - 1
    q_lo = x_val - (x_val >> 400) - 2
    _require(q_lo.bit_length() == q_hi.bit_length() == 12_655, "Q bit length mismatch")

    k6_8 = kk_shadow(8, 6)
    k6_10 = kk_shadow(10, 6)
    _require(k6_8 == 26 and k6_10 == 33, f"KK mismatch: {(k6_8, k6_10)}")

    def j_val(i: int, h: int) -> int:
        return form_pe({3: 6144 - 32 * i + 16 * h}) * pow(t5, 126 - h)

    def f_val(i: int, h: int) -> int:
        return j_val(i, h) * pow(w4, i)

    j_8_26 = j_val(8, 26)
    j_7_42 = j_val(7, 42)
    _require(j_8_26.bit_length() == 12_628, f"J(8, 26) bit length {j_8_26.bit_length()}")
    _require(j_8_26 < q_lo and q_hi < j_7_42, "Two-channel sharp threshold J(8, 26) < Q < J(7, 42) failed")

    f_10_33 = f_val(10, 33)
    f_9_54 = f_val(9, 54)
    _require(q_lo // f_10_33 == q_hi // f_10_33 == 399, "Q // F(10, 33) != 399")
    _require(f_9_54 // q_hi == f_9_54 // q_lo == 336, "F(9, 54) // Q != 336")

    # Monotonicity in i and h (so i >= 8 and i >= 10 hold for all admissible h)
    _require(3**16 < t5, "Need 3^16 < t5 for monotonicity in h")
    _require(w4 < 3**32, "Need 6560 < 3^32 for monotonicity in i")
    for i in range(1, 85):
        _require(kk_shadow(i, 6) <= kk_shadow(i + 1, 6), "kappa_6 not nondecreasing")

    # Coprimality checks via modular exponentiation only (never form 3^256)
    gcd_w4_3t5 = math.gcd(w4, 3 * t5)
    gcd_3_mp = math.gcd(3, (pow(3, 256, 3) + 20) % 3)
    gcd_t5_mp = math.gcd(t5, (pow(3, 256, t5) + 20) % t5)
    gcd_w4_mp = math.gcd(w4, (pow(3, 256, w4) + 20) % w4)
    _require(gcd_w4_3t5 == gcd_3_mp == gcd_t5_mp == gcd_w4_mp == 1, "Coprimality check failed")

    # Also verify Seat 1 Prop 1 quick inequality 3^32 > 2^43 and t5 < 2 * 3^16
    _require(3**32 > 2**43 and t5 < 2 * (3**16), "Prop 1 inequality check failed")

    return {
        "t5": t5,
        "w4": w4,
        "Q_bit_length": 12_655,
        "Q_bracket_gap_bits": (q_hi - q_lo).bit_length(),
        "kappa_6_8": k6_8,
        "kappa_6_10": k6_10,
        "J_8_26_bit_length": j_8_26.bit_length(),
        "J_8_26_lt_Q": True,
        "Q_lt_J_7_42": True,
        "sharp_two_channel_threshold": 8,
        "Q_floordiv_F_10_33": 399,
        "F_9_54_floordiv_Q": 336,
        "sharp_arbitrary_modulus_threshold": 10,
        "gcd_F_M_prime_eq_1": True,
        "gcd_w4_3t5_eq_1": True,
    }


# ---------------------------------------------------------------------------
# 3. Stronger (10, 2) direct modulus T_direct = 3^6000 * 5^171228 + F10 log2
# ---------------------------------------------------------------------------


def verify_n10_k2_t_direct_and_f10() -> dict[str, Any]:
    """Verify T_direct = 3^6000 * 5^171228 dominance, witness, and F10 M'(10, 2) log2."""
    k = 2
    pe_a9 = a_block_pe(k, 9)
    _require(pe_a9 == {3: 256, 5: 32_640}, f"Unexpected A(2, 9) exponents: {pe_a9}")
    gcd_a9_20 = math.gcd(pow(3, 256, 20) * pow(5, 32_640, 20), 20)
    _require(gcd_a9_20 == 5, f"Unexpected gcd(A(2, 9), 20)={gcd_a9_20}")
    pe_n0 = {3: 256, 5: 32_639}  # M'(10, 2) = N_0 + 4

    # Base valuations of W_0 = a_8^9 a_7^36 a_6^84 t_5^126
    base3 = 9 * vp(k, 8, 3) + 36 * vp(k, 7, 3) + 84 * vp(k, 6, 3)
    base5 = 9 * vp(k, 8, 5) + 36 * vp(k, 7, 5) + 84 * vp(k, 6, 5)
    _require(base3 == 6144 and base5 == 187_392, f"Unexpected base valuations: {(base3, base5)}")
    t5 = 2 * a_block_small(k, 5) - 1
    _require(math.gcd(t5, 15) == 1, "gcd(t5, 15) != 1")

    # Verify M'(10, 2) = N_0 + 4 > 2^76191 and exact D_LOG = 10^6 bracket (F10)
    d_1e6 = 1_000_000
    lo3, hi3 = int_log2_bounds(3, d_1e6)
    lo5, hi5 = int_log2_bounds(5, d_1e6)
    n0_lo = 256 * lo3 + 32_639 * lo5
    n0_hi = 256 * hi3 + 32_639 * hi5  # exact D_LOG = 10^6 upper bracket for N_0 = 3^256 * 5^32639
    mp_hi = n0_hi + 1  # +1e-6 safely absorbs log2(1 + 4/N_0) << 10^-22000 for M'(10, 2) = N_0 + 4
    _require(n0_lo // d_1e6 == 76_191 and (mp_hi + d_1e6 - 1) // d_1e6 == 76_192, "M'(10,2) bit length")
    mp_dlog_lo_str = f"{n0_lo // d_1e6}.{n0_lo % d_1e6:06d}"
    n0_dlog_hi_str = f"{n0_hi // d_1e6}.{n0_hi % d_1e6:06d}"
    mp_dlog_hi_str = f"{mp_hi // d_1e6}.{mp_hi % d_1e6:06d}"
    _require(mp_dlog_lo_str == "76191.158264" and n0_dlog_hi_str == "76191.191159", (mp_dlog_lo_str, n0_dlog_hi_str))
    _require(mp_dlog_hi_str == "76191.191160", mp_dlog_hi_str)
    # Outward 3-decimal ceiling of both 76191.191159 and 76191.191160 is 76191.192
    _require(math.ceil(n0_hi / 1000) == math.ceil(mp_hi / 1000) == 76_191_192, "Outward 3-dec upper bound")
    mp_log2_50 = dec_log2_pe(pe_n0, digits=50)
    _require(mp_log2_50.startswith("76191.161489"), f"Unexpected log2(M'(10,2)): {mp_log2_50[:20]}")

    # Exact integer-power comparison for T_direct = 3^6000 * 5^171228 vs q_{max,tight}(10, 2) = floor(2 W_0 / M')
    # X = 2 W_0 / N_0 = 2 * 3^5888 * 5^154753 * t5^126. Cancel 3^5888 * 5^154753:
    rhs = 2 * pow(t5, 126)
    lhs_hi = form_pe({3: 6000 - 5888, 5: 171_228 - 154_753})
    lhs_lo = form_pe({3: 6000 - 5888, 5: 171_227 - 154_753})
    _require(lhs_hi == 5 * lhs_lo, "Exponent step mismatch")
    _require(lhs_hi > rhs, "T_direct <= X!")
    # Since M' = N_0 + 4 < N_0 (1 + 2^-400) and 3^5888 * 5^154753 > 2^400:
    # lhs_lo * (2^400 + 2) < rhs * 2^400 strictly implies (T_minus + 1) * M' < 2 W_0, so T_minus < floor(2 W_0 / M').
    _require(lhs_lo * ((1 << 400) + 2) < rhs * (1 << 400), "T_minus >= q_{max,tight}!")

    log2_t_direct_50 = dec_log2_pe({3: 6000, 5: 171_228}, digits=50)
    log2_q_tight_50 = dec_log2_pe({2: 1, 3: 5888, 5: 154_753}, extra_int=t5, extra_pow=126, digits=50)
    _require(log2_t_direct_50.startswith("407088.8788357"), f"Unexpected log2(T_direct): {log2_t_direct_50[:20]}")
    _require(log2_q_tight_50.startswith("407087.4348685"), f"Unexpected log2(q_tight): {log2_q_tight_50[:20]}")
    cutoff = base5 - 171_228
    _require(cutoff == 16_164, f"Unexpected cutoff {cutoff}")

    # Verify grouped valuation coefficients & exact identity L_5 - (15/2) V = 1536 r + 256 u + 32 f
    # Using u = c4 + f4, r = c3, f = f4, h = one_5:
    v3_c3, v3_c4, v3_f4, v3_h = vp(k, 7, 3), vp(k, 6, 3), vp(k, 6, 3) - vp(k, 4, 3), -vp(k, 5, 3)
    v5_c3, v5_c4, v5_f4, v5_h = vp(k, 7, 5), vp(k, 6, 5), vp(k, 6, 5) - vp(k, 4, 5), -vp(k, 5, 5)
    # Substitute c4 = u - f:
    v3_u, v3_f = v3_c4, v3_f4 - v3_c4
    v5_u, v5_f = v5_c4, v5_f4 - v5_c4
    _require((v3_c3, v3_u, v3_f, v3_h) == (64, 32, -8, -16), (v3_c3, v3_u, v3_f, v3_h))
    _require((v5_c3, v5_u, v5_f, v5_h) == (2016, 496, -28, -120), (v5_c3, v5_u, v5_f, v5_h))
    _require(Fraction(v5_h) - Fraction(15, 2) * v3_h == 0, "h coefficient failed to cancel")
    id_r = Fraction(v5_c3) - Fraction(15, 2) * v3_c3
    id_u = Fraction(v5_u) - Fraction(15, 2) * v3_u
    id_f = Fraction(v5_f) - Fraction(15, 2) * v3_f
    _require((id_r, id_u, id_f) == (1536, 256, 32), (id_r, id_u, id_f))
    _require(all(x % 8 == 0 for x in (v3_c3, v3_u, v3_f, v3_h)), "V must be a multiple of 8")

    # Dominance over T_new = 3^5712 * 5^171426 (cutoff 15,966):
    # A new-only survivor has L_5 <= 15966 and V > 6144 - 6000 = 144, so V >= 152 (multiple of 8).
    # Then 1536 r + 256 u <= 15966 - (15/2) * 152 = 14826 => 6 r + u <= 57.
    _require((15_966 - 15 * 76) // 256 == 57, "Bound 6r + u <= 57 mismatch")
    best_v = -1
    best_pair = (-1, -1)
    pairs_checked = 0
    for r in range(0, 57 // 6 + 1):
        k7_r = kk_shadow(r, 7)
        for u in range(k7_r, 57 - 6 * r + 1):
            v_ub = 32 * u + 64 * r - 8 * k7_r - 16 * kk_shadow(u, 6)
            pairs_checked += 1
            if v_ub > best_v:
                best_v = v_ub
                best_pair = (r, u)
    _require(best_v == 120 and best_v < 152, f"KK max mismatch: {best_v} at {best_pair}")

    # Edge-containing sectors (c_2 >= 1): f_3 >= kappa_8(1) = 8, f_4 >= kappa_7(8) = 28, one_5 <= 126
    v5_c2 = vp(k, 8, 5)
    v5_f3 = vp(k, 7, 5) - vp(k, 3, 5)
    edge_min_l5 = v5_c2 + 8 * v5_f3 + 28 * v5_f4 - 120 * 126
    _require(kk_shadow(1, 8) == 8 and kk_shadow(8, 7) == 28, "Edge shadow KK mismatch")
    _require(edge_min_l5 == 22_192 and edge_min_l5 > 15_966, f"Edge sector min L_5 mismatch: {edge_min_l5}")

    # Explicit strictness witness: full 4-set star centered at 0 (84 sets) minus 21 sets containing vertex 1
    star0 = [(0,) + rest for rest in itertools.combinations(range(1, 10), 3)]
    _require(len(star0) == 84, "Full star size mismatch")
    with_01 = [s for s in star0 if 1 in s]
    without_1 = [s for s in star0 if 1 not in s]
    _require(len(with_01) == 28 and len(without_1) == 56, "Star split mismatch")
    witness = without_1 + with_01[:7]
    _require(len(witness) == 63 and len(set(witness)) == 63, "Witness size mismatch")
    w_masks = [sum(1 << x for x in s) for s in witness]
    for a_i in range(len(w_masks)):
        for b_i in range(a_i + 1, len(w_masks)):
            _require((w_masks[a_i] & w_masks[b_i]) != 0, "Witness is not intersecting")
    shadow5 = {mk | (1 << v) for mk in w_masks for v in range(10) if not ((mk >> v) & 1)}
    h_wit = len(shadow5)
    v3_wit = base3 - 32 * len(witness) + 16 * h_wit
    l5_wit = 496 * len(witness) - 120 * h_wit
    _require((len(witness), h_wit, v3_wit, l5_wit) == (63, 126, 6144, 16_128), (len(witness), h_wit, v3_wit, l5_wit))
    _require(v3_wit >= 6000 and l5_wit <= 16_164 and l5_wit > 15_966, "Witness fails to separate T_direct vs T_new")

    return {
        "T_direct_exponents": {"3": 6000, "5": 171_228},
        "reduced_integer_power_check": {
            "e3_diff": 112,
            "e5_diff": 16_475,
            "T_direct_gt_q_max_tight": True,
            "T_direct_minus_one_5_lt_q_max_tight": True,
        },
        "log2_T_direct_50dec": log2_t_direct_50,
        "log2_q_max_tight_50dec": log2_q_tight_50,
        "five_adic_cutoff": cutoff,
        "grouped_identity_coeffs_r_u_f": [int(id_r), int(id_u), int(id_f)],
        "dominance_u_plus_6r_bound": 57,
        "kk_pairs_checked": pairs_checked,
        "kk_max_V": best_v,
        "kk_max_pair_r_u": list(best_pair),
        "required_V_min_for_new_only_survivor": 152,
        "edge_sector_min_L5": edge_min_l5,
        "strictness_witness": {
            "construction": "full 4-set star on [10] at vertex 0 (84 sets) minus 21 of the 28 sets containing vertex 1",
            "i": 63,
            "h": h_wit,
            "v3": v3_wit,
            "L5": l5_wit,
            "members": [list(s) for s in witness],
        },
        "M_prime_10_2_F10": {
            "log2_50dec": mp_log2_50,
            "log2_N0_DLOG_1e6_bracket": [mp_dlog_lo_str, n0_dlog_hi_str],
            "log2_M_prime_DLOG_1e6_bracket": [mp_dlog_lo_str, mp_dlog_hi_str],
            "outward_3dec_upper_bound": "76191.192",
            "bit_length": 76_192,
        },
    }


# ---------------------------------------------------------------------------
# 4. Independent p = 5 nested red-sum regression check (18 checksums)
# ---------------------------------------------------------------------------


class MontCtx:
    """Minimal pure-stdlib Montgomery context for odd moduli (Hensel inverse, zero division)."""

    def __init__(self, mod: int) -> None:
        _require(mod > 1 and (mod & 1) == 1, "Montgomery modulus must be odd > 1")
        self.m = mod
        self.k = mod.bit_length()
        self.mask = (1 << self.k) - 1
        inv = 1
        bits = 1
        while bits < self.k:
            bits = min(self.k, bits * 2)
            bm = (1 << bits) - 1
            inv = (inv * (2 - (mod & bm) * inv)) & bm
        self.np = (-inv) & self.mask
        self.r = (1 << self.k) - mod
        self.shift = max(0, self.k - 40)
        self.top_m = (self.m >> self.shift) + 1

    def redc(self, t: int) -> int:
        u = ((t & self.mask) * self.np) & self.mask
        x = (t + u * self.m) >> self.k
        return x - self.m if x >= self.m else x

    def pow_multi_small(self, bases_exps: list[tuple[int, int]]) -> int:
        """Compute prod b_i^{e_i} mod m via simultaneous Straus-Shamir exponentiation."""
        items = [(b, e) for b, e in bases_exps if e > 0]
        if not items:
            return 1 % self.m
        max_bits = max(e.bit_length() for _, e in items)
        tbl = [1] * (1 << len(items))
        for mask in range(1, 1 << len(items)):
            lsb = mask & -mask
            tbl[mask] = tbl[mask ^ lsb] * items[lsb.bit_length() - 1][0]
        acc = self.r
        for bit in range(max_bits - 1, -1, -1):
            acc = self.redc(acc * acc)
            idx = 0
            for i, (_, e) in enumerate(items):
                if (e >> bit) & 1:
                    idx |= 1 << i
            if idx:
                acc *= tbl[idx]
                if acc >= self.m:
                    q = (acc >> self.shift) // self.top_m
                    if q:
                        acc -= q * self.m
                    while acc >= self.m:
                        acc -= self.m
        return self.redc(acc)


def _selftest_montgomery() -> int:
    rng = random.Random(50505)
    count = 0
    for er in (1, 2, 5, 17, 64, 150):
        mod = pow(5, er)
        ctx = MontCtx(mod)
        _require((ctx.m * (-ctx.np)) % (1 << ctx.k) == 1, "Hensel inverse mismatch")
        for _ in range(10):
            items = [(q, rng.randint(0, 5000)) for q in (3, 7, 11, 13)]
            got = ctx.pow_multi_small(items)
            ref = 1
            for q, e in items:
                ref = (ref * pow(q, e, mod)) % mod
            _require(got == ref, f"MontCtx mismatch at 5^{er}")
            count += 1
    return count


def verify_p5_red_sum_regression() -> dict[str, Any]:
    """Reconstruct p = 5 red-sum slices from labeled residual graphs and match 18 frozen checksums."""
    st_cnt = _selftest_montgomery()
    comparisons: list[dict[str, Any]] = []

    # Part A: (11, 4) j = 2 and j = 3 (T_2: 5^424500, T_1: 5^424000)
    d4 = json.loads((DATA_DIR / "results_n11_k4.json").read_text(encoding="utf-8"))
    pe4 = {m: a_block_pe(4, m) for m in range(2, 11)}
    vp5_4 = {m: pe4[m].get(5, 0) for m in range(2, 11)}
    pe_b = pe4[10]
    vp_b = vp5_4[10]
    w2_4 = a_block_small(4, 2) - 1
    w3_4 = a_block_small(4, 3) - 1
    w4_4 = a_block_small(4, 4) - 1
    a7_4 = a_block_small(4, 7)

    # Also verify exact F02 vanishing counts when restoring common a_4, a_5 factors on j = 2
    vanished_j2: list[list[int]] = []
    for j in (2, 3):
        e_red2 = 424_500 - j * vp_b
        e_red1 = 424_000 - j * vp_b
        # Confirm every r <= 5 class vanishes mod 5^{e_red2} using exact lower bound (incl. common a_4, a_5)
        surv_terms: list[tuple[int, int, int, int, int, int, int]] = []
        for r in range(0, 11):
            t = 10 - r
            mr = t * (t - 1) // 2
            m_hi = 13 if r == 0 else (19 if r == 1 else mr)
            for m in range(m_hi + 1):
                k3_ub = min(math.comb(t, 3), k_j_bound(m, 3))
                k4_ub = min(math.comb(t, 4), k_j_bound(m, 4))
                k7_ub = min(math.comb(t, 7), k_j_bound(m, 7)) if r in (2, 3) else 0
                e8_lb = max(0, m - k7_ub)
                mv_safe = t * vp5_4[9] + e8_lb * vp5_4[8] + (45 - mr) * vp5_4[3]
                mv_full = mv_safe + (120 - k3_ub) * vp5_4[4] + (210 - k4_ub) * vp5_4[5]
                if j == 2 and mv_safe < e_red2 <= mv_full:
                    vanished_j2.append([r, m])
                if mv_full >= e_red2:
                    continue
                _require(r >= 6, f"Unexpected surviving class {(r, m)} with r <= 5 at j={j}")
                edges = list(itertools.combinations(range(t), 2))
                hist: dict[tuple[int, int], int] = {}
                for ec in itertools.combinations(range(mr), m):
                    es = {edges[idx] for idx in ec}
                    k3_c = sum(
                        1
                        for c in itertools.combinations(range(t), 3)
                        if (c[0], c[1]) in es and (c[0], c[2]) in es and (c[1], c[2]) in es
                    )
                    k4_c = sum(
                        1
                        for c in itertools.combinations(range(t), 4)
                        if all((c[a], c[b]) in es for a in range(4) for b in range(a + 1, 4))
                    )
                    hist[(k3_c, k4_c)] = hist.get((k3_c, k4_c), 0) + 1
                for (k3_c, k4_c), gcnt in sorted(hist.items()):
                    _require(k4_c == 0 and k3_c <= 1, f"Unexpected clique count {(k3_c, k4_c)} at {(r, m)}")
                    v_base = t * vp5_4[9] + m * vp5_4[8] + (45 - mr) * vp5_4[3] + (120 - k3_c) * vp5_4[4] + 210 * vp5_4[5]
                    if v_base < e_red2:
                        surv_terms.append((v_base, r, t, mr, m, k3_c, gcnt))

        v_da = 10 * vp5_4[2] + 45 * vp5_4[3] + 120 * vp5_4[4] + 210 * vp5_4[5]
        vmin = min([v_da] + [x[0] for x in surv_terms])
        er_max = e_red2 - vmin
        mod_max = form_pe({5: er_max})
        acc = 0
        for v_base, r, t, mr, m, k3_c, gcnt in surv_terms:
            er = e_red2 - v_base
            ctx = MontCtx(form_pe({5: er}))
            pe_t: dict[int, int] = {}
            pe_add(pe_t, pe_b, j)
            for mm, cnt in ((9, t), (8, m), (3, 45 - mr), (4, 120 - k3_c), (5, 210)):
                pe_add(pe_t, pe4[mm], cnt)
            u = ctx.pow_multi_small([(q, e) for q, e in pe_t.items() if q != 5])
            fac = (11 * math.comb(10, r) * gcnt * pow(w2_4, r, ctx.m)) % ctx.m
            if mr - m:
                fac = (fac * pow(w3_4, mr - m, ctx.m)) % ctx.m
            if k3_c:
                fac = (fac * pow(a7_4 + w4_4, k3_c, ctx.m)) % ctx.m
            acc = (acc + ((u * fac) % ctx.m) * form_pe({5: v_base - vmin})) % mod_max

        er_da = e_red2 - v_da
        ctx_da = MontCtx(form_pe({5: er_da}))
        pe_da: dict[int, int] = {}
        pe_add(pe_da, pe_b, j)
        for mm, cnt in ((2, 10), (3, 45), (4, 120), (5, 210)):
            pe_add(pe_da, pe4[mm], cnt)
        u_da = ctx_da.pow_multi_small([(q, e) for q, e in pe_da.items() if q != 5])
        acc = (acc - u_da * form_pe({5: v_da - vmin})) % mod_max

        for mname, ep, e_red in (("T2", 424_500, e_red2), ("T1", 424_000, e_red1)):
            er_m = e_red - vmin
            val = acc if er_m == er_max else acc % form_pe({5: er_m})
            got_cks = [((val % mck) * pow(5, j * vp_b + vmin, mck)) % mck for mck in CK_MODS]
            exp_cks = [ch[f"b{j}_red_ck"] for ch in d4[mname]["channels"] if ch["p"] == 5][0]
            _require(got_cks == exp_cks, f"(11, 4) j={j} {mname} p=5 mismatch: {got_cks} != {exp_cks}")
            comparisons.append(
                {
                    "pair": [11, 4],
                    "level_j": j,
                    "modulus": mname,
                    "p_exp": ep,
                    "surviving_classes": [[x[1], x[4]] for x in surv_terms],
                    "checksums": got_cks,
                    "matches_frozen": True,
                }
            )
    _require(vanished_j2 == [[6, 1], [6, 2], [6, 3]], f"Unexpected F02 j=2 vanishing classes: {vanished_j2}")

    # Part B: (12, 6) j = 1 (T_star: 5^1047000, T_prime: 5^1046800)
    d6 = json.loads((DATA_DIR / "results_n12_k6.json").read_text(encoding="utf-8"))
    pe6 = {m: a_block_pe(6, m) for m in range(2, 12)}
    vp5_6 = {m: pe6[m].get(5, 0) for m in range(2, 12)}
    pe_e6 = dict(pe6[11])
    pe_e6[3] -= 1
    vp_e6 = pe_e6[5]
    e_red_s = 1_047_000 - vp_e6
    e_red_p = 1_046_800 - vp_e6
    surv6: list[tuple[int, int]] = []
    for r in range(1, 12):
        t = 11 - r
        mr = t * (t - 1) // 2
        for m in range(mr + 1):
            k3_ub = min(math.comb(t, 3), k_j_bound(m, 3))
            k4_ub = min(math.comb(t, 4), k_j_bound(m, 4))
            k5_ub = min(math.comb(t, 5), k_j_bound(m, 5))
            mv = (
                t * vp5_6[10]
                + m * vp5_6[9]
                + (55 - mr) * vp5_6[3]
                + (165 - k3_ub) * vp5_6[4]
                + (330 - k4_ub) * vp5_6[5]
                + (462 - k5_ub) * vp5_6[6]
            )
            if mv < e_red_s:
                surv6.append((r, m))
    _require(surv6 == [(10, 0), (11, 0)], f"Unexpected (12, 6) surviving p=5 red classes: {surv6}")

    pe_base6: dict[int, int] = {}
    for mm, cnt in ((3, 55), (4, 165), (5, 330), (6, 462)):
        pe_add(pe_base6, pe6[mm], cnt)
    v_11 = pe_base6[5]
    v_10 = v_11 + vp5_6[10]
    v_da6 = v_11 + 11 * vp5_6[2]
    er6 = e_red_s - v_11
    mod6 = form_pe({5: er6})
    ctx6 = MontCtx(mod6)
    pe_tot6 = dict(pe_base6)
    pe_add(pe_tot6, pe_e6, 1)
    u_common6 = ctx6.pow_multi_small([(q, e) for q, e in pe_tot6.items() if q != 5])
    er10 = er6 - (v_10 - v_11)
    ctx10 = MontCtx(form_pe({5: er10}))
    u_10 = ctx10.pow_multi_small([(q, e) for q, e in pe6[10].items() if q != 5])
    a2_6 = a_block_small(6, 2)
    a2_6_u = a2_6 // 5
    w2_6 = a2_6 - 1
    t11 = (12 * pow(w2_6, 11)) % mod6
    t10 = (132 * pow(w2_6, 10) * u_10 % ctx10.m) * form_pe({5: v_10 - v_11})
    td6 = (pow(a2_6_u, 11) * form_pe({5: v_da6 - v_11})) % mod6
    tot6 = ((t11 + t10 - td6) % mod6) * u_common6 % mod6

    for mname, ep, e_red in (("T_star", 1_047_000, e_red_s), ("T_prime", 1_046_800, e_red_p)):
        er_m = e_red - v_11
        val = tot6 if er_m == er6 else tot6 % form_pe({5: er_m})
        got_cks = [((val % mck) * pow(5, vp_e6 + v_11, mck)) % mck for mck in CK_MODS]
        exp_cks = [ch["e_s_red_ck"] for ch in d6[mname]["channels"] if ch["p"] == 5][0]
        _require(got_cks == exp_cks, f"(12, 6) j=1 {mname} p=5 mismatch: {got_cks} != {exp_cks}")
        comparisons.append(
            {
                "pair": [12, 6],
                "level_j": 1,
                "modulus": mname,
                "p_exp": ep,
                "surviving_classes": [[10, 0], [11, 0]],
                "checksums": got_cks,
                "matches_frozen": True,
            }
        )

    total_cks = 3 * len(comparisons)
    _require(total_cks == 18, f"Expected 18 checksum comparisons, got {total_cks}")
    return {
        "montgomery_selftest_trials": st_cnt,
        "slice_count": len(comparisons),
        "checksum_comparisons_total": total_cks,
        "checksum_comparisons_matched": total_cks,
        "n11_k4_j2_candidates_vanishing_after_a4_a5_restoration": vanished_j2,
        "slices": comparisons,
    }


# ---------------------------------------------------------------------------
# 5. Vandermonde operator order check (F01)
# ---------------------------------------------------------------------------


def verify_vandermonde_orders() -> dict[str, Any]:
    """Verify ord(I + delta) on (Z / 2^a Z)^h == 2^{a + floor(log_2(h - 1))} for a=1..5, h=2..6."""
    table: dict[str, int] = {}
    for a in range(1, 6):
        mod = 1 << a
        for h in range(2, 7):
            expected = 1 << (a + (h - 1).bit_length() - 1)
            # (I + delta)^m == I mod 2^a iff mod | binom(m, j) for all 1 <= j <= h - 1
            found = None
            for m in range(1, expected + 1):
                if all(math.comb(m, j) % mod == 0 for j in range(1, h)):
                    found = m
                    break
            _require(found == expected, f"ord mismatch at a={a}, h={h}: {found} != {expected}")
            table[f"a{a}_h{h}"] = found

    # Explicit F01 witness at a = 4, h = 5, L = e_5
    diff16 = [math.comb(16, 4 - i) % 16 for i in range(4)] + [0]
    diff32 = [math.comb(32, 4 - i) % 16 for i in range(4)] + [0]
    diff64 = [math.comb(64, 4 - i) % 16 for i in range(4)] + [0]
    _require(diff16 == [12, 0, 8, 0, 0], f"Unexpected diff16: {diff16}")
    _require(diff32 == [8, 0, 0, 0, 0], f"Unexpected diff32: {diff32}")
    _require(diff64 == [0, 0, 0, 0, 0], f"Unexpected diff64: {diff64}")
    _require(all(math.comb(64, j) % 16 == 0 for j in range(1, 5)), "16 does not divide binom(64, 1..4)")

    return {
        "a_range": [1, 5],
        "h_range": [2, 6],
        "cases_verified": len(table),
        "formula": "2^(a + floor(log2(h - 1)))",
        "orders": table,
        "a4_h5_order": 64,
        "a4_h5_diff_step16_e5_mod16": diff16,
        "a4_h5_diff_step32_e5_mod16": diff32,
        "binom_64_1_to_4_divisible_by_16": True,
    }


def _default_out() -> Path:
    return Path(os.environ.get("TEMP") or tempfile.gettempdir()) / "results_r25_sharp_bounds_replay.json"


def main(argv: list[str] | None = None) -> int:
    if not __debug__:
        raise RuntimeError("Optimized execution (python -O) is disabled for proof verification.")
    parser = argparse.ArgumentParser(description="Verify Release 25 sharp bounds, F01/F10, and p=5 red-sum slices.")
    parser.add_argument("--out", type=Path, default=_default_out(), help="Output JSON path (defaults to temp dir).")
    parser.add_argument(
        "--write-frozen",
        action="store_true",
        help="Explicitly write deterministic output to data/results_r25_sharp_bounds.json.",
    )
    args = parser.parse_args(argv)
    out_path = FROZEN_OUT if args.write_frozen else args.out
    _reject_locked_out(out_path, allow_target=FROZEN_OUT if args.write_frozen else None)

    print("[1/5] Verifying degree-independent shifted-fraction criterion (3,600 trials + example)...", flush=True)
    sec1 = verify_degree_independent_criterion()
    print("[2/5] Verifying sharp (10, 1) obstruction (i >= 8 two-channel, i >= 10 arbitrary)...", flush=True)
    sec2 = verify_sharp_n10_k1()
    print("[3/5] Verifying (10, 2) T_direct = 3^6000 * 5^171228, witness, and F10 M'(10, 2) log2...", flush=True)
    sec3 = verify_n10_k2_t_direct_and_f10()
    print("[4/5] Verifying independent p = 5 nested red-sum regression (18 checksums)...", flush=True)
    sec4 = verify_p5_red_sum_regression()
    print("[5/5] Verifying Vandermonde operator orders (a = 1..5, h = 2..6, F01)...", flush=True)
    sec5 = verify_vandermonde_orders()

    payload: dict[str, Any] = {
        "schema_version": "1.0",
        "homonym_firewall_aligned": True,
        "non_materialization_compliant": True,
        "forbidden_block_vectors_guarded": len(FORBIDDEN_BLOCK_VECTORS),
        "degree_independent_criterion": sec1,
        "sharp_n10_k1_obstruction": sec2,
        "n10_k2_t_direct_and_f10": sec3,
        "p5_red_sum_regression": sec4,
        "vandermonde_order_f01": sec5,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    txt = json.dumps(payload, indent=2, sort_keys=False, allow_nan=False) + "\n"
    out_path.write_bytes(txt.encode("utf-8"))
    print(f"[DONE] All 5 verification sections passed; saved {out_path} ({len(txt)} bytes).", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
