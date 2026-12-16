#!/usr/bin/env python3
"""Independent verification of the external-referee sharpening proposals for CAR-O03 Wave E.

Seat A report items: B6 (Theorem 4B/4C numerics), C2 (10,1), C3 (10,2), C4 (12,5) blueprint.
Seat B report items: F11, F12, P2, P3, P4, R6.

Pure Python stdlib. Every number is re-derived here; nothing is copied from saved artifacts.

Non-materialization: no integer equal to A(k, m) (or A(k, m)/g for a small g) with m >= 9 is
ever formed. All explicitly formed prime-power products pass through `form_pe`, which rejects
every forbidden exponent vector. Blocks with m >= 9 enter only through pow(b, e, mod), through
exponent arithmetic (cancellation against W_0, which is a product of m <= 8 blocks), or through
pure-integer D_LOG logarithm brackets.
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
import time
from decimal import Decimal, getcontext
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

sys.dont_write_bytecode = True
getcontext().prec = 80

BASE_DIR = Path(__file__).resolve().parents[1]
DATA_DIR = BASE_DIR / "data"
OUT_PATH = DATA_DIR / "results_frontier_v2_sharpenings.json"
D_LOG = 100_000
LN2 = Decimal(2).ln()


def _reject_locked_out(out_path: Path) -> None:
    """Refuse to overwrite locked data/results_*.json or data_manifest_sha256.json."""
    if not DATA_DIR.is_dir():
        return
    locked = list(DATA_DIR.glob("results_*.json")) + [DATA_DIR / "data_manifest_sha256.json"]
    if out_path.exists():
        for lp in locked:
            if lp.exists() and os.path.samefile(out_path, lp):
                raise RuntimeError(f"Refusing to overwrite locked release artifact: {lp}")
    resolved = out_path.resolve(strict=False)
    for lp in locked:
        if resolved == lp.resolve(strict=False):
            raise RuntimeError(f"Refusing to overwrite locked release artifact path: {lp}")


# ---------------------------------------------------------------------------
# Block arithmetic A(k, m) = prod_{b=1}^{min(k,m)} (2b+1)^{S(m,b) 2^{m-b}}
# ---------------------------------------------------------------------------


@lru_cache(maxsize=None)
def stirling2(m: int, b: int) -> int:
    if m == 0 and b == 0:
        return 1
    if m <= 0 or b <= 0 or b > m:
        return 0
    return b * stirling2(m - 1, b) + stirling2(m - 1, b - 1)


def factor_odd(v: int) -> dict[int, int]:
    out: dict[int, int] = {}
    d = 3
    while d * d <= v:
        while v % d == 0:
            out[d] = out.get(d, 0) + 1
            v //= d
        d += 2
    if v > 1:
        out[v] = out.get(v, 0) + 1
    return out


@lru_cache(maxsize=None)
def _block_pe(k: int, m: int) -> tuple[tuple[int, int], ...]:
    if m <= 1:
        return ((3, 1),) if (m == 1 and k >= 1) else ()
    acc: dict[int, int] = {}
    for b in range(1, min(k, m) + 1):
        ex = stirling2(m, b) << (m - b)
        for p, c in factor_odd(2 * b + 1).items():
            acc[p] = acc.get(p, 0) + c * ex
    return tuple(sorted(acc.items()))


def block_pe(k: int, m: int) -> dict[int, int]:
    return dict(_block_pe(k, m))


def vp(k: int, m: int, p: int) -> int:
    return block_pe(k, m).get(p, 0)


def _key(pe: dict[int, int]) -> tuple[tuple[int, int], ...]:
    return tuple(sorted((p, e) for p, e in pe.items() if e))


FORBIDDEN: set[tuple[tuple[int, int], ...]] = set()
for _k in range(1, 14):
    for _m in range(9, 15):
        _pe = block_pe(_k, _m)
        FORBIDDEN.add(_key(_pe))
        for _p in list(_pe):
            _q = dict(_pe)
            _q[_p] -= 1
            FORBIDDEN.add(_key(_q))
FORMED_LOG: list[str] = []


def form_pe(pe: dict[int, int], tag: str) -> int:
    """Form prod p^e exactly, refusing any vector equal to A(k,m) or A(k,m)/p with m >= 9."""
    key = _key(pe)
    if key in FORBIDDEN:
        raise ValueError(f"refusing to materialize a forbidden block product: {tag}")
    FORMED_LOG.append(tag)
    out = 1
    for p, e in key:
        out *= p**e
    return out


def block_small(k: int, m: int) -> int:
    if not (0 <= m <= 8):
        raise ValueError(f"exact blocks only for 0 <= m <= 8, got m={m}")
    return form_pe(block_pe(k, m), f"A({k},{m})") if m >= 1 else 1


@lru_cache(maxsize=None)
def log2_int_bounds(p: int, d: int = D_LOG) -> tuple[int, int]:
    """2^lo <= p^d < 2^hi with hi = lo + 1 (pure integer)."""
    bl = (p**d).bit_length()
    return bl - 1, bl


def pe_dlog(pe: dict[int, int], d: int = D_LOG) -> tuple[int, int]:
    lo = sum(e * log2_int_bounds(p, d)[0] for p, e in pe.items() if e)
    hi = sum(e * log2_int_bounds(p, d)[1] for p, e in pe.items() if e)
    return lo, hi


def log2_dec(x: int) -> Decimal:
    """High-precision log2 of a positive integer (reporting only; top 240 bits, rel. err < 2^-230)."""
    bl = x.bit_length()
    if bl <= 240:
        return Decimal(x).ln() / LN2
    sh = bl - 240
    return Decimal(sh) + Decimal(x >> sh).ln() / LN2


def log2_gt(x: int, num: int, den: int) -> bool:
    """Exact sufficient test for log2(x) > num/den using a 256-bit truncation of x."""
    sh = max(0, x.bit_length() - 256)
    top = x >> sh
    e = num - sh * den
    if e < 0:
        return True
    return top**den > (1 << e)


def log2_lt(x: int, num: int, den: int) -> bool:
    """Exact sufficient test for log2(x) < num/den using a 256-bit truncation of x."""
    sh = max(0, x.bit_length() - 256)
    top = x >> sh
    e = num - sh * den
    if e < 0:
        return False
    return (top + 1) ** den < (1 << e)


def kk_shadow(m: int, r: int) -> int:
    """Kruskal-Katona minimum lower shadow size of m r-sets (cascade formula)."""
    sh = 0
    rem = m
    j = r
    while rem > 0 and j >= 1:
        a = j
        while math.comb(a + 1, j) <= rem:
            a += 1
        sh += math.comb(a, j - 1)
        rem -= math.comb(a, j)
        j -= 1
    return sh


def masks(n: int, r: int) -> list[int]:
    return [sum(1 << x for x in c) for c in itertools.combinations(range(n), r)]


def check_kk_against_colex() -> dict[str, object]:
    out = {}
    for n, r in ((10, 6), (9, 4), (10, 4), (9, 3)):
        sets = sorted(itertools.combinations(range(n), r), key=lambda c: tuple(reversed(c)))
        low_idx = {c: i for i, c in enumerate(itertools.combinations(range(n), r - 1))}
        sh = 0
        ok = True
        for m, c in enumerate(sets, start=1):
            for sub in itertools.combinations(c, r - 1):
                sh |= 1 << low_idx[sub]
            if sh.bit_count() != kk_shadow(m, r):
                ok = False
        assert ok
        out[f"n{n}_r{r}"] = {"sizes_checked": len(sets), "cascade_equals_colex_shadow": True}
    return out


# ---------------------------------------------------------------------------
# n = 10 family valuation model (direct counting on [10])
# ---------------------------------------------------------------------------

N10 = 10
FULL10 = (1 << N10) - 1
SETS10 = {s: masks(N10, s) for s in range(2, 9)}
PAIRS10 = [z for z in SETS10[5] if z & 1]  # one representative (containing 0) per complementary pair


def intersecting(fam: list[int]) -> bool:
    return all(x & y for x, y in itertools.combinations(fam, 2))


def direct_exponents(fam: list[int]) -> dict[str, int]:
    """Exponents of the normalized summand for a fixed family F_{<5} (members of size 2..4)."""
    assert intersecting(fam)

    def free(y: int) -> bool:
        return all(y & x for x in fam)

    out = {"c2": 0, "c3": 0, "c4": 0}
    for x in fam:
        out[f"c{x.bit_count()}"] += 1
    for m, norm in ((8, 36), (7, 84), (6, 126)):
        out[f"a{m}"] = sum(1 for y in SETS10[m] if free(y)) - norm
    half = both = none = 0
    for z in PAIRS10:
        fz, fc = free(z), free(FULL10 ^ z)
        if fz and fc:
            both += 1
        elif fz or fc:
            half += 1
        else:
            none += 1
    out.update({"half": half, "both": both, "none": none})
    return out


def upper_shadow_count(fam: list[int], s: int) -> int:
    return sum(1 for z in SETS10[s] if any((x & z) == x for x in fam))


def family_stats(gens: list[int]) -> dict[str, int]:
    """Compute grouped-contribution stats (c2, c3, f3, c4, f4, one) for an antichain of generators.

    Here c_s counts the minimal (incomparable) generators of size s, and f_s counts the
    free s-sets strictly containing a smaller generator in `gens`. Summing over all 2^{f_3 + f_4}
    optional inclusions of these free supersets multiplies the grouped contribution by
    (1 + w_3)^{f_3} (1 + w_4)^{f_4} = a_3^{f_3} a_4^{f_4} (while their complementary upper
    sets remain blocked, costing a_{10-s} per element). This is strictly the GROUPED valuation
    model: evaluating a single ungrouped lower family without summing its free supersets omits
    the -f_s * v_p(a_s) credit (e.g., on the 6-triple witness six_triples_01j with c3=6, f4=27,
    one=56, the grouped 5-adic loss is 18,012 whereas the individual lower-family loss without
    summing free 4-sets is 18,012 + 27 * 28 = 18,768).
    """
    small = [x for x in gens if x.bit_count() < 4]
    f3 = sum(1 for z in SETS10[3] if any((x & z) == x and x != z for x in small if x.bit_count() < 3))
    f4 = sum(1 for z in SETS10[4] if any((x & z) == x for x in small))
    st = {
        "c2": sum(1 for x in gens if x.bit_count() == 2),
        "c3": sum(1 for x in gens if x.bit_count() == 3),
        "f3": f3,
        "c4": sum(1 for x in gens if x.bit_count() == 4),
        "f4": f4,
        "one": upper_shadow_count(gens, 5),
    }
    return st


def valuation_coeffs(k: int, p: int) -> dict[str, int]:
    """Loss coefficients: base - v_p = sum coef * stat (derived from block valuations)."""
    return {
        "c2": vp(k, 8, p),
        "c3": vp(k, 7, p),
        "f3": vp(k, 7, p) - vp(k, 3, p),
        "c4": vp(k, 6, p),
        "f4": vp(k, 6, p) - vp(k, 4, p),
        "one": -vp(k, 5, p),
    }


def base_val(k: int, p: int) -> int:
    return 9 * vp(k, 8, p) + 36 * vp(k, 7, p) + 84 * vp(k, 6, p)


def loss(st: dict[str, int], k: int, p: int) -> int:
    co = valuation_coeffs(k, p)
    return sum(co[x] * st[x] for x in co)


def to_bits(fam: list[int]) -> list[list[int]]:
    return [[i for i in range(N10) if (x >> i) & 1] for x in fam]


def set_mask(*xs: int) -> int:
    return sum(1 << x for x in xs)


def check_valuation_model(k: int, rng: random.Random) -> dict[str, object]:
    """Direct [10] counting vs the grouped (c,f,one) loss formula, incl. free-superset invariance."""
    fams = []
    s4 = SETS10[4]
    star = [x for x in s4 if x & 1]
    fams.append(rng.sample(star, 17))
    fams.append([set_mask(0, 1, j) for j in range(2, 8)])
    fams.append([set_mask(0, 1, 2), set_mask(0, 3, 4, 5), set_mask(1, 3, 6, 7), set_mask(0, 1, 8, 9)])
    fams.append([set_mask(0, 1), set_mask(0, 2, 3), set_mask(1, 2, 4, 5)])
    checked = 0
    for gens in fams:
        assert intersecting(gens)
        st = family_stats(gens)
        free4 = [z for z in s4 if z not in gens and any((x & z) == x for x in gens if x.bit_count() < 4)]
        free3 = [z for z in SETS10[3] if z not in gens and any((x & z) == x for x in gens if x.bit_count() < 3)]
        ex0 = direct_exponents(gens)
        assert ex0["none"] == 0 and ex0["half"] == st["one"]
        # adding any free superset leaves every upper exponent unchanged (so it sums to a_s^{f_s})
        for z in (free3 + free4)[:12]:
            ex1 = direct_exponents(gens + [z])
            assert all(ex1[key] == ex0[key] for key in ("a6", "a7", "a8", "half", "both"))
        # every chosen-or-free set is counted exactly once in the upper deficits
        assert ex0["a8"] == 9 - st["c2"]
        assert ex0["a7"] == 36 - st["c3"] - st["f3"]
        assert ex0["a6"] == 84 - st["c4"] - st["f4"]
        for p in (3, 5):
            v_direct = (
                ex0["a8"] * vp(k, 8, p) + ex0["a7"] * vp(k, 7, p) + ex0["a6"] * vp(k, 6, p)
                + st["f3"] * vp(k, 3, p) + st["f4"] * vp(k, 4, p) + ex0["half"] * vp(k, 5, p)
            )
            assert base_val(k, p) - v_direct == loss(st, k, p)
        checked += 1
    return {"families_checked": checked, "direct_counting_matches_loss_formula": True, "none_free_pairs": 0}


# ---------------------------------------------------------------------------
# C2 / F11 / P4 / B6: (n, k) = (10, 1)
# ---------------------------------------------------------------------------


def section_n10_k1(rng: random.Random) -> dict[str, object]:
    k = 1
    a = {m: block_small(k, m) for m in range(2, 9)}
    for m in range(2, 9):
        assert block_pe(k, m) == {3: 2 ** (m - 1)}
    t5 = 2 * a[5] - 1
    assert t5 == 86_093_441 == 7**2 * 191 * 9199
    assert factor_odd(t5) == {7: 2, 191: 1, 9199: 1}
    w4 = a[4] - 1
    assert math.gcd(t5, 3) == 1 and math.gcd(t5, w4) == 1
    # M'(10,1): e = A(1,9) = 3^256 (never formed), g = gcd(e, 10) = 1
    assert block_pe(1, 9) == {3: 256}
    g = math.gcd(pow(3, 256, 10), 10)
    assert g == 1

    def mp_mod(mod: int) -> int:
        return (pow(3, 256, mod) + 20) % mod

    assert math.gcd(mp_mod(t5), t5) == 1 and mp_mod(3) != 0
    small_primes = [p for p in (47, 109, 163, 409) if mp_mod(p) == 0 and mp_mod(p * p) != 0]
    assert small_primes == [47, 109, 163, 409]

    # P4: a_{5+i} = 2^{-2^i} (mod t5), i = 0..4 (a_9 via modular exponentiation only)
    inv2 = pow(2, -1, t5)
    p4 = []
    for i in range(5):
        lhs = pow(3, 2 ** (4 + i), t5)
        assert lhs == pow(inv2, 2**i, t5)
        p4.append(i)

    # valuation coefficients of the (r2=0, b3=0) sector
    co3 = valuation_coeffs(k, 3)
    assert base_val(k, 3) == 6144 and co3["c4"] == 32 and co3["one"] == -16
    model = check_valuation_model(k, rng)

    # tight condition (b): sum C(10,s) w_s / a_{10-s} < 1/2 implies prod (1 + w_s/a_{10-s})^C < 2
    tight = sum(Fraction(math.comb(10, s) * (a[s] - 1), a[10 - s]) for s in (2, 3, 4))
    assert tight < Fraction(1, 2)

    # W_0(10,1) = a8^9 a7^36 a6^84 t5^126 = 3^6144 t5^126 (product of m <= 8 blocks only)
    w0 = a[8] ** 9 * a[7] ** 36 * a[6] ** 84 * t5**126
    p3_6144 = form_pe({3: 6144}, "3^6144 = a8^9 a7^36 a6^84")
    assert w0 == p3_6144 * t5**126
    w0_bits = w0.bit_length()
    # q_max_tight = floor(2 W_0 / M'), M' = 3^256 + 20. X := 2 W_0 / 3^256 = 2 3^5888 t5^126 (exact).
    x = 2 * form_pe({3: 5888}, "3^5888") * t5**126
    lo3, hi3 = log2_int_bounds(3)
    assert 256 * lo3 > 405 * D_LOG  # 3^256 > 2^405 > 20 * 2^400, so M' < 3^256 (1 + 2^-400)
    q_hi = x - 1  # q_max <= 2W0/M' < X
    q_lo = x - (x >> 400) - 2  # q_max >= 2W0/M' - 1 > X (1 - 2^-400) - 1
    assert q_lo.bit_length() == q_hi.bit_length() == 12655
    assert log2_gt(q_lo, 12654476, 1000) and log2_lt(x, 12654646, 1000)
    qlog = log2_dec(x)
    # thresholds: 3^7984 < q_max < 3^7985
    p7984 = form_pe({3: 7984}, "3^7984")
    assert p7984 < q_lo and 3 * p7984 >= x
    # e3 <= 6144 forces e_t >= 111: 3^6144 t5^110 < q_max <= 3^6144 t5^111
    assert p3_6144 * t5**110 < q_lo and p3_6144 * t5**111 > q_hi
    # every admissible split preserves all i >= 63 families in >= 1 channel
    v3max_i63 = max(base_val(k, 3) - co3["c4"] * i + 16 * min(126, 6 * i) for i in range(63, 85))
    assert v3max_i63 == 6144

    # F11: exhaustive minimum upper 5-shadow of j distinct 4-sets in [10] (first set fixed by symmetry)
    s4 = SETS10[4]
    idx5 = {z: i for i, z in enumerate(SETS10[5])}
    up = [sum(1 << idx5[x | (1 << y)] for y in range(N10) if not (x >> y) & 1) for x in s4]
    min1 = min(u.bit_count() for u in up)
    min2 = min((up[0] | up[j]).bit_count() for j in range(1, 210))
    min3 = min((up[0] | up[j] | up[idx]).bit_count() for j in range(1, 210) for idx in range(j + 1, 210))
    min4 = 10**9
    for j in range(1, 210):
        uj = up[0] | up[j]
        for idx in range(j + 1, 209):
            ul = uj | up[idx]
            mm = min((ul | up[q]).bit_count() for q in range(idx + 1, 210))
            if mm < min4:
                min4 = mm
    sun = [set_mask(1, 2, 3, 4), set_mask(1, 2, 3, 5), set_mask(1, 2, 3, 6)]
    sun_sh = upper_shadow_count(sun, 5)
    assert (min1, min2, min3, min4, sun_sh) == (6, 11, 15, 18, 15)

    # e3 > 6144: every i >= 63 family has v3 <= 6144 < e3 (3-channel); e3 <= 6144: e_t >= 111 and
    # one_5 >= 18 for i >= 4, so the t5-valuation 126 - one_5 <= 108 < e_t (t5-channel).
    return {
        "t5": {"value": t5, "factorization": "7^2 * 191 * 9199", "gcd_with_M_prime": 1},
        "M_prime_simple_prime_divisors_checked": small_primes,
        "P4_a_5_plus_i_equals_2_pow_minus_2_pow_i_mod_t5": {"i_checked": p4, "verdict": "CONFIRMED"},
        "valuation_model_check": model,
        "tight_condition_sum_bound": f"{float(tight):.3e} < 1/2",
        "v3_formula": "v_3 = 6144 - 32 i + 16 one_5 (r2=0, b3=0)",
        "W0_3pow6144_t5pow126": {
            "bit_length": w0_bits,
            "floor_log2": w0_bits - 1,
            "dossier_claim_bits": 13059,
            "verdict": "REFEREE CORRECTION CONFIRMED (bit length 13,060; floor log2 13,059)",
        },
        "q_max_tight": {
            "log2_reporting": f"{qlog:.6f}",
            "bracket_asserted": [12654.476, 12654.646],
            "bit_length": 12655,
            "verdict": "CONFIRMED (inside 12654.476..12654.646)",
        },
        "pure_3adic_threshold": {"3^7984_lt_qmax": True, "3^7985_gt_qmax": True, "e3_needed": 7985},
        "e3_le_6144_forces_et_ge": 111,
        "C2_every_split_preserves_i_ge_63": {
            "max_v3_over_i_ge_63": v3max_i63,
            "min_one5_any_4_distinct_4sets": min4,
            "t5_valuation_bound_for_i_ge_4": 126 - min4,
            "verdict": "CONFIRMED",
        },
        "F11_upper5_shadow_minima": {
            "one_set": min1,
            "two_sets": min2,
            "three_sets": min3,
            "four_sets": min4,
            "sunflower_1234_1235_1236": sun_sh,
            "dossier_claim_3_sets_ge_16": "REFUTED (min 15)",
            "verdict": "CONFIRMED",
        },
    }


# ---------------------------------------------------------------------------
# C3 / F12 / B6: (n, k) = (10, 2)
# ---------------------------------------------------------------------------


def hm_family(x: int, e: int) -> list[int]:
    return [z for z in SETS10[4] if ((z >> x) & 1 and z & e)] + [e]


def cover_number(fam: list[int]) -> int:
    for t in range(1, 5):
        for c in itertools.combinations(range(N10), t):
            cm = set_mask(*c)
            if all(z & cm for z in fam):
                return t
    return 99


def section_n10_k2(rng: random.Random) -> dict[str, object]:
    k = 2
    a = {m: block_small(k, m) for m in range(2, 9)}
    for m in range(2, 10):
        assert block_pe(k, m) == {3: 2 ** (m - 1), 5: (2 ** (m - 1) - 1) * 2 ** (m - 2)}
    t5 = 2 * a[5] - 1
    assert math.gcd(t5, 15) == 1
    assert math.gcd(a[5] - 1, 15) == 1  # w5
    a6w4 = a[6] + a[4] - 1
    assert a6w4 % 3 and a6w4 % 5  # v3 = v5 = 0 for (a6 + w4)
    co5, co3 = valuation_coeffs(k, 5), valuation_coeffs(k, 3)
    base5, base3 = base_val(k, 5), base_val(k, 3)
    assert base5 == 187392 and base3 == 6144
    assert (co5["c3"], co5["f4"], co5["c4"], co5["one"]) == (2016, 468, 496, -120)
    model = check_valuation_model(k, rng)

    tight = sum(Fraction(math.comb(10, s) * (a[s] - 1), a[10 - s]) for s in (2, 3, 4))
    assert tight < Fraction(1, 2)

    # M'(10,2) = (A(2,9) + 20)/5 = 3^256 5^32639 + 4 (never formed)
    assert math.gcd(pow(3, 256, 10) * pow(5, 32640, 10) % 10, 10) == 5

    def mp_mod(mod: int) -> int:
        return (pow(3, 256, mod) * pow(5, 32639, mod) + 4) % mod

    assert mp_mod(3) != 0 and mp_mod(5) != 0 and math.gcd(mp_mod(t5), t5) == 1
    assert mp_mod(409) == 0 and mp_mod(409 * 409) != 0
    d6 = 1_000_000
    l3, h3 = log2_int_bounds(3, d6)
    l5, h5 = log2_int_bounds(5, d6)
    nlo, nhi = 256 * l3 + 32639 * l5, 256 * h3 + 32639 * h5
    assert nlo // d6 == nhi // d6 == 76191 and (nhi % d6) < d6 - 1000
    mp_bits = 76192  # N = 3^256 5^32639 in [2^76191.1, 2^76191.2]; N + 4 has the same bit length

    # q_max_tight(10,2) = floor(2 W_0 / M'); W_0 = 3^6144 5^187392 t5^126 (m <= 8 blocks)
    w0 = a[8] ** 9 * a[7] ** 36 * a[6] ** 84 * t5**126
    assert w0 == form_pe({3: 6144, 5: 187392}, "W0 power part") * t5**126
    q_x = 2 * form_pe({3: 5888, 5: 154753}, "2W0/N power part") * t5**126  # = 2W0/N, N = 3^256 5^32639
    q_hi = q_x - 1
    q_lo = q_x - (q_x >> 998) - 2  # M' = N + 4 <= N (1 + 2^-1000)
    assert q_lo.bit_length() == q_hi.bit_length() == 407088
    qlog = log2_dec(q_x)

    def exceeds(e3: int, e5: int) -> bool:
        """Exact: 3^e3 5^e5 >= 2W0/N > q_max, by cancellation against W_0."""
        x3, x5 = e3 + 256 - 6144, e5 + 32639 - 187392
        lhs = form_pe({3: max(x3, 0), 5: max(x5, 0)}, f"cmp lhs {e3},{e5}")
        rhs = 2 * t5**126 * form_pe({3: max(-x3, 0), 5: max(-x5, 0)}, f"cmp rhs {e3},{e5}")
        return lhs >= rhs

    def below(e3: int, e5: int) -> bool:
        """Exact: 3^e3 5^e5 N (1 + 2^-998) <= 2W0, hence 3^e3 5^e5 < q_max."""
        x3, x5 = e3 + 256 - 6144, e5 + 32639 - 187392
        lhs = form_pe({3: max(x3, 0), 5: max(x5, 0)}, f"cmp lhs {e3},{e5}")
        rhs = 2 * t5**126 * form_pe({3: max(-x3, 0), 5: max(-x5, 0)}, f"cmp rhs {e3},{e5}")
        return lhs * ((1 << 998) + 1) <= rhs << 998

    moduli = {"R21_5pow175324": (0, 175324), "waveE_3pow5472_5pow171590": (5472, 171590),
              "seatA_new_3pow5712_5pow171426": (5712, 171426)}
    l3d, h3d = log2_int_bounds(3)
    l5d, h5d = log2_int_bounds(5)
    mod_rows = {}
    for name, (e3, e5) in moduli.items():
        assert exceeds(e3, e5)
        e5min = e5
        while exceeds(e3, e5min - 1):
            e5min -= 1
        assert below(e3, e5min - 1)
        lo_d = Fraction(e3 * l3d + e5 * l5d, D_LOG)
        mod_rows[name] = {
            "exceeds_exact_q_max_tight": True,
            "log2_reporting": f"{Decimal(e3) * Decimal(3).ln() / LN2 + Decimal(e5) * Decimal(5).ln() / LN2:.5f}",
            "lower_log2_DLOG_100000": f"{float(lo_d):.5f}",
            "minimal_e5_for_same_e3": e5min,
            "five_adic_cutoff": base5 - e5,
            "five_adic_cutoff_at_minimal_e5": base5 - e5min,
        }
    assert mod_rows["R21_5pow175324"]["minimal_e5_for_same_e3"] == 175324
    t_new_lo = Fraction(5712 * l3d + 171426 * l5d, D_LOG)
    assert f"{float(t_new_lo):.5f}" == "407090.74944"
    # Wave E's own q_max_tight convention: ceil(W0 hi) + 126 + 1 - floor(M' lo) (conservative)
    pe_w0 = {3: 6144 + 126 * 16, 5: 187392 + 126 * 120}
    w0_hi = -(-pe_dlog(pe_w0)[1] // D_LOG) + 126
    mp_lo = pe_dlog({3: 256, 5: 32639})[0] // D_LOG
    waveE_qmax_conv = w0_hi + 1 - mp_lo

    # Hilton-Milner (theorem, n = 10 > 2k = 8): non-star intersecting 4-families have <= 75 members
    hm = hm_family(0, set_mask(1, 2, 3, 4))
    hm_st = family_stats(hm)
    assert len(hm) == 75 and intersecting(hm) and cover_number(hm) == 2
    # min over non-star b3 = 0 families of v3 (one_5 >= KK lower 5-shadow of the complementary 6-sets)
    v3_nonstar = [(base3 - 32 * i + 16 * kk_shadow(i, 6), i) for i in range(76)]
    min_v3_nonstar = min(v3_nonstar)[0]
    argmin_v3 = [i for v, i in v3_nonstar if v == min_v3_nonstar]
    assert min_v3_nonstar == 5712 and argmin_v3 == [74, 75]
    # dual identity one_5 = |lower 5-shadow of complements| on random intersecting families
    for _ in range(20):
        fam = rng.sample([z for z in SETS10[4] if z & 1], rng.randrange(1, 60))
        comp = [FULL10 ^ z for z in fam]
        low = {c ^ (1 << y) for c in comp for y in range(N10) if (c >> y) & 1}
        assert len(low) == upper_shadow_count(fam, 5) >= kk_shadow(len(fam), 6)

    # Star IE on the 126 five-sets through a fixed center <-> 4-subsets of [9], shadow in 3-subsets
    q4 = masks(9, 4)
    i3 = {c: j for j, c in enumerate(masks(9, 3))}
    dn = [sum(1 << i3[q ^ (1 << y)] for y in range(9) if (q >> y) & 1) for q in q4]
    tally: dict[tuple[int, int], int] = {(0, 0): 1}
    for j in range(126):
        tally[(1, dn[j].bit_count())] = tally.get((1, dn[j].bit_count()), 0) + 1
        for idx in range(j + 1, 126):
            key = (2, (dn[j] | dn[idx]).bit_count())
            tally[key] = tally.get(key, 0) + 1
    assert tally == {(0, 0): 1, (1, 4): 126, (2, 7): 1260, (2, 8): 6615}
    min_q3 = min(2 * (dn[x] | dn[y] | dn[z]).bit_count() - 3 for x, y, z in itertools.combinations(range(126), 3))
    assert min_q3 == 15
    assert all(2 * kk_shadow(q, 4) - q >= 15 for q in range(3, 127))
    # star Q-term valuations (derived): v3 = 5472 + 32|dQ| - 16|Q|, v5 = 160848 + 496|dQ| - 120|Q|
    star_b3 = 36 * vp(k, 7, 3) + 9 * vp(k, 8, 3) + 126 * vp(k, 5, 3)
    star_b5 = 36 * vp(k, 7, 5) + 9 * vp(k, 8, 5) + 126 * vp(k, 5, 5)
    assert (star_b3, star_b5) == (5472, 160848)
    three_survivors = {f"{q}_{s}": c for (q, s), c in tally.items() if star_b3 + 32 * s - 16 * q < 5712}
    assert three_survivors == {"0_0": 1, "1_4": 126, "2_7": 1260, "2_8": 6615}

    def star_ie_bounds(e5: int) -> tuple[int, int]:
        lim = e5 - star_b5
        feas = [q for q in range(127) if 496 * kk_shadow(q, 4) - 120 * q < lim]
        qm = max(feas)
        assert feas == list(range(qm + 1))
        return qm, (lim - 1 + 120 * qm) // 496

    ie_new, ie_old = star_ie_bounds(171426), star_ie_bounds(171590)
    assert ie_new == (17, 25) and ie_old == (19, 26)
    # b3 = 0 families with i <= 58 vanish mod 5^171426 (loss <= 496 i - 120 KK(i,6) <= 15966)
    elim = [i for i in range(85) if 496 * i - 120 * kk_shadow(i, 6) <= 15966]
    assert elim == list(range(59))

    # benchmark and counterexample families (direct enumeration)
    def fam_row(fam: list[int]) -> dict[str, object]:
        assert intersecting(fam)
        st = family_stats([x for x in fam if not any((y & x) == y and y != x for y in fam)])
        l5, v3 = loss(st, k, 5), base3 - loss(st, k, 3)
        return {
            "stats": st,
            "tau": cover_number(fam),
            "loss5": l5,
            "v3": v3,
            "survives_waveE_T": bool(l5 > 15802 or v3 < 5472),
            "survives_new_T": bool(l5 > 15966 or v3 < 5712),
        }

    maj = [z for z in SETS10[4] if (z & 0b11111).bit_count() >= 3]
    fano_lines = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]
    fano = [z for z in SETS10[4] if any((z & set_mask(*ln)) == set_mask(*ln) for ln in fano_lines)]
    tri = [z for z in SETS10[4] if (z & set_mask(1, 2, 3)).bit_count() >= 2]
    six = [set_mask(0, 1, j) for j in range(2, 8)]
    rows = {"maj_3_of_5": fam_row(maj), "fano_lift": fam_row(fano), "hilton_milner": fam_row(hm),
            "ge2_of_123": fam_row(tri), "six_triples_01j": fam_row(six)}
    assert (len(maj), len(fano), len(tri)) == (55, 49, 70)
    # Note (grouped vs individual loss convention): six_triples_01j has c3=6, f4=27, one=56,
    # giving grouped 5-adic loss 6*2016 + 27*468 - 56*120 = 18,012 (after summing all 2^27
    # optional free 4-supersets, yielding factor a_4^27 with v_5(a_4)=28), whereas an individual
    # ungrouped lower family with 27 blocked 6-sets and no a_4^27 credit has loss 18,768.
    assert [rows[x]["loss5"] for x in ("maj_3_of_5", "fano_lift", "hilton_milner", "ge2_of_123", "six_triples_01j")] == [12160, 9184, 22080, 19600, 18012]
    assert rows["ge2_of_123"]["tau"] == 2 and rows["ge2_of_123"]["stats"]["one"] == 126
    assert rows["six_triples_01j"]["stats"] == {"c2": 0, "c3": 6, "f3": 0, "c4": 0, "f4": 27, "one": 56}
    assert hm_st["one"] == 126
    # ge2_of_123 is not a subfamily of any Hilton-Milner family: >= 2 members avoid every center x
    assert all(sum(1 for z in tri if not (z >> xx) & 1) >= 2 for xx in range(N10))

    # Family-level dominance: survives(new T) implies survives(Wave E T), over all r2 sectors.
    # New-only survivor needs v3 in [5472, 5712) and loss5 <= 15802. With E := L5 - (15/2) V
    # (V = 6144 - v3) all E-coefficients are positive and the one_5 coefficient vanishes.
    # The 3,256 integer tuples scanned below form a bounded relaxation over all nonnegative
    # (c2, c3, f3, c4, f4) satisfying the linear energy bound E <= ebound and the necessary
    # Kruskal-Katona shadow inequalities (not every scanned tuple is realized by an actual
    # intersecting family on [10]; zero witnesses in the relaxation implies zero real counterexamples).
    keys = ("c2", "c3", "f3", "c4", "f4")
    ecoef = {x: Fraction(co5[x]) - Fraction(15, 2) * co3[x] for x in keys}
    assert Fraction(co5["one"]) - Fraction(15, 2) * co3["one"] == 0 and all(v > 0 for v in ecoef.values())
    ebound = Fraction(15802) - Fraction(15, 2) * 433
    caps = {x: int(ebound / ecoef[x]) + 1 for x in keys}
    witnesses = 0
    tuples_scanned = 0
    for c2 in range(caps["c2"] + 1):
        for c3 in range(caps["c3"] + 1):
            for f3 in range(caps["f3"] + 1):
                for c4 in range(caps["c4"] + 1):
                    for f4 in range(caps["f4"] + 1):
                        st = {"c2": c2, "c3": c3, "f3": f3, "c4": c4, "f4": f4}
                        if sum(ecoef[x] * st[x] for x in keys) > ebound:
                            break
                        # upper-shadow structure (KK on complements): f3 >= KK(c2, 8), f4 >= KK(c3 + f3, 7)
                        if f3 < kk_shadow(c2, 8) or f4 < kk_shadow(c3 + f3, 7):
                            continue
                        tuples_scanned += 1
                        u = c4 + f4
                        p3 = sum(co3[x] * st[x] for x in keys)
                        p5 = sum(co5[x] * st[x] for x in keys)
                        for one in range(kk_shadow(u, 6), 127):
                            vv, ll = p3 + co3["one"] * one, p5 + co5["one"] * one
                            if vv <= 432:
                                break
                            if vv <= 672 and ll <= 15802:
                                witnesses += 1
    assert witnesses == 0
    # strictness witness: a star sub-family surviving Wave E's T but vanishing under the new T
    star9 = sorted([z for z in SETS10[4] if (z >> 9) & 1], key=lambda z: tuple(reversed(to_bits([z])[0])))
    idx5 = {z: j for j, z in enumerate(SETS10[5])}
    up4 = {x: sum(1 << idx5[x | (1 << y)] for y in range(N10) if not (x >> y) & 1) for x in star9}
    strict = None
    hill = random.Random(59)
    for i in range(59, 85):
        lo_o = -(-(496 * i - 15966) // 120)
        hi_o = (496 * i - 15803) // 120
        if hi_o < lo_o:
            continue
        fam = list(star9[:i])
        rest = list(star9[i:])

        def shadow_of(ff: list[int]) -> int:
            acc = 0
            for x in ff:
                acc |= up4[x]
            return acc.bit_count()

        cur = shadow_of(fam)
        mid = (lo_o + hi_o) / 2
        for _ in range(4000):
            if lo_o <= cur <= hi_o or not rest:
                break
            a_i, b_i = hill.randrange(len(fam)), hill.randrange(len(rest))
            trial = fam[:a_i] + fam[a_i + 1:] + [rest[b_i]]
            new = shadow_of(trial)
            if abs(new - mid) <= abs(cur - mid):
                rest[b_i], fam = fam[a_i], trial
                cur = new
        one = cur
        l5 = 496 * i - 120 * one
        v3 = base3 - 32 * i + 16 * one
        if 15802 < l5 <= 15966 and v3 >= 5712:
            assert one == upper_shadow_count(fam, 5) and intersecting(fam) and len(set(fam)) == i
            st_w = family_stats(fam)
            assert loss(st_w, k, 5) == l5 and base3 - loss(st_w, k, 3) == v3
            strict = {"i": i, "one5": one, "loss5": l5, "v3": v3, "members": to_bits(fam)}
            break
    assert strict is not None

    return {
        "valuation_model_check": model,
        "tight_condition_sum_bound": f"{float(tight):.3e} < 1/2",
        "base_valuations": {"v5_W0": base5, "v3_W0": base3},
        "loss5_formula": "2016 c3 + 2010 f3 + 8128 c2 + 496 c4 + 468 f4 - 120 one_5 (r2=0: 2016 b3 + 468 b4 + 496 i - 120 one_5)",
        "v3_loss_formula": "128 c2 + 64 c3 + 60 f3 + 32 c4 + 24 f4 - 16 one_5",
        "M_prime_10_2": {
            "form": "3^256 * 5^32639 + 4 (never formed)",
            "log2_N_DLOG_1e6_interval": [f"{nlo / d6:.6f}", f"{nhi / d6:.6f}"],
            "bit_length": mp_bits,
            "dossier_text_claim_bits": 76191,
            "seat_A_claim_bits": 76192,
            "409_divides": True,
            "409_squared_divides": False,
            "coprime_to_3_5_t5": True,
            "verdict": "seat A CONFIRMED (76,192); dossier 76,191 is off by one",
        },
        "q_max_tight_10_2": {
            "log2_reporting": f"{qlog:.6f}",
            "bit_length": 407088,
            "floor_log2": 407087,
            "waveE_conservative_ceiling_convention_bits": waveE_qmax_conv,
            "note": "dossier's 407,090 is a rounded-up D_LOG ceiling; exact value is 2^407087.43",
        },
        "moduli_vs_common_exact_q_max": mod_rows,
        "F12": {
            "claim_5pow175324_below_waveE_q_max_tight": "REFUTED against the exact q_max_tight (5^175324 = 2^407089.72 > q_max = 2^407087.43); true only against the 407,090 ceiling",
            "claim_margin_about_2p5_bits_over_q_max_tight": "PARTIAL: Wave E T is +5.12 bits over the exact q_max_tight (+2.5 only vs the 407,090 ceiling)",
            "R21_modulus_valid_and_minimal_pure_5_power": True,
            "common_comparison_verdict": "CONFIRMED that a common q_max is needed",
        },
        "C3_new_modulus": {
            "lower_log2_DLOG_100000": f"{float(t_new_lo):.5f}",
            "exceeds_exact_q_max_tight": True,
            "hilton_milner_nonstar_bound": 75,
            "hm_family": {"size": 75, "tau": 2, "one5": hm_st["one"]},
            "min_nonstar_v3_b3_0": {"value": min_v3_nonstar, "argmin_i": argmin_v3},
            "star_ie_three_channel_survivors_Q_dQ_mult": three_survivors,
            "min_2dQ_minus_Q_over_all_Q_of_size_3": min_q3,
            "five_adic_cutoff": 15966,
            "b3_0_eliminated_i_le": max(elim),
            "star_ie_bounds_new": {"max_Q": ie_new[0], "max_dQ": ie_new[1]},
            "star_ie_bounds_waveE": {"max_Q": ie_old[0], "max_dQ": ie_old[1]},
            "family_level_dominance_all_r2_sectors": {
                "tuples_scanned": tuples_scanned,
                "new_only_survivors": witnesses,
                "strictness_witness": strict,
                "verdict": "survivors(new T) is a strict subset of survivors(Wave E T) at family level",
            },
            "further_sharpening": "e5 may be lowered to 171424 (cutoff 15968) at e3 = 5712; exact check",
            "verdict": "CONFIRMED",
        },
        "waveE_benchmarks_and_seat_A_counterexamples": rows,
        "old_residual_claim": "REFUTED: ge2_of_123 (tau=2, i=70, non-HM, loss 19600) and six_triples_01j (b3=6, loss 18012) survive both moduli",
        "waveE_cutoff_15802_losses_and_IE_19_26": "CONFIRMED",
    }


# ---------------------------------------------------------------------------
# C4: (12, 5) degree-four blueprint (conventions of prove_n12_k7_to_k10.py)
# ---------------------------------------------------------------------------


def k_j_bound(m: int, j: int) -> int:
    rem = m
    a2 = 0
    while math.comb(a2 + 1, 2) <= rem:
        a2 += 1
    rem -= math.comb(a2, 2)
    return math.comb(a2, j) + (math.comb(rem, j - 1) if rem >= j - 1 else 0)


def n12_tools(k: int):
    vpk = {m: block_pe(k, m) for m in range(2, 12)}
    pe_e = dict(vpk[11])
    pe_e[3] -= 1

    def min_vp_rm(r: int, m: int, p: int) -> int:
        t = 11 - r
        mr = t * (t - 1) // 2
        k3 = min(math.comb(t, 3), k_j_bound(m, 3))
        k4 = min(math.comb(t, 4), k_j_bound(m, 4))
        k5 = min(math.comb(t, 5), k_j_bound(m, 5))
        return (t * vpk[10].get(p, 0) + m * vpk[9].get(p, 0) + (55 - mr) * vpk[3].get(p, 0)
                + (165 - k3) * vpk[4].get(p, 0) + (330 - k4) * vpk[5].get(p, 0) + (462 - k5) * vpk[6].get(p, 0))

    def class_ub(r: int, m: int) -> int:
        t = 11 - r
        mr = t * (t - 1) // 2
        g = mr - m
        k3 = min(math.comb(t, 3), k_j_bound(m, 3))
        k4 = min(math.comb(t, 4), k_j_bound(m, 4))
        k5 = min(math.comb(t, 5), k_j_bound(m, 5))
        pe: dict[int, int] = {}
        for mm, cnt in ((10, t), (9, m), (2, r), (3, g + 55 - mr), (8, k3), (4, 165 - k3), (7, k4), (5, 330 - k4), (6, 462)):
            for p, e in vpk[mm].items():
                pe[p] = pe.get(p, 0) + cnt * e
        hi = pe_dlog(pe)[1]
        c_b = 12 * math.comb(11, r) * math.comb(mr, m)
        return -(-hi // D_LOG) + c_b.bit_length() + k3 + k4 + k5 + math.comb(t, 6) + 2

    def qmax_loose() -> int:
        e_lo = pe_dlog(pe_e)[0]
        pe_w0: dict[int, int] = {}
        for mm, cnt in ((10, 11), (9, 55), (8, 165), (7, 330), (6, 462)):
            for p, e in vpk[mm].items():
                pe_w0[p] = pe_w0.get(p, 0) + cnt * e
        return -(-(pe_dlog(pe_w0)[1] - e_lo) // D_LOG) + 2048

    return vpk, pe_e, min_vp_rm, class_ub, qmax_loose


def graph_counts_by_edges(t: int) -> list[int]:
    """Unlabeled graphs on t vertices by edge count (Burnside over S_t cycle types)."""
    total = [0] * (t * (t - 1) // 2 + 1)

    def parts(n: int, mx: int):
        if n == 0:
            yield []
            return
        for a in range(min(n, mx), 0, -1):
            for rest in parts(n - a, a):
                yield [a] + rest

    for lam in parts(t, t):
        mult = math.factorial(t)
        for c in set(lam):
            mm = lam.count(c)
            mult //= c**mm * math.factorial(mm)
        cyc: list[int] = []
        for i, x in enumerate(lam):
            cyc += [x] * ((x - 1) // 2)
            if x % 2 == 0:
                cyc.append(x // 2)
            for y in lam[i + 1:]:
                cyc += [x * y // math.gcd(x, y)] * math.gcd(x, y)
        poly = [1]
        for ln in cyc:
            new = poly + [0] * ln
            for d, cf in enumerate(poly):
                new[d + ln] += cf
            poly = new
        for d, cf in enumerate(poly):
            total[d] += mult * cf
    fact = math.factorial(t)
    assert all(x % fact == 0 for x in total)
    return [x // fact for x in total]


def classify_n12(k: int, t_hi: dict[int, int], t_lo: dict[int, int], r_range, jmax: int):
    vpk, pe_e, min_vp_rm, class_ub, _ = n12_tools(k)
    primes = tuple(sorted(t_hi))
    tl_bits = pe_dlog(t_lo)[0] // D_LOG
    big, small = [], []
    red: dict[int, list[tuple[int, int]]] = {j: [] for j in range(1, jmax + 1)}
    for r in r_range:
        t = 11 - r
        for m in range(t * (t - 1) // 2 + 1):
            for j in red:
                if not all(j * pe_e[p] + min_vp_rm(r, m, p) >= t_hi[p] for p in primes):
                    red[j].append((r, m))
            if all(min_vp_rm(r, m, p) >= t_hi[p] for p in primes):
                continue
            ub = class_ub(r, m)
            (big if ub > tl_bits - 15_000 else small).append((r, m, ub))
    return big, small, red


def section_n12_k5() -> dict[str, object]:
    # calibration of conventions on the certified k = 6 and k = 7 engines
    gc = {t: graph_counts_by_edges(t) for t in range(1, 12)}
    assert gc[8][:9] == [1, 1, 2, 5, 11, 24, 56, 115, 221] and sum(gc[4]) == 11
    t6 = {3: 48_300_000, 5: 1_047_000, 7: 13_504_000, 11: 13_902_000, 13: 3_493_000}
    t6l = {3: 48_299_000, 5: 1_046_800, 7: 13_503_500, 11: 13_901_500, 13: 3_492_800}
    big6, _, _ = classify_n12(6, t6, t6l, range(1, 12), 1)
    orb6 = sum(gc[11 - r][m] for r, m, _ in big6)
    assert [(r, m) for r, m, _ in big6] == [(1, m) for m in range(5, 9)] + [(2, m) for m in range(13, 18)] + [(3, m) for m in range(20, 27)]
    assert orb6 == 109_177
    t7 = {3: 47_000_000, 5: 2_229_000, 7: 13_504_000, 11: 13_450_000, 13: 3_409_000}
    t7l = {3: 46_998_000, 5: 2_228_500, 7: 13_503_000, 11: 13_449_000, 13: 3_408_500}
    big7, _, _ = classify_n12(7, t7, t7l, range(1, 12), 1)
    orb7 = sum(gc[11 - r][m] for r, m, _ in big7)
    assert len(big7) == 10 and orb7 == 32_627
    vp6, _, mvp6, _, _ = n12_tools(6)

    def e8_cap(mvp, vpk, tt: dict[int, int], r: int, m: int) -> dict[int, int]:
        out = {}
        for p, ep in tt.items():
            base = mvp(r, m, p)
            v8 = vpk[8].get(p, 0)
            out[p] = -1 if base >= ep else ((ep - 1 - base) // v8 if v8 else 10**12)
        return out

    caps6 = [max(e8_cap(mvp6, vp6, t6, 3, m).values()) for m in range(21, 29)]
    assert caps6 == [118, 98, 78, 58, 39, 19, -1, -1]

    # k = 5 proposal
    k = 5
    vpk, pe_e, min_vp_rm, class_ub, qmax_loose = n12_tools(k)
    assert 13 not in pe_e and set(pe_e) == {3, 5, 7, 11}
    e_hi = {3: 50_953_534, 5: 2_095_000, 7: 15_743_023, 11: 14_298_488}
    e_lo = {p: e - 200 for p, e in e_hi.items()}
    deg = {p: -(-e_hi[p] // pe_e[p]) for p in e_hi}
    deg_lo = {p: -(-e_lo[p] // pe_e[p]) for p in e_lo}
    assert deg == deg_lo == {3: 2, 5: 4, 7: 3, 11: 1}
    assert all(e_lo[p] <= e_hi[p] <= 4 * pe_e[p] for p in e_hi)
    qmax = qmax_loose()
    th_bits, tl_bits = pe_dlog(e_hi)[0] // D_LOG, pe_dlog(e_lo)[0] // D_LOG
    assert (qmax, th_bits, tl_bits) == (179_275_708, 179_284_529, 179_282_494)
    # matrix convention (audit_frontier_and_theorems.build_feasibility_matrix) for comparison
    pe_w0: dict[int, int] = {}
    for mm, cnt in ((10, 11), (9, 55), (8, 165), (7, 330), (6, 462)):
        for p, e in vpk[mm].items():
            pe_w0[p] = pe_w0.get(p, 0) + cnt * e
    qmax_matrix = -(-pe_dlog(pe_w0)[1] // D_LOG) + 462 + 1573 - pe_dlog(pe_e)[0] // D_LOG
    big, small, red = classify_n12(k, e_hi, e_lo, range(0, 12), 3)
    big_cls = [(r, m) for r, m, _ in big]
    exp_big = [(0, m) for m in range(5, 12)] + [(1, m) for m in range(13, 18)] + [(2, m) for m in range(19, 24)] + [(3, m) for m in range(25, 29)]
    assert big_cls == exp_big
    assert not any(c in red[1] for c in big_cls)
    red_counts = {j: len(v) for j, v in red.items()}
    assert red_counts == {1: 66, 2: 19, 3: 2}
    orbits = sum(gc[11 - r][m] for r, m in big_cls)
    orbit_rows = {f"r{r}": sum(gc[11 - rr][m] for rr, m in big_cls if rr == r) for r in range(4)}
    max_small = max(small, key=lambda x: x[2])
    n_classes = sum(math.comb(11 - r, 2) + 1 for r in range(12))
    s_small_ub = max_small[2] + (n_classes - 1).bit_length() + 9  # 8^3 * (#classes) * max
    caps5 = {m: e8_cap(min_vp_rm, vpk, e_hi, 3, m) for m in (25, 28)}
    caps5_lo = {m: e8_cap(min_vp_rm, vpk, e_lo, 3, m) for m in (25, 28)}
    assert max(caps5[28].values()) == 33 and max(caps5[25].values()) == 73

    # K_8 class: a selected 7-clique kills all C(7,3) = 35 triangles inside it (> 33)
    v8 = list(range(4, 12))
    v8m = set_mask(*v8)
    out123 = set_mask(1, 2, 3)

    def outer(c: int) -> int:
        return out123 | (v8m ^ c)

    def inner(c: int) -> int:
        return 1 | c

    tri8 = [set_mask(*c) for c in itertools.combinations(v8, 3)]
    y7_kills = [sum(1 for c in tri8 if not (inner(c) & outer(set_mask(*c7)))) for c7 in itertools.combinations(v8, 7)]
    assert y7_kills == [35] * 8

    # d3_7cnt == 35 warning: H = K_7 on W = {4..10} plus vertex 11 joined to D (|D| = 4)
    w = list(range(4, 11))
    rows = {"41_39": 0, "41_38": 0, "other": 0}
    z_counts = set()
    for tri_t in itertools.combinations(w, 3):
        tmask = set_mask(*tri_t)
        z = [out123 | (1 << 11) | set_mask(*e) for e in itertools.combinations(w, 2) if (set_mask(*e) & tmask) != set_mask(*e)]
        assert len(z) == 18 and all(o.bit_count() == 6 for o in z)
        tri_w = [set_mask(*c) for c in itertools.combinations(w, 3)]
        k4_w = [set_mask(*c) for c in itertools.combinations(w, 4)]
        kz3 = sum(1 for c in tri_w if any(not (inner(c) & o) for o in z))
        kz4 = sum(1 for c in k4_w if any(not (inner(c) & o) for o in z))
        z_counts.add((kz3, kz4))
        for dd in itertools.combinations(w, 4):
            dm = set_mask(*dd)
            ext = outer(dm | (1 << 11))
            assert ext.bit_count() == 6
            tri_h = tri_w + [(1 << 11) | set_mask(*c) for c in itertools.combinations(dd, 2)]
            k4_h = k4_w + [(1 << 11) | set_mask(*c) for c in itertools.combinations(dd, 3)]
            sel = z + [ext]
            d3 = sum(1 for c in tri_h if any(not (inner(c) & o) for o in sel))
            d4 = sum(1 for c in k4_h if any(not (inner(c) & o) for o in sel))
            if (d3, d4) == (41, 39):
                rows["41_39"] += 1
                assert dm == (set_mask(*w) ^ tmask)
            elif (d3, d4) == (41, 38):
                rows["41_38"] += 1
                assert dm != (set_mask(*w) ^ tmask)
            else:
                rows["other"] += 1
    assert z_counts == {(35, 34)} and rows == {"41_39": 35, "41_38": 1190, "other": 0}

    return {
        "conventions": (
            "Classes (r, m) exactly as min_vp_rm / class_ub / k_j_bound of prove_n12_k7_to_k10.py, with r extended "
            "to 0..11 (t = 11 - r, m = 0..C(t,2)); omitted iff min_vp_rm >= e_p for all p (higher modulus); BIG iff "
            "class_ub > floor-log2(lower modulus) - 15000; RED_j iff some p has j*v_p(E) + min_vp_rm < e_p "
            "(higher modulus); quotient ceiling ceil((W0_hi - E_lo)/D_LOG) + 2048; graph orbits = unlabeled graphs "
            "on t vertices with m edges; e_8 cap = max_p floor((e_p - 1 - min_vp_rm)/v_p(a_8))"
        ),
        "calibration": {
            "k6_big_orbits": orb6,
            "k7_big_classes": len(big7),
            "k7_big_orbits": orb7,
            "k6_single_K7_e8_caps_m21_to_28": caps6,
        },
        "v_p_E": pe_e,
        "local_degrees_hi_lo": [deg, deg_lo],
        "both_divide_E4": True,
        "quotient_ceiling_exponent": qmax,
        "quotient_ceiling_matrix_convention": qmax_matrix,
        "higher_modulus_lower_log2": th_bits,
        "lower_modulus_lower_log2": tl_bits,
        "q_side_margin_lower_modulus_bits": tl_bits - (qmax + 12),
        "big_classes": [list(c) for c in big_cls],
        "big_class_count": len(big_cls),
        "big_graph_orbits": orbits,
        "big_graph_orbits_by_r": orbit_rows,
        "red_counts_j1_j2_j3": [red_counts[1], red_counts[2], red_counts[3]],
        "red3_classes": [list(c) for c in red[3]],
        "max_small_class": {"r": max_small[0], "m": max_small[1], "class_ub": max_small[2],
                            "seat_A_claim": 179_077_764, "difference": max_small[2] - 179_077_764},
        "s_small_upper_bits_deg4": s_small_ub,
        "tail_margin_lower_modulus_bits": tl_bits - s_small_ub,
        "e8_caps_class_3_25_hi_lo": [caps5[25], caps5_lo[25]],
        "e8_caps_class_3_28_K8_hi_lo": [caps5[28], caps5_lo[28]],
        "K8_nonempty_Y7_forces_D3": 35,
        "d3_7cnt_warning": {
            "Z_alone_kills_triangles_4cliques": [35, 34],
            "configs_41_39": rows["41_39"],
            "configs_41_38": rows["41_38"],
            "41_39_iff_D_is_complement_of_excluded_triangle": True,
            "k6_cap_class_3_25": caps6[4],
            "k5_cap_class_3_25": max(caps5[25].values()),
            "verdict": "CONFIRMED (k = 6 cap 39 < 41 excludes; k = 5 cap 73 >= 41 admits)",
        },
        "status": "VERIFIED BLUEPRINT, NOT A CERTIFICATE (no residues computed)",
    }


# ---------------------------------------------------------------------------
# Seat B: R6 Moebius kernel correction, P2 down-set IE, P3 HM-type numbers
# ---------------------------------------------------------------------------


def r6_check(nn: int, r: int, s: int, pairs: bool, rng: random.Random) -> dict[str, object]:
    full = (1 << nn) - 1
    lows = masks(nn, r)
    highs = masks(nn, s)
    reps = [z for z in highs if z & 1] if pairs else []
    if pairs:
        assert 2 * s == nn
    w, a, b = (rng.randrange(2, 9) for _ in range(3))
    up = [sum(1 << j for j, z in enumerate(highs) if (x & z) == x) for x in lows]
    hcount = len(reps) if pairs else len(highs)
    dual_checked = 0

    def wt(fam_idx: tuple[int, ...]) -> int:
        if pairs:
            fam = [lows[i] for i in fam_idx]
            half = both = 0
            for z in reps:
                fz = all(z & x for x in fam)
                fc = all((full ^ z) & x for x in fam)
                assert fz or fc
                if fz and fc:
                    both += 1
                else:
                    half += 1
            return w ** len(fam_idx) * a**half * b**both
        sh = 0
        for i in fam_idx:
            sh |= up[i]
        return w ** len(fam_idx) * a ** sh.bit_count() * b ** (hcount - sh.bit_count())

    lhs = 0
    for v in range(nn):
        star = [i for i, x in enumerate(lows) if (x >> v) & 1]
        for size in range(1, len(star) + 1):
            for comb in itertools.combinations(star, size):
                ker = full
                for i in comb:
                    ker &= lows[i]
                if (ker & -ker).bit_length() - 1 == v:
                    lhs += wt(comb)
    rhs = 0
    for ks in range(1, r + 1):
        for kk in itertools.combinations(range(nn), ks):
            km = set_mask(*kk)
            lk = [i for i, x in enumerate(lows) if (x & km) == km]
            hk = [j for j, z in enumerate(highs) if (z & km) == km]
            outside = hcount - len(hk)
            inner_sum = 0
            for size in range(1, len(lk) + 1):
                for comb in itertools.combinations(lk, size):
                    sh = 0
                    for i in comb:
                        sh |= up[i]
                    inner_sum += w**size * a ** sh.bit_count() * b ** (len(hk) - sh.bit_count())
            if len(hk) <= 15:
                # Theorem 4A dual form of the same inner sum (minus the empty family term)
                dn = {j: sum(1 << t for t, i in enumerate(lk) if (lows[i] & highs[j]) == lows[i]) for j in hk}
                dual = 0
                for qsize in range(len(hk) + 1):
                    for qc in itertools.combinations(hk, qsize):
                        dsh = 0
                        for j in qc:
                            dsh |= dn[j]
                        dual += (b - a) ** qsize * a ** (len(hk) - qsize) * (1 + w) ** (len(lk) - dsh.bit_count())
                dual -= b ** len(hk)
                assert dual == inner_sum
                dual_checked += 1
            sign = 1 if ks % 2 else -1
            rhs += sign * b**outside * inner_sum
    assert lhs == rhs
    return {"ground": nn, "lower": r, "upper": s, "middle_pairs": pairs, "exact_match": True,
            "kernels_with_dual_form_checked": dual_checked}


def enum_intersecting(sets: list[int]) -> list[int]:
    n = len(sets)
    inter = [sum(1 << j for j in range(n) if sets[i] & sets[j]) for i in range(n)]
    out: list[int] = []

    def rec(start: int, mask: int, compat: int) -> None:
        out.append(mask)
        mm = compat >> start
        j = start
        while mm:
            if mm & 1:
                rec(j + 1, mask | (1 << j), compat & inter[j])
            mm >>= 1
            j += 1

    rec(0, 0, (1 << n) - 1)
    return out


def p2_check(nn: int, r: int, rng: random.Random) -> dict[str, object]:
    sets = masks(nn, r)
    highs = masks(nn, r + 1)
    up = [sum(1 << j for j, z in enumerate(highs) if (x & z) == x) for x in sets]
    w, a, b = (rng.randrange(2, 9) for _ in range(3))
    fams = enum_intersecting(sets)
    n = len(sets)
    inter = [sum(1 << j for j in range(n) if sets[i] & sets[j]) for i in range(n)]

    def wt(mask: int) -> int:
        sh = 0
        c = 0
        mm = mask
        while mm:
            low = mm & -mm
            sh |= up[low.bit_length() - 1]
            c += 1
            mm ^= low
        return w**c * a ** sh.bit_count() * b ** (len(highs) - sh.bit_count())

    lhs = sum(wt(f) for f in fams)
    facets = []
    for f in fams:
        compat = (1 << n) - 1
        mm = f
        while mm:
            low = mm & -mm
            compat &= inter[low.bit_length() - 1]
            mm ^= low
        if compat == f:
            facets.append(f)
    coef: dict[int, int] = {}
    for fm in facets:
        new = dict(coef)
        new[fm] = new.get(fm, 0) + 1
        for x, c in coef.items():
            y = x & fm
            new[y] = new.get(y, 0) - c
        coef = {x: c for x, c in new.items() if c}
    rhs = 0
    for x, c in coef.items():
        sub = x
        tot = 0
        while True:
            tot += wt(sub)
            if sub == 0:
                break
            sub = (sub - 1) & x
        rhs += c * tot
    assert lhs == rhs
    return {"ground": nn, "uniformity": r, "intersecting_families": len(fams), "maximal_families": len(facets), "exact_match": True}


def cross_intersecting_max(nn: int, kk: int) -> int:
    sets = masks(nn, kk)
    n = len(sets)
    disj = [sum(1 << j for j in range(n) if not (sets[i] & sets[j])) for i in range(n)]
    orr = [0] * (1 << n)
    best = 0
    full = (1 << n) - 1
    for mask in range(1, 1 << n):
        low = mask & -mask
        orr[mask] = orr[mask ^ low] | disj[low.bit_length() - 1]
        bmax = full & ~orr[mask]
        if bmax:
            best = max(best, mask.bit_count() + bmax.bit_count())
    return best


def section_seat_b(rng: random.Random) -> dict[str, object]:
    r6 = [r6_check(6, 2, 3, True, rng), r6_check(8, 2, 4, True, rng), r6_check(7, 2, 3, False, rng), r6_check(7, 3, 4, False, rng)]
    p2 = [p2_check(6, 2, rng), p2_check(6, 3, rng), p2_check(7, 2, rng)]
    # P3: cross-intersecting Hilton-Milner bound C(n,k) - C(n-k,k) + 1 (n >= 2k), brute force small cases
    cross = {}
    for nn, kk in ((5, 2), (6, 2), (6, 3)):
        got = cross_intersecting_max(nn, kk)
        assert got == math.comb(nn, kk) - math.comb(nn - kk, kk) + 1
        cross[f"n{nn}_k{kk}"] = got
    v47 = math.comb(8, 3) - math.comb(5, 3) + 1
    # extremal attainment on [8]: G_x = {X}, G_y = all 3-sets meeting X
    s83 = masks(8, 3)
    xx = s83[0]
    gy = [z for z in s83 if z & xx]
    assert v47 == 47 == 1 + len(gy)
    v75 = math.comb(9, 3) - math.comb(5, 3) + 1
    assert v75 == 75 == v47 + math.comb(8, 2)
    v70 = math.comb(9, 3) - math.comb(5, 3) - math.comb(4, 2) + 2
    assert v70 == 70
    # HM(7,3) = 13 by exhaustive enumeration of intersecting 3-families on [7] (non-trivial = empty kernel)
    s73 = masks(7, 3)
    hm73 = 0
    for f in enum_intersecting(s73):
        ker = (1 << 7) - 1
        mm = f
        cnt = 0
        while mm:
            low = mm & -mm
            ker &= s73[low.bit_length() - 1]
            cnt += 1
            mm ^= low
        if cnt and ker == 0:
            hm73 = max(hm73, cnt)
    assert hm73 == math.comb(6, 2) - math.comb(3, 2) + 1 == 13
    return {
        "R6_moebius_kernel_correction": {"checks": r6, "verdict": "CONFIRMED (identity exact; inner sums also equal the Theorem 4A dual form)"},
        "P2_downset_inclusion_exclusion": {"checks": p2, "verdict": "CONFIRMED"},
        "P3_hm_type_numbers": {
            "cross_intersecting_bound_8_3": v47,
            "cross_intersecting_bruteforce_small": cross,
            "tau2_total_47_plus_28": v75,
            "HM_10_4": v75,
            "HK_non_HM_nontrivial_bound_10_4": v70,
            "HK_bound_attained_by_ge2_of_123": True,
            "HM_7_3_exhaustive": hm73,
            "hypotheses": (
                "47: Hilton-Milner cross-intersecting theorem for nonempty cross-intersecting k-families, n >= 2k "
                "(n=8, k=3); 75: Hilton-Milner, n > 2k (n=10, k=4); 70: Han-Kohayakawa bound for non-trivial "
                "intersecting k-families not contained in a Hilton-Milner family, n >= 2k+1 (n=10, k=4); upper "
                "bounds are cited theorems, numbers/extremal attainment and small analogs verified here"
            ),
            "verdict": "CONFIRMED",
        },
    }


def _default_out() -> Path:
    return Path(os.environ.get("TEMP") or tempfile.gettempdir()) / "results_frontier_v2_sharpenings_replay.json"


def main(argv: list[str] | None = None) -> int:
    if not __debug__:
        raise RuntimeError("Optimized execution (python -O) is disabled for proof verification.")
    parser = argparse.ArgumentParser(description="Verify C2/C3/C4 frontier sharpenings.")
    parser.add_argument("--out", type=Path, default=_default_out(), help="Output JSON path (defaults to temp dir).")
    args = parser.parse_args(argv)
    _reject_locked_out(args.out)
    t0 = time.perf_counter()
    rng = random.Random(20261215)
    timings = {}
    t = time.perf_counter()
    kk_check = check_kk_against_colex()
    timings["kk"] = round(time.perf_counter() - t, 3)
    t = time.perf_counter()
    s1 = section_n10_k1(rng)
    timings["n10_k1"] = round(time.perf_counter() - t, 3)
    t = time.perf_counter()
    s2 = section_n10_k2(rng)
    timings["n10_k2"] = round(time.perf_counter() - t, 3)
    t = time.perf_counter()
    s3 = section_n12_k5()
    timings["n12_k5"] = round(time.perf_counter() - t, 3)
    t = time.perf_counter()
    s4 = section_seat_b(rng)
    timings["seat_b"] = round(time.perf_counter() - t, 3)
    payload = {
        "schema_version": "1.0",
        "scope": "independent verification of external-referee n=10 and (12,5) sharpening proposals",
        "non_materialization": {
            "rule": "no A(k,m) or A(k,m)/p with m >= 9 formed as an integer",
            "explicit_products_formed": len(FORMED_LOG),
            "forbidden_vectors_guarded": len(FORBIDDEN),
        },
        "kruskal_katona_cascade_check": kk_check,
        "verdicts": {
            "C2_10_1_every_split": "CONFIRMED",
            "B6_4B_bit_length_13060": "CONFIRMED",
            "F11_sunflower_15_and_min4_18": "CONFIRMED",
            "q_max_tight_10_1_bracket": "CONFIRMED",
            "C3_10_2_new_modulus": "CONFIRMED (plus family-level dominance over all r2 sectors; e5 can drop to 171424)",
            "C3_M_prime_10_2_bit_length_76192": "CONFIRMED",
            "C3_old_residual_counterexamples": "CONFIRMED",
            "F12_common_q_max": "PARTIAL (common q_max needed: yes; 5^175324 below exact q_max_tight: no)",
            "C4_12_5_blueprint": "CONFIRMED except max small-class exponent (179,077,972 vs claimed 179,077,764); blueprint only",
            "P4": "CONFIRMED",
            "R6": "CONFIRMED",
            "P2": "CONFIRMED",
            "P3": "CONFIRMED (numbers; upper bounds are cited theorems)",
        },
        "n10_k1": s1,
        "n10_k2": s2,
        "n12_k5_blueprint": s3,
        "seat_b": s4,
        "timings_sec": timings,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
    }
    out_path = args.out
    out_path.parent.mkdir(parents=True, exist_ok=True)
    txt = json.dumps(payload, indent=2, allow_nan=False) + "\n"
    out_path.write_bytes(txt.encode("utf-8"))
    print(f"[DONE] {out_path} ({len(txt)} bytes) in {payload['elapsed_sec']}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
