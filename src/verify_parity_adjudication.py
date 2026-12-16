#!/usr/bin/env python3
"""CAR-O03 Wave E v2: independent reproduction of external-referee findings (parity adjudication evidence).

Pure Python stdlib only. Strict non-materialization: no exact A(k, m) is formed for m >= 9; every
m >= 9 quantity is handled through prime-exponent dictionaries, integer D_LOG logarithm brackets, or
modular exponentiation pow(base, exp, mod).

Reproduces, with exact integer arithmetic:
  T1   Theorem 1 tail-clause counterexample and the corrected signed-sum criterion (randomized, scaled).
  T2   (11, 4): valuation tables, sector surpluses, local degrees, Burnside orbit counts, explicit class
       partition with B^j-annihilation / red-j table, K_8 e_7 caps, K_3 triangle bound, true margins.
  T3   (12, k): explicit class partitions for k = 6 and k = 7..11 (E-annihilation / red table), single-K_7
       e_8 caps at k = 6, certificate q_max ceilings vs matrix convention, true tail / q margins.
  FW   Folded prime-power channel sizes vs floor log2 A(k, 9) (isolated-block vs channel-size wording).
  DY   Distance of every archived 1024-bit R/T bracket from an integer.
  T5   Subgroup Completeness Theorem 5' (exhaustive small-ring tests) and both counterexamples.
  N10  (10, 1) arithmetic: t_5 factorization, one-line gcd proof, prime divisors and cofactor size.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import random
import sys
import tempfile
import time
from decimal import Decimal, localcontext
from functools import lru_cache
from pathlib import Path

sys.dont_write_bytecode = True

BASE_DIR = Path(__file__).resolve().parents[1]
DATA_DIR = BASE_DIR / "data"
OUT_PATH = DATA_DIR / "results_parity_adjudication_repro.json"
D_LOG = 100_000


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


def a_block_prime_powers(k: int, m: int) -> dict[int, int]:
    if m <= 1:
        return {3: 1} if (m == 1 and k >= 1) else {}
    pe: dict[int, int] = {}
    for b in range(1, min(k, m) + 1):
        exp = stirling2(m, b) << (m - b)
        val = 2 * b + 1
        d = 3
        while d * d <= val:
            if val % d == 0:
                cnt = 0
                while val % d == 0:
                    val //= d
                    cnt += 1
                pe[d] = pe.get(d, 0) + cnt * exp
            d += 2
        if val > 1:
            pe[val] = pe.get(val, 0) + exp
    return pe


@lru_cache(maxsize=None)
def int_log2_bounds(base: int, d_log: int = D_LOG) -> tuple[int, int]:
    bl = (base ** d_log).bit_length()
    return bl - 1, bl


def pe_dlog_interval(pe: dict[int, int], d_log: int = D_LOG) -> tuple[int, int]:
    lo = hi = 0
    for p, e in pe.items():
        if e:
            bl, bh = int_log2_bounds(p, d_log)
            lo += e * bl
            hi += e * bh
    return lo, hi


def pe_bits(pe: dict[int, int]) -> tuple[int, int]:
    lo, hi = pe_dlog_interval(pe)
    return lo // D_LOG, (hi + D_LOG - 1) // D_LOG


def pe_add(dst: dict[int, int], src: dict[int, int], mult: int) -> None:
    if mult <= 0:
        return
    for p, e in src.items():
        dst[p] = dst.get(p, 0) + mult * e


def k_j_bound(m: int, j: int) -> int:
    rem = m
    a2 = 0
    while math.comb(a2 + 1, 2) <= rem:
        a2 += 1
    rem -= math.comb(a2, 2)
    return math.comb(a2, j) + (math.comb(rem, j - 1) if rem >= j - 1 else 0)


def gen_int_partitions(n: int, max_part: int | None = None) -> list[list[int]]:
    if max_part is None:
        max_part = n
    if n == 0:
        return [[]]
    out: list[list[int]] = []
    for first in range(min(n, max_part), 0, -1):
        for rest in gen_int_partitions(n - first, first):
            out.append([first] + rest)
    return out


@lru_cache(maxsize=None)
def graph_orbits(nv: int, m: int) -> int:
    """Number of unlabeled graphs on nv vertices with m edges (Burnside over cycle types)."""
    if nv <= 1:
        return 1 if m == 0 else 0
    m_max = nv * (nv - 1) // 2
    if m < 0 or m > m_max:
        return 0
    total = 0
    for part in gen_int_partitions(nv):
        counts: dict[int, int] = {}
        for c in part:
            counts[c] = counts.get(c, 0) + 1
        stab = 1
        for c, k in counts.items():
            stab *= (c ** k) * math.factorial(k)
        cyc: list[int] = []
        for idx, c in enumerate(part):
            if c % 2 == 1:
                cyc.extend([c] * ((c - 1) // 2))
            else:
                cyc.append(c // 2)
                cyc.extend([c] * ((c - 2) // 2))
            for c2 in part[idx + 1:]:
                g = math.gcd(c, c2)
                cyc.extend([c * c2 // g] * g)
        poly = [0] * (m + 1)
        poly[0] = 1
        for w in cyc:
            for s in range(m, w - 1, -1):
                poly[s] += poly[s - w]
        total += (math.factorial(nv) // stab) * poly[m]
    assert total % math.factorial(nv) == 0
    return total // math.factorial(nv)


# ---------------------------------------------------------------------------
# T1. Theorem 1 tail clause
# ---------------------------------------------------------------------------


def theorem1_tail_clause() -> dict[str, object]:
    # Counterexample to the v1 clause "c^d q_max < 2^-1000 T and c^{d-1}|S_small| < 2^-1000 T".
    c, d = 1, 2
    big_b = 1 << 1002
    t_mod = big_b
    q = 3
    s_small = -3
    s_big = 3 * big_b + 6
    s_red1 = 0
    s_total = (c + big_b) * q
    assert s_total == s_big + s_small  # S_omitted = 0
    assert (big_b * (s_total - s_red1)) % t_mod == 0  # hypothesis (2), j = 1
    r_trunc = (c * s_big - big_b * s_red1) % t_mod
    assert r_trunc == 6 and (r_trunc - (c ** d * q - c ** (d - 1) * s_small)) % t_mod == 0
    eps_t = t_mod >> 1000  # 2^-1000 T = 4
    assert c ** d * q < eps_t and c ** (d - 1) * abs(s_small) < eps_t
    assert eps_t < r_trunc < t_mod - eps_t  # inside the claimed exclusion window, yet q is integral
    assert r_trunc < 2 * eps_t  # i.e. frac in (2^-1000, 2^-999), as both referees state

    # Corrected criterion c^d q_max + c^{d-1}|S_small| < eps T: randomized exact test with a scaled eps.
    rng = random.Random(20261215)
    trials = 0
    for _ in range(4000):
        dd = rng.randrange(2, 6)
        p = rng.choice((3, 5, 7, 11, 13))
        vb = rng.randrange(1, 6)
        e_t = rng.randrange(1, dd * vb + 1)
        tt = p ** e_t
        bb = (p ** vb) * rng.choice([u for u in range(1, 50) if u % p])
        cc = rng.choice([u for u in range(1, 40) if math.gcd(u, p) == 1])
        eps_shift = 3
        lim = tt >> eps_shift  # eps = 2^-3
        if lim < 4:
            continue
        qmax = max(1, (lim // 2) // (cc ** dd))
        if cc ** dd * qmax >= lim:
            continue
        smax = (lim - 1 - cc ** dd * qmax) // (cc ** (dd - 1))
        qq = rng.randrange(1, qmax + 1)
        ss = rng.randrange(-smax, smax + 1)
        if cc ** dd * qmax + cc ** (dd - 1) * abs(ss) >= lim:
            continue
        r = (cc ** dd * qq - cc ** (dd - 1) * ss) % tt
        # Full Theorem 1 instance: S = (c + B) q, S_red,j = S (hypothesis (2) exact), S_big = S - S_small.
        s_full = (cc + bb) * qq
        s_big_t = s_full - ss
        r_full = (cc ** (dd - 1) * s_big_t + sum((-1) ** j * cc ** (dd - 1 - j) * bb ** j * s_full for j in range(1, dd))) % tt
        assert (bb ** dd) % tt == 0 and r_full == r
        assert r * (1 << eps_shift) < tt or (tt - r) * (1 << eps_shift) < tt
        trials += 1
    return {
        "counterexample": {"c": c, "d": d, "B_eq_T": "2^1002", "q": q, "S_small": s_small, "S_big": "3B+6",
                           "R_trunc": r_trunc, "eps_T": eps_t, "inside_window": True, "frac_in_2m1000_2m999": True},
        "corrected_signed_sum_criterion_random_trials": trials,
    }


# ---------------------------------------------------------------------------
# T2. (11, 4)
# ---------------------------------------------------------------------------

N11_T2 = {3: 5_507_900, 5: 424_500, 7: 2_360_600}
N11_T1 = {3: 5_507_000, 5: 424_000, 7: 2_360_000}
N11_BIG = [(0, m) for m in range(10, 14)] + [(1, m) for m in range(16, 20)] + [(2, m) for m in range(21, 29)]


def n11_k4_reproduction() -> dict[str, object]:
    k = 4
    vp = {m: a_block_prime_powers(k, m) for m in range(2, 11)}
    pe_b = dict(vp[10])
    assert set(pe_b) == {3, 5, 7}
    table = {str(m): {str(p): vp[m][p] for p in (3, 5, 7)} for m in (7, 8, 9, 10)}
    assert [vp[m][3] for m in (7, 8, 9, 10)] == [5664, 54560, 497536, 4365952]
    assert [vp[m][5] for m in (7, 8, 9, 10)] == [2016, 8128, 32640, 130816]
    assert [vp[m][7] for m in (7, 8, 9, 10)] == [4816, 30912, 193600, 1194240]
    surplus = {}
    for name, f in (("10v9+14v8", lambda p: 10 * vp[9][p] + 14 * vp[8][p]),
                    ("9v9+20v8", lambda p: 9 * vp[9][p] + 20 * vp[8][p]),
                    ("vB+7v9+20v8", lambda p: pe_b[p] + 7 * vp[9][p] + 20 * vp[8][p])):
        surplus[name] = {str(p): f(p) - N11_T2[p] for p in (3, 5, 7)}
    assert surplus["10v9+14v8"] == {"3": 231300, "5": 15692, "7": 8168}
    assert surplus["9v9+20v8"] == {"3": 61124, "5": 31820, "7": 40}
    assert surplus["vB+7v9+20v8"] == {"3": 3432004, "5": 97356, "7": 807080}
    local_deg = {str(p): -(-N11_T2[p] // pe_b[p]) for p in (3, 5, 7)}
    assert local_deg == {"3": 2, "5": 4, "7": 2}
    assert all(N11_T1[p] <= N11_T2[p] <= int(local_deg[str(p)]) * pe_b[p] for p in (3, 5, 7))
    hm_11_3 = math.comb(10, 2) - math.comb(7, 2) + 1
    assert hm_11_3 == 25
    # Cross-intersecting nonempty 2-graph families on 9 points: |G_u| + |G_v| <= C(9,2) - C(7,2) + 1 = 16.
    assert math.comb(9, 2) - math.comb(7, 2) + 1 == 16

    orbit_counts = {
        "r0_m10_13": sum(graph_orbits(10, m) for m in range(10, 14)),
        "r1_m16_19": sum(graph_orbits(9, m) for m in range(16, 20)),
        "r2_m21_28": sum(graph_orbits(8, m) for m in range(21, 29)),
    }
    assert orbit_counts == {"r0_m10_13": 59963, "r1_m16_19": 126833, "r2_m21_28": 215}

    # Explicit class partition (same conservative valuation model as prove_n11_k4.py).
    def min_vp_safe(r: int, m: int, p: int) -> int:
        t = 10 - r
        mr = t * (t - 1) // 2
        k7 = min(math.comb(t, 7), k_j_bound(m, 7)) if r in (2, 3) else 0
        e8_min = max(0, m - k7)
        return t * vp[9].get(p, 0) + e8_min * vp[8].get(p, 0) + (45 - mr) * vp[3].get(p, 0)

    def class_ub(r: int, m: int) -> int:
        t = 10 - r
        mr = t * (t - 1) // 2
        k3 = min(math.comb(t, 3), k_j_bound(m, 3))
        k4 = min(math.comb(t, 4), k_j_bound(m, 4))
        k5 = min(math.comb(t, 5), k_j_bound(m, 5)) if r <= 5 else 0
        k6 = min(math.comb(t, 6), k_j_bound(m, 6)) if r <= 4 else 0
        k7 = min(math.comb(t, 7), k_j_bound(m, 7)) if r in (2, 3) else 0
        pe: dict[int, int] = {}
        for mm, cnt in ((9, t), (8, m), (7, k3), (6, k4), (5, 210), (4, 120), (3, 45 - m), (2, r)):
            pe_add(pe, vp[mm], cnt)
        _, hi = pe_dlog_interval(pe)
        c_b = 11 * math.comb(10, r) * math.comb(mr, m)
        return (hi + D_LOG - 1) // D_LOG + c_b.bit_length() + k3 + k4 + k5 + k6 + k7 + 4

    rows = []
    red = {1: [], 2: [], 3: []}
    max_small = (0, None)
    n_omit = n_small = 0
    big_set = set(N11_BIG)
    for r in range(0, 11):
        t = 10 - r
        mr = t * (t - 1) // 2
        m_hi = 13 if r == 0 else (19 if r == 1 else mr)
        for m in range(0, m_hi + 1):
            v = {p: min_vp_safe(r, m, p) for p in (3, 5, 7)}
            if all(v[p] >= N11_T2[p] for p in (3, 5, 7)):
                n_omit += 1
                rows.append({"class": [r, m], "kind": "omitted"})
                assert (r, m) not in big_set
                continue
            red_js = [j for j in (1, 2, 3) if not all(j * pe_b[p] + v[p] >= N11_T2[p] for p in (3, 5, 7))]
            for j in red_js:
                red[j].append([r, m])
            if (r, m) in big_set:
                assert not red_js, (r, m)
                rows.append({"class": [r, m], "kind": "big", "B_annihilates": True})
            else:
                n_small += 1
                ub = class_ub(r, m)
                rows.append({"class": [r, m], "kind": "small", "ub_bits": ub, "red_j": red_js})
                if ub > max_small[0]:
                    max_small = (ub, (r, m))
    assert [len(red[j]) for j in (1, 2, 3)] == [52, 12, 1] and red[3] == [[10, 0]]
    assert max_small == (16307723, (1, 15))
    # Red classes are nested: red_3 subset red_2 subset red_1, matching the Rust d_p truncation.
    assert all(c in red[1] for c in red[2]) and all(c in red[2] for c in red[3])
    w0 = {}
    for mm, cnt in ((9, 10), (8, 45), (7, 120), (6, 210)):
        pe_add(w0, vp[mm], cnt)
    b_lo, _ = pe_dlog_interval(pe_b)
    _, w0_hi = pe_dlog_interval(w0)
    qmax_loose = (w0_hi - b_lo + D_LOG - 1) // D_LOG + 1012
    t2_lo = pe_dlog_interval(N11_T2)[0] // D_LOG
    t1_lo = pe_dlog_interval(N11_T1)[0] // D_LOG
    tail = max_small[0] + 14 + 8
    margins = {
        "tail_T2": t2_lo - tail, "tail_T1": t1_lo - tail,
        "q_side_T2": t2_lo - (qmax_loose + 18), "q_side_T1": t1_lo - (qmax_loose + 18),
    }
    assert margins == {"tail_T2": 34741, "tail_T1": 30469, "q_side_T2": 81670, "q_side_T1": 77398}

    # K_8 class (r=2, m=28): e_7 survival caps for s = |Y_7| = 0..8 (as in max_e7_for_class_s).
    caps = []
    for s in range(9):
        t, m = 8, 28
        mr = 28
        k3 = min(math.comb(t, 3), k_j_bound(m, 3))
        k4 = min(math.comb(t, 4), k_j_bound(m, 4))
        best = -1
        for p in (3, 5, 7):
            base = t * vp[9][p] + (m - s) * vp[8][p] + (45 - mr) * vp[3][p] + (120 - k3) * vp[4][p] + (210 - k4) * vp[5][p]
            if base < N11_T2[p]:
                best = max(best, (N11_T2[p] - base - 1) // vp[7][p])
        caps.append(best)
    assert caps == [-1, 8, 17, 27, 37, 46, 56, 65, 75]

    # Triangle F_2 = K_3: exact normalized monomial 165 w2^3 a3^25 a4^92 a5^196 a6^14 a7^28 a8^20 a9^7.
    pe_tri: dict[int, int] = {}
    for mm, cnt in ((2, 3), (3, 25), (4, 92), (5, 196), (6, 14), (7, 28), (8, 20), (9, 7)):
        pe_add(pe_tri, vp[mm], cnt)
    tri_hi = pe_bits(pe_tri)[1] + (165).bit_length()
    assert tri_hi < 14_654_000
    # Class (8, 1) RED channel at p = 7 (folded size) used in section FW below.
    v7_81 = 2 * vp[9][7] + vp[8][7] + 44 * vp[3][7] + 120 * vp[4][7] + 210 * vp[5][7]
    return {
        "vp_table_k4": table,
        "sector_surplus_over_T2": surplus,
        "local_degrees_3_5_7": local_deg,
        "hilton_milner_11_3": hm_11_3,
        "orbit_counts": orbit_counts,
        "red_counts_j1_j2_j3": [len(red[j]) for j in (1, 2, 3)],
        "red_j3": red[3],
        "omitted_classes": n_omit,
        "small_classes": n_small,
        "big_classes": len(N11_BIG),
        "max_small_class": list(max_small[1]),
        "max_small_ub_bits": max_small[0],
        "q_max_loose_ub": qmax_loose,
        "true_margins_bits": margins,
        "k8_e7_caps_s0_to_s8": caps,
        "triangle_exact_monomial_ub_bits": tri_hi,
        "class_8_1_v7_base": v7_81,
        "partition_table": rows,
    }


# ---------------------------------------------------------------------------
# T3. (12, k)
# ---------------------------------------------------------------------------

N12_K6_TS = {3: 48_300_000, 5: 1_047_000, 7: 13_504_000, 11: 13_902_000, 13: 3_493_000}
N12_K6_TP = {3: 48_299_000, 5: 1_046_800, 7: 13_503_500, 11: 13_901_500, 13: 3_492_800}
N12_K7_TS = {3: 47_000_000, 5: 2_229_000, 7: 13_504_000, 11: 13_450_000, 13: 3_409_000}
N12_K7_TP = {3: 46_998_000, 5: 2_228_500, 7: 13_503_000, 11: 13_449_000, 13: 3_408_500}
N12_BIG_K6 = [(1, m) for m in range(5, 9)] + [(2, m) for m in range(13, 18)] + [(3, m) for m in range(20, 27)]
N12_BIG_K7 = [(1, m) for m in range(4, 7)] + [(2, m) for m in range(12, 15)] + [(3, m) for m in range(19, 23)]


def n12_partition(k: int, ts: dict[int, int], tp: dict[int, int], big: list[tuple[int, int]]) -> dict[str, object]:
    primes = (3, 5, 7, 11, 13)
    vp = {m: a_block_prime_powers(k, m) for m in range(2, 12)}
    pe_e = dict(vp[11])
    pe_e[3] -= 1

    def min_vp(r: int, m: int, p: int) -> int:
        t = 11 - r
        mr = t * (t - 1) // 2
        k3 = min(math.comb(t, 3), k_j_bound(m, 3))
        k4 = min(math.comb(t, 4), k_j_bound(m, 4))
        k5 = min(math.comb(t, 5), k_j_bound(m, 5))
        return (t * vp[10].get(p, 0) + m * vp[9].get(p, 0) + (55 - mr) * vp[3].get(p, 0)
                + (165 - k3) * vp[4].get(p, 0) + (330 - k4) * vp[5].get(p, 0) + (462 - k5) * vp[6].get(p, 0))

    def class_ub(r: int, m: int) -> int:
        t = 11 - r
        mr = t * (t - 1) // 2
        g = mr - m
        k3 = min(math.comb(t, 3), k_j_bound(m, 3))
        k4 = min(math.comb(t, 4), k_j_bound(m, 4))
        k5 = min(math.comb(t, 5), k_j_bound(m, 5))
        pe: dict[int, int] = {}
        for mm, cnt in ((10, t), (9, m), (2, r), (3, g + 55 - mr), (8, k3), (4, 165 - k3), (7, k4), (5, 330 - k4), (6, 462)):
            pe_add(pe, vp[mm], cnt)
        _, hi = pe_dlog_interval(pe)
        c_b = 12 * math.comb(11, r) * math.comb(mr, m)
        return (hi + D_LOG - 1) // D_LOG + c_b.bit_length() + k3 + k4 + k5 + math.comb(t, 6) + 2

    big_set = set(big)
    n_omit = n_small = 0
    red: list[list[int]] = []
    max_small = (0, None)
    small_ub: dict[str, int] = {}
    for r in range(1, 12):
        t = 11 - r
        mr = t * (t - 1) // 2
        for m in range(mr + 1):
            v = {p: min_vp(r, m, p) for p in primes}
            if all(v[p] >= ts[p] for p in primes):
                n_omit += 1
                assert (r, m) not in big_set
                continue
            is_red = not all(pe_e[p] + v[p] >= ts[p] for p in primes)
            if is_red:
                red.append([r, m])
            if (r, m) in big_set:
                assert not is_red
                continue
            n_small += 1
            ub = class_ub(r, m)
            small_ub[f"{r},{m}"] = ub
            if ub > max_small[0]:
                max_small = (ub, (r, m))
    w0: dict[int, int] = {}
    for mm, cnt in ((10, 11), (9, 55), (8, 165), (7, 330), (6, 462)):
        pe_add(w0, vp[mm], cnt)
    e_lo, _ = pe_dlog_interval(pe_e)
    _, w0_hi = pe_dlog_interval(w0)
    qmax_cert = (w0_hi - e_lo + D_LOG - 1) // D_LOG + 2048
    ts_lo = pe_dlog_interval(ts)[0] // D_LOG
    tp_lo = pe_dlog_interval(tp)[0] // D_LOG
    tail = max_small[0] + 11
    for p in primes:
        assert tp[p] <= ts[p] <= 2 * pe_e[p]
    local_deg = {str(p): -(-ts[p] // pe_e[p]) for p in primes}
    return {
        "k": k,
        "big_classes": len(big),
        "omitted_classes": n_omit,
        "small_classes": n_small,
        "red_classes": red,
        "max_small_class": list(max_small[1]),
        "max_small_ub_bits": max_small[0],
        "s_small_ub_bits": tail,
        "q_max_certificate_ub": qmax_cert,
        "t_star_lo_bits": ts_lo,
        "t_prime_lo_bits": tp_lo,
        "margins_bits": {
            "q_side_T_star": ts_lo - (qmax_cert + 6), "q_side_T_prime": tp_lo - (qmax_cert + 6),
            "tail_T_star": ts_lo - tail, "tail_T_prime": tp_lo - tail,
        },
        "local_degrees": local_deg,
    }


def n12_reproduction() -> dict[str, object]:
    out: dict[str, object] = {}
    k6 = n12_partition(6, N12_K6_TS, N12_K6_TP, N12_BIG_K6)
    assert (k6["omitted_classes"], k6["small_classes"], len(k6["red_classes"])) == (58, 102, 14)
    assert k6["s_small_ub_bits"] == 177180255 and k6["max_small_class"] == [3, 19]
    assert k6["q_max_certificate_ub"] == 177899535
    out["k6"] = k6
    orbit_k6 = (sum(graph_orbits(10, m) for m in range(5, 9)), sum(graph_orbits(9, m) for m in range(13, 18)),
                sum(graph_orbits(8, 28 - m) for m in range(20, 27)))
    assert orbit_k6 == (685, 108058, 434)
    out["k6_big_orbits"] = list(orbit_k6)
    # Single-K_7 e_8 caps at k = 6 (max_e8_for_n12_class, r = 3, m = 21..28).
    vp6 = {m: a_block_prime_powers(6, m) for m in range(2, 12)}
    caps = []
    for m in range(21, 29):
        t, mr = 8, 28
        k3 = min(math.comb(t, 3), k_j_bound(m, 3))
        k4 = min(math.comb(t, 4), k_j_bound(m, 4))
        k5 = min(math.comb(t, 5), k_j_bound(m, 5))
        best = -1
        for p, ep in N12_K6_TS.items():
            base = (t * vp6[10].get(p, 0) + m * vp6[9].get(p, 0) + (55 - mr) * vp6[3].get(p, 0)
                    + (165 - k3) * vp6[4].get(p, 0) + (330 - k4) * vp6[5].get(p, 0) + (462 - k5) * vp6[6].get(p, 0))
            if base < ep:
                best = max(best, (ep - base - 1) // vp6[8][p])
        caps.append(best)
    assert caps == [118, 98, 78, 58, 39, 19, -1, -1]
    out["k6_single_K7_e8_caps_m21_to_m28"] = caps
    arch = json.loads((DATA_DIR / "results_n12_k7_to_k10.json").read_text(encoding="utf-8"))["verified_by_k"]
    for k in (7, 8, 9, 10, 11):
        rec = n12_partition(k, N12_K7_TS, N12_K7_TP, N12_BIG_K7)
        assert (rec["omitted_classes"], rec["small_classes"], len(rec["red_classes"])) == (67, 99, 14)
        g = arch[str(k)]["gate1a"]
        assert rec["s_small_ub_bits"] == g["s_small_upper_bits"] and rec["max_small_class"] == g["max_small_class"]
        assert rec["q_max_certificate_ub"] == g["q_max_loose_upper_bits"]
        out[f"k{k}"] = rec
    orbit_k7 = (sum(graph_orbits(10, m) for m in range(4, 7)), sum(graph_orbits(9, m) for m in range(12, 15)),
                sum(graph_orbits(8, 28 - m) for m in range(19, 23)))
    assert orbit_k7 == (103, 31730, 794)
    out["k7_to_k11_big_orbits"] = list(orbit_k7)
    out["certificate_q_max_k7_to_k10"] = [out[f"k{k}"]["q_max_certificate_ub"] for k in (7, 8, 9, 10)]
    assert out["certificate_q_max_k7_to_k10"] == [176355775, 176119050, 176103864, 176103429]
    return out


# ---------------------------------------------------------------------------
# FW. Folded channel size vs floor log2 A(k, 9)
# ---------------------------------------------------------------------------


def _exact_log2_floor(pe: dict[int, int]) -> int:
    """Certify exact floor(log2 prod p^e) via 80-digit Decimal with matching outward floors."""
    with localcontext() as ctx:
        ctx.prec = 80
        ln2 = Decimal(2).ln()
        val = sum((Decimal(e) * Decimal(p).ln() for p, e in pe.items() if e), Decimal(0)) / ln2
        tol = Decimal("1e-40")
        lo_i = int((val - tol).to_integral_value(rounding="ROUND_FLOOR"))
        hi_i = int((val + tol).to_integral_value(rounding="ROUND_FLOOR"))
    if lo_i != hi_i:
        raise ValueError(f"Mismatched exact-floor bracket [{lo_i}, {hi_i}] for {pe}")
    return lo_i


def folded_channel_sizes(n11: dict[str, object]) -> dict[str, object]:
    vp4 = {m: a_block_prime_powers(4, m) for m in range(2, 11)}
    e_red_7 = N11_T2[7] - vp4[10][7]  # T_red for B^1 in the 7-channel
    loc_81 = e_red_7 - int(n11["class_8_1_v7_base"])
    assert loc_81 == 725_764
    b7_lo, b7_hi = int_log2_bounds(7)
    bits_81_lo = (loc_81 * b7_lo) // D_LOG
    bits_81 = (loc_81 * b7_hi + D_LOG - 1) // D_LOG
    a9_k4_dlo, a9_k4_dhi = pe_dlog_interval(vp4[9])
    # Conservative D_LOG = 10^5 lower bound (NOT the exact floor 1,407,867); emitted key name
    # `floor_log2_A_4_9` is preserved for schema/digest compatibility with the frozen JSON.
    a9_floor_k4_lb = a9_k4_dlo // D_LOG
    a9_k4_ub = (a9_k4_dhi + D_LOG - 1) // D_LOG
    assert a9_floor_k4_lb == 1_407_865 and bits_81_lo > a9_k4_ub  # rigorous lower-vs-upper check
    assert _exact_log2_floor(vp4[9]) == 1_407_867 and _exact_log2_floor({7: loc_81}) == 2_037_477

    vp6 = {m: a_block_prime_powers(6, m) for m in range(2, 12)}
    t, m, r = 8, 20, 3
    mr = 28
    k3 = min(math.comb(t, 3), k_j_bound(m, 3))
    k4 = min(math.comb(t, 4), k_j_bound(m, 4))
    k5 = min(math.comb(t, 5), k_j_bound(m, 5))
    base3 = (t * vp6[10][3] + m * vp6[9][3] + (55 - mr) * vp6[3][3] + (165 - k3) * vp6[4][3]
             + (330 - k4) * vp6[5][3] + (462 - k5) * vp6[6][3])
    loc_320 = N12_K6_TS[3] - base3
    assert loc_320 == 3_154_174 and r == 3
    b3_lo, b3_hi = int_log2_bounds(3)
    bits_320_lo = (loc_320 * b3_lo) // D_LOG
    bits_320 = (loc_320 * b3_hi + D_LOG - 1) // D_LOG
    a9_k6_dlo, a9_k6_dhi = pe_dlog_interval(vp6[9])
    # Conservative D_LOG = 10^5 lower bound (NOT the exact floor 1,870,942); emitted key name
    # `floor_log2_A_6_9` is preserved for schema/digest compatibility with the frozen JSON.
    a9_floor_k6_lb = a9_k6_dlo // D_LOG
    a9_k6_ub = (a9_k6_dhi + D_LOG - 1) // D_LOG
    assert a9_floor_k6_lb == 1_870_939 and bits_320_lo > a9_k6_ub  # rigorous lower-vs-upper check
    assert _exact_log2_floor(vp6[9]) == 1_870_942 and _exact_log2_floor({3: loc_320}) == 4_999_247
    return {
        "n11_k4_class_8_1_p7_local_exponent": loc_81, "n11_k4_class_8_1_p7_bits_ub": bits_81,
        "floor_log2_A_4_9": a9_floor_k4_lb,
        "n12_k6_class_3_20_p3_local_exponent": loc_320, "n12_k6_class_3_20_p3_bits_ub": bits_320,
        "floor_log2_A_6_9": a9_floor_k6_lb,
        "verdict": "channel modulus exceeds floor log2 A(k,9); isolated-block non-materialization holds, "
                   "the v1 channel-size sentence is withdrawn",
    }


# ---------------------------------------------------------------------------
# DY. Dyadic bracket distances
# ---------------------------------------------------------------------------


def dyadic_distances() -> dict[str, object]:
    scale = 1 << 1024
    recs = []
    d4 = json.loads((DATA_DIR / "results_n11_k4.json").read_text(encoding="utf-8"))
    d6 = json.loads((DATA_DIR / "results_n12_k6.json").read_text(encoding="utf-8"))
    d7 = json.loads((DATA_DIR / "results_n12_k7_to_k10.json").read_text(encoding="utf-8"))["verified_by_k"]
    items = [("(11,4) T2", d4["T2"]), ("(11,4) T1", d4["T1"]), ("(12,6) T*", d6["T_star"]), ("(12,6) T*'", d6["T_prime"])]
    for k in (7, 8, 9, 10, 11):
        items += [(f"(12,{k}) T*", d7[str(k)]["T_star"]), (f"(12,{k}) T*'", d7[str(k)]["T_prime"])]
    worst = 0
    for label, rec in items:
        lo = int(rec["frac_r_lo_hex"], 16)
        hi = int(rec["frac_r_hi_hex"], 16)
        assert 0 < lo <= hi < scale and hi - lo <= 16
        dist = min(lo, scale - hi)
        bits = 1024 - (dist.bit_length() - 1)  # distance >= 2^-bits
        worst = max(worst, bits)
        recs.append({"label": label, "distance_ge_2_pow_minus": bits, "q0_mod_1e9p7": rec["q0_trunc_mod_1e9p7"]})
    assert len(recs) == 14 and worst <= 8
    return {"brackets": recs, "max_bits_all_distances_ge_2_pow_minus": worst}


# ---------------------------------------------------------------------------
# T5. Subgroup completeness
# ---------------------------------------------------------------------------


def mat_mul(a: list[list[int]], b: list[list[int]], q: int) -> list[list[int]]:
    n = len(a)
    return [[sum(a[i][t] * b[t][j] for t in range(n)) % q for j in range(n)] for i in range(n)]


def mat_vec(a: list[list[int]], v: list[int], q: int) -> list[int]:
    return [sum(a[i][j] * v[j] for j in range(len(v))) % q for i in range(len(v))]


def span_closure(gens: list[list[int]], q: int, n: int) -> set[tuple[int, ...]]:
    span = {tuple([0] * n)}
    frontier = list(span)
    while frontier:
        nxt = []
        for v in frontier:
            for g in gens:
                w = tuple((v[i] + g[i]) % q for i in range(n))
                if w not in span:
                    span.add(w)
                    nxt.append(w)
        frontier = nxt
    return span


def theorem5_prime() -> dict[str, object]:
    # Seat A counterexample (no invariance): F_5 rotation.
    q = 5
    s = [[0, q - 1], [1, 0]]
    lv = [2, 2]
    eye = [[1, 0], [0, 1]]
    s2 = mat_mul(s, s, q)
    s3 = mat_mul(s2, s, q)
    assert mat_mul(s3, s, q) == eye
    d1 = [(x - y) % q for x, y in zip(mat_vec(s, lv, q), lv)]
    d3 = [(x - y) % q for x, y in zip(mat_vec(s3, lv, q), lv)]
    assert d1 == [1, 0] and d3 == [0, 1]  # (S-I)L = e1 in W, (S^3-I)L = e2 not in W = span{e1}; S e1 = e2 not in W
    # Seat B counterexample (gcd hypothesis): N = 3 cyclic shift on F_p^3, m = 3, W = span{1}.
    p = 7
    sh = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]
    l3 = [1, 0, 0]
    w_ones = span_closure([[1, 1, 1]], p, 3)
    dsh = tuple((x - y) % p for x, y in zip(mat_vec(sh, l3, p), l3))
    assert dsh not in w_ones  # (S - I)L not in W while (S^3 - I)L = 0 in W
    # Exhaustive / randomized tests of Theorem 5': G_L = {g in <S> : (g - I)L in W} is a subgroup for every
    # S-invariant submodule W, so membership of S^t depends only on <S^t> = <S^gcd(t, N)>.
    rng = random.Random(55)
    tests = 0
    for q, n in ((4, 2), (8, 2), (9, 2), (5, 3), (2, 4), (16, 2), (3, 3)):
        for _ in range(40):
            while True:
                smat = [[rng.randrange(q) for _ in range(n)] for _ in range(n)]
                pw = [[int(i == j) for j in range(n)] for i in range(n)]
                order = 0
                for e in range(1, 400):
                    pw = mat_mul(pw, smat, q)
                    if pw == [[int(i == j) for j in range(n)] for i in range(n)]:
                        order = e
                        break
                if order:
                    break
            powers = [[[int(i == j) for j in range(n)] for i in range(n)]]
            for _ in range(order):
                powers.append(mat_mul(powers[-1], smat, q))
            v0 = [rng.randrange(q) for _ in range(n)]
            gens = []
            v = v0
            for _ in range(order):
                gens.append(v)
                v = mat_vec(smat, v, q)
            wsub = span_closure(gens[: rng.randrange(0, len(gens) + 1)], q, n)
            # make W S-invariant by closing under S
            changed = True
            while changed:
                changed = False
                extra = [list(mat_vec(smat, list(x), q)) for x in wsub]
                new = span_closure([list(x) for x in wsub] + extra, q, n)
                if len(new) != len(wsub):
                    wsub, changed = new, True
            lvec = [rng.randrange(q) for _ in range(n)]
            member = []
            for tt in range(order):
                dv = tuple((x - y) % q for x, y in zip(mat_vec(powers[tt], lvec, q), lvec))
                member.append(dv in wsub)
            assert member[0]
            for a in range(order):
                for b in range(order):
                    if member[a] and member[b]:
                        assert member[(a + b) % order]
            for tt in range(order):
                assert member[tt] == member[math.gcd(tt, order) % order]
            tests += 1
    return {"seatA_F5_rotation_counterexample": True, "seatB_N3_shift_counterexample": True,
            "subgroup_theorem_random_tests": tests}


# ---------------------------------------------------------------------------
# N10. (10, 1) arithmetic
# ---------------------------------------------------------------------------


def n10_arithmetic() -> dict[str, object]:
    t5 = 2 * 3 ** 16 - 1
    assert t5 == 86_093_441 == 7 * 7 * 191 * 9199
    for pr in (191, 9199):
        assert all(pr % d for d in range(2, math.isqrt(pr) + 1))
    # One-line gcd proof: mod any d | t5, 3^16 = 2^-1, so 2^16 (3^256 + 20) = 1 + 20 * 2^16 = 1,310,721.
    assert 1 + 20 * 2 ** 16 == 1_310_721 and math.gcd(1_310_721, t5) == 1
    assert (pow(2, 16, t5) * (pow(3, 256, t5) + 20) - 1_310_721) % t5 == 0
    primes = (47, 109, 163, 409)
    for pr in primes:
        assert (pow(3, 256, pr) + 20) % pr == 0 and (pow(3, 256, pr * pr) + 20) % (pr * pr) != 0
    # Bit sizes via integer logarithm brackets only (3^256 = A(1, 9) is never formed).
    l3_lo, l3_hi = int_log2_bounds(3)
    m_lo = 256 * l3_lo  # log2 M'(10,1) in [256 log2 3, 256 log2 3 + 20/3^256 / ln 2]
    m_hi = 256 * l3_hi + 1
    assert m_lo // D_LOG == 405 and m_hi // D_LOG == 405  # 406-bit integer
    prod = math.prod(primes)
    pl_lo, pl_hi = (prod ** D_LOG).bit_length() - 1, (prod ** D_LOG).bit_length()
    cof_lo2, cof_hi2 = m_lo - pl_hi, m_hi - pl_lo
    assert cof_lo2 // D_LOG == cof_hi2 // D_LOG == 377  # cofactor has 378 bits
    return {"t5": t5, "t5_factorization": "7^2 * 191 * 9199", "gcd_witness": 1_310_721,
            "simple_prime_divisors": list(primes), "M_prime_10_1_bits": 406, "cofactor_bits": 378}


def _default_out() -> Path:
    return Path(os.environ.get("TEMP") or tempfile.gettempdir()) / "results_parity_adjudication_repro_replay.json"


def main(argv: list[str] | None = None) -> int:
    if not __debug__:
        raise RuntimeError("Optimized execution (python -O) is disabled for proof verification.")
    parser = argparse.ArgumentParser(description="Reproduce parity adjudication evidence for CAR-O03.")
    parser.add_argument("--out", type=Path, default=_default_out(), help="Output JSON path (defaults to temp dir).")
    args = parser.parse_args(argv)
    _reject_locked_out(args.out)
    t0 = time.perf_counter()
    payload: dict[str, object] = {"schema_version": "2.0", "non_materialization_compliant": True}
    payload["theorem1_tail_clause"] = theorem1_tail_clause()
    print("[T1 PASS] Theorem 1 counterexample + corrected criterion", flush=True)
    n11 = n11_k4_reproduction()
    payload["n11_k4"] = n11
    print("[T2 PASS] (11,4) tables, partition (52/12/1 red), margins 34,741/30,469/77,398", flush=True)
    payload["n12"] = n12_reproduction()
    print("[T3 PASS] (12,6) 16/58/102/14 and (12,7..11) 10/67/99/14 partitions; archived tails reproduced", flush=True)
    payload["folded_channel_sizes"] = folded_channel_sizes(n11)
    print("[FW PASS] 7^725764 and 3^3154174 folded channels reproduced", flush=True)
    payload["dyadic_distances"] = dyadic_distances()
    print("[DY PASS] all 14 brackets at distance >= 2^-8 from an integer", flush=True)
    payload["theorem5_prime"] = theorem5_prime()
    print("[T5 PASS] Subgroup Completeness Theorem tests + counterexamples", flush=True)
    payload["n10_k1_arithmetic"] = n10_arithmetic()
    print("[N10 PASS] t_5, gcd witness 1,310,721, primes 47/109/163/409, 406/378 bits", flush=True)
    payload["elapsed_sec"] = round(time.perf_counter() - t0, 3)
    out_path = args.out
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes((json.dumps(payload, indent=1, allow_nan=False) + "\n").encode("utf-8"))
    print(f"[DONE] {out_path} in {payload['elapsed_sec']}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
