"""Independent verification of the p = 17 exceptional cyclic-orbit theorem.

CAR-O03 extension, candidate "Theorem 6".  Pure standard library.  Run with

    python -B -X utf8 verify_p17_exceptional_orbits.py

and the script writes to the system temp directory by default (pass ``--out`` to override;
the frozen release artifact lives at ``../data/results_p17_exceptional_orbits.json``).

Notation (Release 21, paper sections 02 and 04):
  A(k,m) = prod_{b=1}^{min(k,m)} (2b+1)^(S(m,b) 2^(m-b)),  a_m = A(k,m),  w_m = a_m - 1,
  e = a_{n-1},  M(n,k) = e + 2n,  M'(n,k) = M / gcd(e, n),
  d_inact(n,k) = sum over intersecting families F of subsets X of [n] with
                 2 <= |X| <= n-2 of prod_{X in F} w_{|X|},
  d_act(n,k) = prod_{m=2}^{n-2} a_m^C(n-1,m-1),  Delta = d_inact - d_act,
  D_n(k) is an integer iff M' divides Delta.

Claim under test: for k in {2,3} and n = 8 + 17t (t >= 1), 17 | M'(n,k) and
  Delta(8+17t, k) = alpha_k(t) + 48 t w_5  (mod 17),
with alpha_k(t) the trace formula of Release 21 (section 04) at c = 8, N = 17t.

Exact integers A(k,m) are formed only for m <= 8; every larger index is handled
through exponents reduced modulo ord_17(2b+1) = 16.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import os
import random
import sys
import tempfile
import time
from collections import defaultdict

sys.dont_write_bytecode = True
sys.setrecursionlimit(20000)
sys.set_int_max_str_digits(0)

P = 17
C_FIX = 8
H_CLAIM = 5
HERE = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.path.normpath(os.path.join(HERE, "..", "data"))
OUT_JSON = os.path.normpath(os.path.join(DATA_DIR, "results_p17_exceptional_orbits.json"))


def _require(cond: object, msg: str = "Verification check failed") -> None:
    """Enforce an invariant unconditionally (never stripped under python -O)."""
    if not cond:
        raise AssertionError(msg)


def _reject_locked_out(out_path: str) -> None:
    """Refuse to overwrite locked data/results_*.json or data_manifest_sha256.json."""
    if not os.path.isdir(DATA_DIR):
        return
    locked = [
        os.path.join(DATA_DIR, fn)
        for fn in os.listdir(DATA_DIR)
        if (fn.startswith("results_") and fn.endswith(".json")) or fn == "data_manifest_sha256.json"
    ]
    abs_out = os.path.abspath(out_path)
    if os.path.exists(abs_out):
        for lp in locked:
            if os.path.exists(lp) and os.path.samefile(abs_out, lp):
                raise RuntimeError(f"Refusing to overwrite locked release artifact: {lp}")
    real_out = os.path.realpath(abs_out)
    for lp in locked:
        if real_out == os.path.realpath(lp):
            raise RuntimeError(f"Refusing to overwrite locked release artifact path: {lp}")

CLAIM = {
    "period": {2: 4, 3: 32},
    "slope": {2: 6, 3: 15},
    "alpha": {
        2: [2, 4, 6, 14],
        3: [2, 4, 14, 10, 4, 9, 12, 8, 10, 4, 16, 11, 8, 5, 9, 6,
            13, 9, 1, 11, 1, 2, 14, 10, 0, 7, 0, 15, 3, 11, 1, 14],
    },
    "residue_n25": {2: 10, 3: 2},
    "progression_modulus": {2: 1156, 3: 9248},
    "exceptional_orbits": 48,
    "orbits": 364,
    "density": [16, 289],
}

# Published 12-digit suffixes of (16 Delta(8,k)) mod M(8,k), k = 1..7 (Release 21,
# paper section 03).  Used only as an external numeric target for the new P_8.
PUBLISHED_N8_SUFFIX = {
    1: "253895255265", 2: "048942829322", 3: "876808102715", 4: "285619575938",
    5: "872372660902", 6: "069907546584", 7: "356284777427",
}
# Family counts quoted in the same paragraph of Release 21.
PUBLISHED_FAMILY_COUNTS = {"r2_eq_1": 2495528, "r2_0_tau1": 16775500, "r2_0_tau2": 15176014, "r2_0_tau3": 143992}


def now() -> float:
    return time.perf_counter()


# ---------------------------------------------------------------------------
# Arithmetic of A(k,m)
# ---------------------------------------------------------------------------


def stirling2_table(mmax: int, bmax: int, mod: int | None = None) -> list[list[int]]:
    s = [[0] * (bmax + 1) for _ in range(mmax + 1)]
    s[0][0] = 1
    for m in range(1, mmax + 1):
        for b in range(1, min(m, bmax) + 1):
            v = b * s[m - 1][b] + s[m - 1][b - 1]
            s[m][b] = v % mod if mod else v
    return s


S_EXACT = stirling2_table(64, 16)


def a_exact(k: int, m: int) -> int:
    if not (0 <= m <= 8):
        raise ValueError(f"exact A(k,m) is only formed for 0 <= m <= 8, got m={m}")
    if m == 0:
        return 1
    v = 1
    for b in range(1, min(k, m) + 1):
        v *= (2 * b + 1) ** (S_EXACT[m][b] * 2 ** (m - b))
    return v


def a_mod_direct(k: int, m: int, mod: int) -> int:
    """A(k,m) mod `mod` with the exact (unreduced) exponent; requires m <= 64."""
    v = 1
    for b in range(1, min(k, m) + 1):
        v = v * pow(2 * b + 1, S_EXACT[m][b] * 2 ** (m - b), mod) % mod
    return v


def mult_order(x: int, p: int) -> int:
    o, y = 1, x % p
    while y != 1:
        y = y * x % p
        o += 1
    return o


# ---------------------------------------------------------------------------
# Part 1: h_min, vanishing of w_m (m >= 6) and 17 | M'(8+17t, k)
# ---------------------------------------------------------------------------


def part1() -> dict:
    out: dict = {}
    ords = {2 * b + 1: mult_order(2 * b + 1, P) for b in range(1, 8)}
    out["ord_17_of_2b_plus_1"] = ords
    _require(ords[3] == 16 and ords[5] == 16 and ords[7] == 16, f"Unexpected orders mod 17: {ords}")
    per_k = {}
    mmax_stir = 6000
    s16 = stirling2_table(mmax_stir, 3, 16)
    for k in (2, 3):
        res = {m: a_mod_direct(k, m, P) for m in range(2, 65)}
        nonone = [m for m in res if res[m] != 1]
        hmin = max(nonone)
        # Exponent test: S(m,b) 2^(m-b) = 0 mod 16 for all b <= k and m >= 6.
        exp_zero = all((s16[m][b] * pow(2, m - b, 16)) % 16 == 0 for m in range(6, mmax_stir + 1) for b in range(1, k + 1))
        # Consistency of the reduced-exponent evaluation with the direct one.
        red_ok = all(
            math.prod(pow(2 * b + 1, (s16[m][b] * pow(2, m - b, 16)) % 16, P) for b in range(1, min(k, m) + 1)) % P == res[m]
            for m in range(2, 65)
        )
        mp_rows = []
        mp_ok = True
        for t in range(0, 301):
            n = 8 + 17 * t
            mm = n - 1
            e_mod = math.prod(pow(2 * b + 1, (s16[mm][b] * pow(2, mm - b, 16)) % 16, P) for b in range(1, k + 1)) % P
            big_m_mod = (e_mod + 2 * n) % P
            # 17 does not divide e (e = 1 mod 17), hence 17 does not divide gcd(e, n),
            # and 17 | M implies 17 | M' = M / gcd(e, n).
            ok = e_mod == 1 and big_m_mod == 0
            mp_ok &= ok
            if t <= 3:
                mp_rows.append({"t": t, "n": n, "e_mod17": e_mod, "M_mod17": big_m_mod})
        per_k[k] = {
            "A_mod17_m2_to_m12": [res[m] for m in range(2, 13)],
            "w_mod17_m2_to_m8": [(res[m] - 1) % P for m in range(2, 9)],
            "m_with_A_not_1_mod17_in_2_64": nonone,
            "h_min": hmin,
            "exponent_vanishes_mod16_for_all_6_le_m_le_6000": exp_zero,
            "reduced_exponent_matches_direct_m2_to_64": red_ok,
            "M_prime_divisible_by_17_for_t_0_to_300": mp_ok,
            "M_rows_sample": mp_rows,
        }
        _require(hmin == H_CLAIM and exp_zero and red_ok and mp_ok, f"Part 1 arithmetic check failed for k={k}")
    out["per_k"] = per_k
    out["proof"] = (
        "ord_17(3)=ord_17(5)=ord_17(7)=16. For b<=3 and m>=7, m-b>=4 so 16 | 2^(m-b) and (2b+1)^(S(m,b)2^(m-b)) = 1 mod 17. "
        "At m=6 the exponents are 32, 31*16 and 90*8=720, all divisible by 16. Hence A(k,m)=1 and w_m=0 mod 17 for every m>=6 "
        "(k=2,3), while A(k,5) != 1 mod 17, so h_min=5. For n=8+17t (t>=0), n-1>=7 gives e=A(k,n-1)=1 mod 17 and 2n=16 mod 17, "
        "so 17 | M; since 17 does not divide e it does not divide gcd(e,n), so 17 | M'."
    )
    return out


# ---------------------------------------------------------------------------
# Part 2: cyclic orbits of h-subsets of Z_p
# ---------------------------------------------------------------------------


def rot(mask: int, s: int, p: int) -> int:
    full = (1 << p) - 1
    s %= p
    return ((mask << s) | (mask >> (p - s))) & full


def diff_full(a: int, b: int, p: int) -> bool:
    """True iff A - B = Z_p, i.e. A meets every translate B + s."""
    return all(a & rot(b, s, p) for s in range(p))


def classify_orbits(p: int, h: int) -> dict:
    full_sets = [sum(1 << x for x in c) for c in itertools.combinations(range(p), h)]
    reps = sorted({min(rot(x, s, p) for s in range(p)) for x in full_sets})
    exc = [x for x in reps if diff_full(x, x, p)]
    cross = [(x, y) for i, x in enumerate(exc) for y in exc[i + 1:] if diff_full(x, y, p)]
    compat = {}
    for j in range(1, h):
        cnt = 0
        for b in itertools.combinations(range(p), j):
            bm = sum(1 << x for x in b)
            cnt += sum(1 for x in exc if diff_full(bm, x, p))
        compat[j] = cnt
    # Subsets of size <= h-1 whose own translates pairwise intersect.
    self_small = {}
    for j in range(1, h):
        self_small[j] = sum(1 for b in itertools.combinations(range(p), j) if diff_full(sum(1 << x for x in b), sum(1 << x for x in b), p))
    # Trace separation: any two parts of size <= h-1 admit a separating shift.
    sep_fail = 0
    if (h - 1) >= 1:
        sub = [sum(1 << x for x in c) for c in itertools.combinations(range(p), h - 1)]
        sub_reps = sorted({min(rot(x, s, p) for s in range(p)) for x in sub})
        for x in sub_reps:
            for y in sub:
                if all(x & rot(y, s, p) for s in range(p)):
                    sep_fail += 1
    return {
        "p": p,
        "h": h,
        "h_subsets": len(full_sets),
        "orbits": len(reps),
        "exceptional_orbits": len(exc),
        "exceptional_reps": [[i for i in range(p) if (x >> i) & 1] for x in exc],
        "cross_intersecting_distinct_exceptional_pairs": len(cross),
        "compatible_j_subsets_B_with_B_minus_A_full_by_j": compat,
        "self_intersecting_orbits_of_size_le_h_minus_1_by_j": self_small,
        "pairs_of_(h-1)-subsets_without_separating_shift": sep_fail,
        "separation_bound_(h-1)^2_lt_p": (h - 1) ** 2 < p,
    }


CASE_ANALYSIS = [
    "G = C_17^t rotates the t moving 17-cycles E_1..E_t independently and fixes [8]; |G| = 17^t, so families outside Fix(G) "
    "occur in orbits of size divisible by 17 with equal weight, and Delta = sum over G-fixed intersecting families - d_act (mod 17).",
    "Sets of size >= 6 have w = 0 mod 17 (Part 1), so only G-fixed families of 2..5-sets matter.",
    "Separation: two sets whose moving parts have size <= 4 in every cycle admit g in G with disjoint moving parts "
    "(per cycle at most 4*4 = 16 < 17 bad shifts; checked exhaustively on 4-subsets of Z_17).",
    "(a) If all members have nonempty trace, moving parts have size <= 4; two members with disjoint traces would give a "
    "disjoint pair Y1, gY2 in F. So traces pairwise intersect, and conversely every G-fixed family with pairwise intersecting "
    "nonempty traces is intersecting. Summing these gives the Release 21 trace expression alpha_k(t) (including -d_act).",
    "(b) A member Y with empty trace: if every cycle part has size <= 4, some g gives Y and gY disjoint. Hence Y is a 5-set "
    "inside one cycle E_i with Y - Y = Z_17 (an exceptional orbit, 48 of the 364 orbits).",
    "(c) Any co-member X must meet all 17 translates of Y inside E_i, so |X cap E_i| >= 4 (4 < 17/5 fails for 3). With |X| <= 5: "
    "X is a 5-set in E_i (needs another exceptional orbit cross-intersecting Y's orbit, 0 such pairs; or the same orbit), or "
    "X = B + {y} with |B| = 4: y in [8] requires B - A = Z_17 for the exceptional A (0 such B); y in another cycle E_j or empty "
    "trace forces B - B = Z_17 (impossible, 4*3+1 = 13 < 17); exceptional sets in different cycles are disjoint.",
    "Hence each exceptional orbit in each cycle is an isolated G-fixed family of 17 five-sets of weight w_5^17 = w_5 (mod 17), "
    "and Delta(8+17t,k) = alpha_k(t) + 48 t w_5 (mod 17).",
    "alpha_k(t): for a trace X and G-orbits of moving parts M (orbit size 17^e), choosing none or all contributes "
    "1 + w^(17^e) = a (mod 17), so each trace X carries a_tilde_{|X|} - 1 with a_tilde_s = prod_j ahat_{s+j}^C(N,j) "
    "(C(N,j) = sum of orbit sizes, a^(17^e) = a). Singleton traces need j >= 1 (ahat_1 = 1); d_act = a_tilde_1 * "
    "prod_{m>=2} a_tilde_m^C(7,m-1) exactly mod 17 by grouping the sets through point 1 by their trace.",
]


# ---------------------------------------------------------------------------
# Generic independence-polynomial evaluator (exact algorithm, modular)
# ---------------------------------------------------------------------------


def indep_sum(adj: list[int], wts: list[int], mod: int) -> int:
    """Sum over independent sets I of the conflict graph `adj` of prod w_v (mod `mod`)."""
    keep = [i for i in range(len(adj)) if wts[i] % mod]
    pos = {v: i for i, v in enumerate(keep)}
    adj2 = [sum(1 << pos[u] for u in range(len(adj)) if (adj[v] >> u) & 1 and u in pos) for v in keep]
    w2 = [wts[v] % mod for v in keep]
    memo: dict[int, int] = {}

    def z(cand: int) -> int:
        if cand == 0:
            return 1
        r = memo.get(cand)
        if r is not None:
            return r
        lb = cand & -cand
        comp = lb
        front = lb
        while front:
            v = front & -front
            front ^= v
            nb = adj2[v.bit_length() - 1] & cand & ~comp
            comp |= nb
            front |= nb
        if comp != cand:
            res = z(comp) * z(cand ^ comp) % mod
        else:
            best, bd = -1, -1
            c = cand
            while c:
                v = c & -c
                c ^= v
                i = v.bit_length() - 1
                d = (adj2[i] & cand).bit_count()
                if d > bd:
                    bd, best = d, i
            if bd == 0:
                res = 1
                c = cand
                while c:
                    v = c & -c
                    c ^= v
                    res = res * (1 + w2[v.bit_length() - 1]) % mod
            else:
                bv = 1 << best
                res = (z(cand ^ bv) + w2[best] * z(cand & ~adj2[best] & ~bv)) % mod
        memo[cand] = res
        return res

    return z((1 << len(keep)) - 1)


def disjointness_graph(sets: list[int]) -> list[int]:
    return [sum(1 << j for j, y in enumerate(sets) if (x & y) == 0) for x in sets]


# ---------------------------------------------------------------------------
# Part 3: independent construction of the n = 8 diffuse polynomial P_8
# ---------------------------------------------------------------------------
#
# Structural reduction on [8] (re-derived here): a 6-set S is disjoint from a
# member X (|X| >= 2) iff X = complement(S), a 2-set; a 5-set is disjoint from X iff
# X lies inside its complementary 3-set; two 5-sets, a 5-set and a 4-set, a 6-set and
# any set of size >= 3 always meet; two 4-sets are disjoint iff complementary.  A
# 3-set containing an edge of the 2-layer F2 meets every admissible member (all of
# them meet that edge), so it is free.  Hence, for a fixed intersecting 2-layer F2 and
# a fixed intersecting family F3 of "active" 3-sets (no F2 edge inside, meeting every
# F2 edge), the remaining layers factor:
#   free 3-sets: a3^iso, 5-sets: a5^(56 - iso - r3), 6-sets: a6^(28 - r2),
#   complementary 4-pairs (S, S^c): (2 a4 - 1) if both survive, a4 if one survives,
# where a 4-set survives iff no F2 edge and no F3 member lies in its complement.
# Key convention (identical to Release 21's): (r2, e3a, e3w, e5a, e4t, e4a) means
#   coeff * w2^r2 * a6^(28-r2) * a3^e3a * w3^e3w * a5^e5a * (2a4-1)^e4t * a4^e4a.
#
# Method (different from Release 21's orbit/weighting scheme): every intersecting
# 2-layer is enumerated explicitly (1045 of them, no symmetry).  For nonempty F2 the
# active 3-families are enumerated by direct DFS.  For F2 empty, families with a
# common point are counted by Moebius inversion over the common kernel K (|K| = 1, 2,
# 3), enumerating star(K) subfamilies directly, and families without a common point
# are enumerated by a pruned DFS over all 56 triples.

FULL8 = 255
L2 = [(1 << a) | (1 << b) for a, b in itertools.combinations(range(8), 2)]
L3 = [(1 << a) | (1 << b) | (1 << c) for a, b, c in itertools.combinations(range(8), 3)]
S4 = [s for s in range(256) if s.bit_count() == 4 and (s & 1)]
BIT4: dict[int, int] = {}
for _i, _s in enumerate(S4):
    BIT4[_s] = _i
    BIT4[FULL8 ^ _s] = 35 + _i
ALL70 = (1 << 70) - 1
M35 = (1 << 35) - 1


def kill_of(x: int) -> int:
    return sum(1 << b for s, b in BIT4.items() if (s & x) == 0)


KILL2 = [kill_of(e) for e in L2]
KILL3 = [kill_of(t) for t in L3]


def enum_all(idx: list[int], base_kill: int, hist: dict) -> None:
    """All intersecting subfamilies of the triples L3[idx]; histogram over (r3, nb, no)."""
    m = len(idx)
    sets = [L3[i] for i in idx]
    kl = [KILL3[i] for i in idx]
    meet = [sum(1 << j for j in range(m) if sets[i] & sets[j]) for i in range(m)]

    def rec(cand: int, kill: int, r: int) -> None:
        if not cand:
            surv = ALL70 & ~kill
            lo = surv & M35
            hi = surv >> 35
            key = (r, (lo & hi).bit_count(), (lo ^ hi).bit_count())
            hist[key] = hist.get(key, 0) + 1
            return
        v = cand & -cand
        i = v.bit_length() - 1
        rest = cand ^ v
        rec(rest & meet[i], kill | kl[i], r + 1)
        rec(rest, kill, r)

    rec((1 << m) - 1, base_kill, 0)


PAIRS8 = [(1 << a) | (1 << b) for a, b in itertools.combinations(range(8), 2)]


def enum_nontrivial(hist: dict, tau_count: dict) -> None:
    """Intersecting families of triples of [8] with empty common intersection."""
    m = 56
    sets = L3
    kl = KILL3
    meet = [sum(1 << j for j in range(m) if sets[i] & sets[j]) for i in range(m)]
    avoid = [sum(1 << j for j in range(m) if not (sets[j] >> x) & 1) for x in range(8)]
    cover = [sum(1 << q for q, pr in enumerate(PAIRS8) if pr & sets[i]) for i in range(m)]
    allpairs = (1 << 28) - 1
    cnt = [0, 0]

    def rec(cand: int, common: int, kill: int, r: int, pm: int) -> None:
        if not cand:
            if not common:
                surv = ALL70 & ~kill
                lo = surv & M35
                hi = surv >> 35
                key = (r, (lo & hi).bit_count(), (lo ^ hi).bit_count())
                hist[key] = hist.get(key, 0) + 1
                if pm:
                    cnt[0] += 1
                else:
                    cnt[1] += 1
            return
        c = common
        while c:
            lb = c & -c
            if not cand & avoid[lb.bit_length() - 1]:
                return
            c ^= lb
        v = cand & -cand
        i = v.bit_length() - 1
        rest = cand ^ v
        rec(rest & meet[i], common & sets[i], kill | kl[i], r + 1, pm & cover[i])
        rec(rest, common, kill, r, pm)

    rec((1 << m) - 1, FULL8, 0, 0, allpairs)
    tau_count[2] = cnt[0]
    tau_count[3] = cnt[1]


def star_hist(kernel: int) -> dict:
    idx = [i for i, t in enumerate(L3) if (t & kernel) == kernel]
    h: dict = {}
    enum_all(idx, 0, h)
    return h


def intersecting_graphs() -> list[list[int]]:
    out: list[list[int]] = []

    def rec(i: int, chosen: list[int]) -> None:
        if i == len(L2):
            out.append(list(chosen))
            return
        rec(i + 1, chosen)
        if all(L2[i] & L2[j] for j in chosen):
            chosen.append(i)
            rec(i + 1, chosen)
            chosen.pop()

    rec(0, [])
    return out


def build_p8() -> tuple[dict, dict]:
    t0 = now()
    info: dict = {}
    terms: dict = defaultdict(int)
    graphs = intersecting_graphs()
    info["intersecting_2_layers"] = len(graphs)
    r2_1_families = 0
    for g in graphs:
        edges = [L2[i] for i in g]
        r2 = len(edges)
        if r2 == 0:
            continue
        iso = sum(1 for t in L3 if any((t & e) == e for e in edges))
        n5_base = 56 - iso
        active = [i for i, t in enumerate(L3) if not any((t & e) == e for e in edges) and all(t & e for e in edges)]
        base_kill = 0
        for i in g:
            base_kill |= KILL2[i]
        h: dict = {}
        enum_all(active, base_kill, h)
        for (r3, nb, no), v in h.items():
            terms[(r2, iso, r3, n5_base - r3, nb, no)] += v
        if r2 == 1:
            r2_1_families += sum(h.values())
    info["families_r2_eq_1"] = r2_1_families
    info["time_r2_ge_1_s"] = round(now() - t0, 2)

    # F2 empty: trivial families via Moebius inversion over the common kernel.
    t1 = now()
    h0 = star_hist(1 << 0)
    h7 = star_hist(1 << 7)
    _require(h0 == h7, "star(0) and star(7) histograms must agree (relabelling invariance)")
    triv: dict = defaultdict(int)
    empty_key = (0, 35, 0)
    for key, v in h0.items():
        triv[key] += 8 * v
    for a, b in itertools.combinations(range(8), 2):
        for key, v in star_hist((1 << a) | (1 << b)).items():
            triv[key] -= v
    for a, b, c in itertools.combinations(range(8), 3):
        for key, v in star_hist((1 << a) | (1 << b) | (1 << c)).items():
            triv[key] += v
    # Each of the 8 - 28 + 56 = 36 kernel terms contains the empty family once.
    triv[empty_key] -= 36
    _require(all(v >= 0 for v in triv.values()), "Negative count in trivial histogram")
    info["families_r2_0_tau1_nonempty_trivial"] = sum(triv.values())
    info["time_trivial_s"] = round(now() - t1, 2)

    t2 = now()
    nontriv: dict = {}
    tau: dict = {}
    enum_nontrivial(nontriv, tau)
    info["families_r2_0_tau2"] = tau[2]
    info["families_r2_0_tau3"] = tau[3]
    info["time_nontrivial_s"] = round(now() - t2, 2)

    combined: dict = defaultdict(int)
    combined[empty_key] += 1
    for key, v in triv.items():
        combined[key] += v
    for key, v in nontriv.items():
        combined[key] += v
    for (r3, nb, no), v in combined.items():
        if v:
            terms[(0, 0, r3, 56 - r3, nb, no)] += v
    terms = {k: v for k, v in terms.items() if v}
    info["term_count"] = len(terms)
    info["time_total_s"] = round(now() - t0, 2)
    return terms, info


def eval_p8(terms: dict, a: dict, mod: int | None = None) -> int:
    """P_8 at layer values a[2..6] (a_m = 1 + w_m); exact if mod is None."""
    a2, a3, a4, a5, a6 = a[2], a[3], a[4], a[5], a[6]
    w2, w3, t4 = a2 - 1, a3 - 1, 2 * a4 - 1
    tot = 0
    if mod is None:
        for (r2, e3a, e3w, e5a, e4t, e4a), cf in terms.items():
            tot += cf * w2 ** r2 * a6 ** (28 - r2) * a3 ** e3a * w3 ** e3w * a5 ** e5a * t4 ** e4t * a4 ** e4a
        return tot
    for (r2, e3a, e3w, e5a, e4t, e4a), cf in terms.items():
        tot = (tot + cf % mod * pow(w2, r2, mod) * pow(a6, 28 - r2, mod) * pow(a3, e3a, mod) * pow(w3, e3w, mod)
               * pow(a5, e5a, mod) * pow(t4, e4t, mod) * pow(a4, e4a, mod)) % mod
    return tot


# ---------------------------------------------------------------------------
# Trace formula
# ---------------------------------------------------------------------------


def z_ge2_small(c: int, x: dict, mod: int) -> int:
    """Z_{>=2}(c; x): sum over intersecting families of subsets of [c] of size >= 2."""
    sets = [s for s in range(1 << c) if s.bit_count() >= 2]
    return indep_sum(disjointness_graph(sets), [(x[s.bit_count()] - 1) % mod for s in sets], mod)


def a_tilde(ahat: dict, h: int, n_moving: int, cmax: int, mod: int) -> dict:
    """a_tilde_s = prod_{j=0}^{h-s} ahat_{s+j}^C(N,j) mod p (ahat_1 = 1, ahat_m = 1 for m > h)."""
    out = {}
    for s in range(1, cmax + 1):
        v = 1
        for j in range(0, max(h - s, -1) + 1):
            v = v * pow(ahat[s + j] % mod, math.comb(n_moving, j), mod) % mod
        out[s] = v
    return out


def trace_alpha(c: int, at: dict, mod: int, z_func) -> int:
    x = {s: at.get(s, 1) for s in range(1, c + 1)}
    zz = z_func(x)
    prod = 1
    for m in range(2, c + 1):
        prod = prod * pow(x[m], math.comb(c - 1, m - 1), mod) % mod
    return (zz + ((c - 1) * x[1] - c) * prod) % mod


def alpha_p17(terms: dict, k: int, t: int) -> tuple[int, list[int]]:
    ahat = {1: 1}
    for m in range(2, 12):
        ahat[m] = a_mod_direct(k, m, P) if m <= H_CLAIM else 1
    at = a_tilde(ahat, H_CLAIM, 17 * t, C_FIX, P)

    def zf(x: dict) -> int:
        # Z_{>=2}(8; x) = x8 * x7^8 * P_8(x2..x6): 7- and 8-subsets of [8] meet every set of size >= 2.
        return x[8] * pow(x[7], 8, P) * eval_p8(terms, x, P) % P

    return trace_alpha(C_FIX, at, P, zf), [at[s] for s in range(1, H_CLAIM + 1)]


def part3_alpha(terms: dict, exc_orbits: int) -> dict:
    out = {}
    for k in (2, 3):
        w5 = (a_mod_direct(k, 5, P) - 1) % P
        slope = exc_orbits * w5 % P
        # C(17t, j) mod 16 is periodic in t with period dividing 128 for j <= 4, so a window
        # of 256 consecutive t certifies the vector period for all t.
        vecs, alph = [], []
        for t in range(256):
            a_val, vec = alpha_p17(terms, k, t)
            vecs.append(tuple(vec))
            alph.append(a_val)
        cb_ok = all(math.comb(17 * t, j) % 16 == math.comb(17 * (t + 128), j) % 16 for t in range(256) for j in range(5))

        def minimal_period(seq: list) -> int:
            for q in range(1, 129):
                if all(seq[i] == seq[i + q] for i in range(len(seq) - q)):
                    return q
            return -1

        pv = minimal_period(vecs)
        pa = minimal_period(alph)
        per = pv
        lcm = per * 17 // math.gcd(per, 17)
        delta = [(alph[t % per] + slope * t) % P for t in range(lcm)]
        nonzero = sum(1 for t in range(lcm) if delta[t])
        dens_num, dens_den = nonzero, 17 * lcm
        g = math.gcd(dens_num, dens_den)
        out[k] = {
            "w5_mod17": w5,
            "ahat_mod17_m1_to_m5": [1] + [a_mod_direct(k, m, P) for m in range(2, 6)],
            "a_tilde_vectors_one_period": [list(v) for v in vecs[:per]],
            "vector_minimal_period": pv,
            "alpha_minimal_period": pa,
            "comb_mod16_period_128_certified": cb_ok,
            "alpha_one_period": alph[:per],
            "alpha_two_periods": alph[: 2 * per],
            "slope_48w5_mod17": slope,
            "delta_t1": delta[1],
            "delta_mod17_t_0_to_lcm_minus_1": delta,
            "combined_period_in_t": lcm,
            "nonzero_phases_in_combined_period": nonzero,
            "density_in_n": [dens_num // g, dens_den // g],
            "progression_modulus_in_n_for_t1": 17 * lcm,
            "t_eq_0_value_alpha0": alph[0],
        }
    return out


# ---------------------------------------------------------------------------
# Part 4: exact n = 8 values
# ---------------------------------------------------------------------------


def part4(terms: dict) -> dict:
    out = {}
    for k in range(1, 8):
        a = {m: a_exact(k, m) for m in range(2, 8)}
        d_in = eval_p8(terms, a)
        d_act = 1
        for m in range(2, 7):
            d_act *= a[m] ** math.comb(7, m - 1)
        delta = d_in - d_act
        big_m = a[7] + 16
        suffix = f"{(16 * delta) % big_m % 10 ** 12:012d}"
        row = {
            "Delta8_mod17": delta % P,
            "Delta8_decimal_digits": len(str(delta)),
            "Delta8_sha256_of_decimal": hashlib.sha256(str(delta).encode()).hexdigest(),
            "Delta8_last_30_digits": str(delta)[-30:],
            "suffix_16Delta_mod_M8": suffix,
            "published_suffix": PUBLISHED_N8_SUFFIX[k],
            "suffix_match": suffix == PUBLISHED_N8_SUFFIX[k],
            "M8_mod17": big_m % P,
        }
        out[k] = row
    return out


# ---------------------------------------------------------------------------
# Part 5: small analogues with full evaluation
# ---------------------------------------------------------------------------


def analog_group(p: int, c: int, t: int) -> list[list[int]]:
    n = c + p * t
    perms = []
    for shifts in itertools.product(range(p), repeat=t):
        perm = list(range(n))
        for i, s in enumerate(shifts):
            for r in range(p):
                perm[c + i * p + r] = c + i * p + (r + s) % p
        perms.append(perm)
    return perms


def apply_perm(perm: list[int], x: int) -> int:
    y = 0
    while x:
        lb = x & -x
        y |= 1 << perm[lb.bit_length() - 1]
        x ^= lb
    return y


def g_fixed_sums(p: int, c: int, t: int, wsize: dict) -> dict:
    """Sums over G-fixed intersecting families (G = C_p^t), split by trace type."""
    n = c + p * t
    perms = analog_group(p, c, t)
    seen = set()
    orbits = []
    for x in range(1 << n):
        if 2 <= x.bit_count() <= n - 2 and x not in seen and wsize[x.bit_count()] % p:
            orb = sorted({apply_perm(pm, x) for pm in perms})
            seen.update(orb)
            if all(u & v for u in orb for v in orb):
                orbits.append(orb)
    fixmask = (1 << c) - 1
    no = len(orbits)
    conflict = [sum(1 << j for j in range(no) if any((u & v) == 0 for u in orbits[i] for v in orbits[j])) for i in range(no)]
    wts = [pow(wsize[orbits[i][0].bit_count()], len(orbits[i]), p) for i in range(no)]
    total = indep_sum(conflict, wts, p)
    tr_idx = [i for i in range(no) if all(u & fixmask for u in orbits[i])]
    pos = {v: j for j, v in enumerate(tr_idx)}
    conf_tr = [sum(1 << pos[j] for j in tr_idx if (conflict[i] >> j) & 1) for i in tr_idx]
    trace_part = indep_sum(conf_tr, [wts[i] for i in tr_idx], p) if tr_idx else 1
    empty_trace_orbits = [i for i in range(no) if not all(u & fixmask for u in orbits[i])]
    return {
        "orbits_self_intersecting": no,
        "empty_trace_orbits": len(empty_trace_orbits),
        "total": total,
        "trace_part": trace_part,
        "exceptional_part": (total - trace_part) % p,
    }


def literal_enum_sum(sets: list[int], wts: list[int], mod: int) -> tuple[int, int]:
    m = len(sets)
    meet = [sum(1 << j for j in range(m) if sets[i] & sets[j]) for i in range(m)]
    acc = [0, 0]

    def rec(cand: int, val: int) -> None:
        if not cand:
            acc[0] = (acc[0] + val) % mod
            acc[1] += 1
            return
        v = cand & -cand
        i = v.bit_length() - 1
        rest = cand ^ v
        rec(rest & meet[i], val * wts[i] % mod)
        rec(rest, val)

    rec((1 << m) - 1, 1)
    return acc[0], acc[1]


def analog_case(p: int, h: int, c: int, t: int, rng: random.Random, trials: int) -> dict:
    n = c + p * t
    _require(2 <= h <= n - 2 and c >= 1, f"Invalid analog_case parameters: n={n}, h={h}, c={c}")
    cls = classify_orbits(p, h)
    isolated = (
        cls["separation_bound_(h-1)^2_lt_p"]
        and cls["cross_intersecting_distinct_exceptional_pairs"] == 0
        and all(v == 0 for v in cls["compatible_j_subsets_B_with_B_minus_A_full_by_j"].values())
        and all(v == 0 for v in cls["self_intersecting_orbits_of_size_le_h_minus_1_by_j"].values())
    )
    rows = []
    ok_all = True
    for _ in range(trials):
        # Integer layer values: arbitrary residues for m <= h, a_m = 1 mod p for m > h.
        a_int = {m: (p * rng.randrange(1, 50) + rng.randrange(0, p)) if m <= h else (p * rng.randrange(1, 50) + 1) for m in range(2, n - 1)}
        wsize = {m: (a_int[m] - 1) % p for m in range(2, n - 1)}
        sets = [s for s in range(1 << n) if 2 <= s.bit_count() <= n - 2]
        wts = [a_int[s.bit_count()] - 1 for s in sets]
        d_inact = indep_sum(disjointness_graph(sets), wts, p)
        lit = None
        if n <= 5:
            lit = literal_enum_sum(sets, [x % p for x in wts], p)
            _require(lit[0] == d_inact, f"Literal d_inact mismatch: {lit[0]} != {d_inact}")
        d_act = 1
        for m in range(2, n - 1):
            d_act = d_act * pow(a_int[m], math.comb(n - 1, m - 1), p) % p
        delta = (d_inact - d_act) % p
        gf = g_fixed_sums(p, c, t, wsize)
        ahat = {1: 1}
        for m in range(2, h + 1 + c + 2):
            ahat[m] = a_int[m] % p if m <= h else 1
        at = a_tilde(ahat, h, p * t, c, p)

        def zf(x: dict) -> int:
            return z_ge2_small(c, x, p)

        alpha = trace_alpha(c, at, p, zf)
        burnside_ok = gf["total"] == d_inact
        trace_ok = gf["trace_part"] == (alpha + d_act) % p
        ident_ok = delta == (alpha + gf["exceptional_part"]) % p
        pred = (t * cls["exceptional_orbits"] * wsize[h]) % p
        iso_ok = (gf["exceptional_part"] == pred) if isolated else None
        ok = burnside_ok and trace_ok and ident_ok and (iso_ok is not False)
        ok_all &= ok
        rows.append({
            "a_mod_p": [a_int[m] % p for m in range(2, n - 1)],
            "Delta_mod_p_full_evaluation": delta,
            "alpha_trace_formula": alpha,
            "G_fixed_exceptional_part": gf["exceptional_part"],
            "burnside_full_equals_G_fixed": burnside_ok,
            "trace_part_equals_alpha_plus_d_act": trace_ok,
            "Delta_equals_alpha_plus_exceptional": ident_ok,
            "isolated_prediction_t_times_orbits_times_w_h": pred if isolated else None,
            "isolated_prediction_ok": iso_ok,
            "literal_enumeration_families": lit[1] if lit else None,
        })
    return {
        "p": p, "h": h, "c": c, "t": t, "n": n,
        "orbit_classification": {k: v for k, v in cls.items() if k != "exceptional_reps"},
        "isolation_hypotheses_hold": isolated,
        "trials": rows,
        "all_ok": ok_all,
    }


def p8_burnside_checks(terms: dict, rng: random.Random) -> list[dict]:
    """P_8(w) = sum over G-fixed intersecting families on [8] (mod p) at random full weights."""
    out = []
    for p, c, t in ((7, 1, 1), (5, 3, 1), (3, 2, 2), (3, 5, 1), (2, 0, 4), (2, 2, 3)):
        for _ in range(3):
            a = {m: rng.randrange(0, p) for m in range(2, 7)}
            wsize = {m: (a[m] - 1) % p for m in range(2, 7)}
            n = 8
            perms = analog_group(p, c, t)
            seen = set()
            orbits = []
            for x in range(1 << n):
                if 2 <= x.bit_count() <= 6 and x not in seen:
                    orb = sorted({apply_perm(pm, x) for pm in perms})
                    seen.update(orb)
                    if wsize[x.bit_count()] and all(u & v for u in orb for v in orb):
                        orbits.append(orb)
            no = len(orbits)
            conflict = [sum(1 << j for j in range(no) if any((u & v) == 0 for u in orbits[i] for v in orbits[j])) for i in range(no)]
            wts = [pow(wsize[orbits[i][0].bit_count()], len(orbits[i]), p) for i in range(no)]
            gsum = indep_sum(conflict, wts, p)
            pval = eval_p8(terms, a, p)
            out.append({"p": p, "c": c, "t": t, "a_mod_p": [a[m] for m in range(2, 7)], "P8_mod_p": pval, "G_fixed_sum": gsum, "match": pval == gsum})
    return out


def p8_direct_checks(terms: dict, rng: random.Random, npts: int) -> list[dict]:
    """P_8 versus a generic independence-polynomial evaluation over all 238 diffuse sets."""
    mod = (1 << 61) - 1
    sets = [s for s in range(256) if 2 <= s.bit_count() <= 6]
    adj = disjointness_graph(sets)
    out = []
    for _ in range(npts):
        a = {m: rng.randrange(2, mod) for m in range(2, 7)}
        val = indep_sum(adj, [a[s.bit_count()] - 1 for s in sets], mod)
        out.append({"modulus": "2^61-1", "a": [a[m] for m in range(2, 7)], "match": val == eval_p8(terms, a, mod)})
    return out


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------


def _default_out() -> str:
    return os.path.join(os.environ.get("TEMP") or tempfile.gettempdir(), "results_p17_exceptional_orbits_replay.json")


def main(argv: list[str] | None = None) -> int:
    if not __debug__:
        raise RuntimeError("Optimized execution (python -O) is disabled for proof verification.")
    parser = argparse.ArgumentParser(description="Verify p = 17 exceptional cyclic-orbit theorem (Theorem 6).")
    parser.add_argument("--out", default=_default_out(), help="Output JSON path (defaults to temp dir).")
    args = parser.parse_args(argv)
    _reject_locked_out(args.out)
    t_start = now()
    result: dict = {
        "title": "Verification of the p = 17 exceptional cyclic-orbit theorem (CAR-O03, candidate Theorem 6)",
        "claim": {
            "statement": "For k in {2,3} and n = 8+17t (t >= 1): 17 | M'(n,k), h_min = 5, and Delta(8+17t,k) = alpha_k(t) + 48 t w_5 (mod 17).",
            "claimed_values": {kk: (v if not isinstance(v, dict) else {str(a): b for a, b in v.items()}) for kk, v in CLAIM.items()},
        },
    }
    t0 = now()
    result["part1_arithmetic"] = part1()
    result["part1_arithmetic"]["time_s"] = round(now() - t0, 2)
    print("part1 done", round(now() - t0, 2), flush=True)

    t0 = now()
    cls = classify_orbits(P, H_CLAIM)
    result["part2_orbits"] = {"classification": cls, "case_analysis": CASE_ANALYSIS, "time_s": round(now() - t0, 2)}
    print("part2 done", cls["orbits"], cls["exceptional_orbits"], round(now() - t0, 2), flush=True)

    t0 = now()
    terms, info = build_p8()
    print("P8 built", info, flush=True)
    rng = random.Random(20261215)
    burn = p8_burnside_checks(terms, rng)
    print("P8 Burnside checks", all(r["match"] for r in burn), flush=True)
    direct = p8_direct_checks(terms, rng, 2)
    print("P8 direct checks", all(r["match"] for r in direct), round(now() - t0, 2), flush=True)
    fam_match = {
        "r2_eq_1": info["families_r2_eq_1"] == PUBLISHED_FAMILY_COUNTS["r2_eq_1"],
        "r2_0_tau1": info["families_r2_0_tau1_nonempty_trivial"] == PUBLISHED_FAMILY_COUNTS["r2_0_tau1"],
        "r2_0_tau2": info["families_r2_0_tau2"] == PUBLISHED_FAMILY_COUNTS["r2_0_tau2"],
        "r2_0_tau3": info["families_r2_0_tau3"] == PUBLISHED_FAMILY_COUNTS["r2_0_tau3"],
    }
    term_list = sorted([list(k) + [v] for k, v in terms.items()])
    result["part3_P8"] = {
        "convention": "term [r2,e3a,e3w,e5a,e4t,e4a,coeff] = coeff * w2^r2 * a6^(28-r2) * a3^e3a * w3^e3w * a5^e5a * (2a4-1)^e4t * a4^e4a, "
                      "with a_m = 1 + w_m; P_8 = d_inact(8,k) = sum over intersecting families of 2..6-subsets of [8].",
        "build_info": info,
        "published_family_counts": PUBLISHED_FAMILY_COUNTS,
        "family_counts_match_published": fam_match,
        "term_count": len(terms),
        "term_count_equals_224": len(terms) == 224,
        "terms_sha256": hashlib.sha256(json.dumps(term_list, separators=(",", ":")).encode()).hexdigest(),
        "terms": term_list,
        "burnside_mod_p_checks": burn,
        "direct_independence_polynomial_checks": direct,
        "time_s": round(now() - t0, 2),
    }

    t0 = now()
    alpha = part3_alpha(terms, cls["exceptional_orbits"])
    result["part3_alpha"] = alpha
    print("alpha done", {k: (v["vector_minimal_period"], v["alpha_one_period"], v["slope_48w5_mod17"], v["delta_t1"]) for k, v in alpha.items()}, flush=True)

    t0 = now()
    p4 = part4(terms)
    result["part4_n8_exact"] = {"per_k": p4, "time_s": round(now() - t0, 2)}
    print("part4 done", {k: (v["Delta8_mod17"], v["suffix_match"]) for k, v in p4.items()}, flush=True)

    t0 = now()
    rng5 = random.Random(5)
    cases = [(3, 2, 1, 1), (3, 2, 2, 1), (3, 2, 3, 1), (3, 2, 1, 2), (3, 2, 2, 2),
             (5, 2, 2, 1), (5, 3, 1, 1), (5, 3, 2, 1), (5, 3, 3, 1), (7, 3, 1, 1)]
    analogs = []
    for (p, h, c, t) in cases:
        r = analog_case(p, h, c, t, rng5, 3)
        analogs.append(r)
        print("analog", (p, h, c, t), r["isolation_hypotheses_hold"], r["all_ok"], flush=True)
    result["part5_small_analogs"] = {"cases": analogs, "time_s": round(now() - t0, 2)}

    # Verdict
    checks = {}
    p1 = result["part1_arithmetic"]["per_k"]
    checks["h_min_5_and_w_vanish_and_17_divides_Mprime"] = all(p1[k]["h_min"] == 5 and p1[k]["exponent_vanishes_mod16_for_all_6_le_m_le_6000"] and p1[k]["M_prime_divisible_by_17_for_t_0_to_300"] for k in (2, 3))
    checks["orbits_364_exceptional_48"] = cls["orbits"] == 364 and cls["exceptional_orbits"] == 48
    checks["no_cross_intersecting_exceptional_pairs"] = cls["cross_intersecting_distinct_exceptional_pairs"] == 0
    checks["no_compatible_subsets_any_size"] = all(v == 0 for v in cls["compatible_j_subsets_B_with_B_minus_A_full_by_j"].values())
    checks["no_self_intersecting_small_orbits"] = all(v == 0 for v in cls["self_intersecting_orbits_of_size_le_h_minus_1_by_j"].values())
    checks["separation_of_4_subsets"] = cls["pairs_of_(h-1)-subsets_without_separating_shift"] == 0
    checks["P8_224_terms"] = len(terms) == 224
    checks["P8_family_counts_match_published"] = all(fam_match.values())
    checks["P8_published_n8_suffixes_match"] = all(v["suffix_match"] for v in p4.values())
    checks["P8_burnside_mod_p_checks"] = all(r["match"] for r in burn)
    checks["P8_direct_independence_checks"] = all(r["match"] for r in direct)
    for k in (2, 3):
        checks[f"k{k}_period"] = alpha[k]["vector_minimal_period"] == CLAIM["period"][k] and alpha[k]["alpha_minimal_period"] == CLAIM["period"][k]
        checks[f"k{k}_alpha_vector"] = alpha[k]["alpha_one_period"] == CLAIM["alpha"][k]
        checks[f"k{k}_slope"] = alpha[k]["slope_48w5_mod17"] == CLAIM["slope"][k]
        checks[f"k{k}_n25_residue"] = alpha[k]["delta_t1"] == CLAIM["residue_n25"][k]
        checks[f"k{k}_density_16_over_289"] = alpha[k]["density_in_n"] == CLAIM["density"]
        checks[f"k{k}_progression_modulus"] = alpha[k]["progression_modulus_in_n_for_t1"] == CLAIM["progression_modulus"][k]
        checks[f"k{k}_n8_Delta_mod17_equals_alpha0"] = p4[k]["Delta8_mod17"] == alpha[k]["t_eq_0_value_alpha0"] == 2
    checks["small_analogs_all_ok"] = all(r["all_ok"] for r in analogs)
    checks["small_analogs_include_isolated_and_non_isolated"] = any(r["isolation_hypotheses_hold"] for r in analogs) and any(not r["isolation_hypotheses_hold"] for r in analogs)
    verdict = "VERIFIED" if all(checks.values()) else "GAP"
    result["checks"] = checks
    result["verdict"] = verdict
    result["conclusion"] = (
        "For k = 2 (resp. 3) and every t >= 1 with Delta(8+17t,k) != 0 mod 17, D_{8+17t}(k) is not an integer; "
        "in particular n = 25 gives residues 10 (k = 2) and 2 (k = 3), so D_{25+1156j}(2) and D_{25+9248j}(3) are not integers "
        "for all j >= 0, and the mod-17 obstruction covers density 16/289 of all n for each of k = 2, 3."
        if verdict == "VERIFIED" else "See checks for the failing link."
    )
    result["runtime_s"] = round(now() - t_start, 1)
    result["python"] = sys.version.split()[0]
    out_json = os.path.abspath(args.out)
    os.makedirs(os.path.dirname(out_json), exist_ok=True)
    txt = json.dumps(result, indent=1, sort_keys=False, default=str) + "\n"
    with open(out_json, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(txt)
    print("verdict", verdict, "runtime", result["runtime_s"], flush=True)
    for k, v in checks.items():
        if not v:
            print("FAILED", k, flush=True)
    if verdict != "VERIFIED":
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
