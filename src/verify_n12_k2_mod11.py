#!/usr/bin/env python3
"""Independent verification of D_{12}(2) not in Z via 11-cycle orbit reduction.

Pure Python stdlib only. Rejects optimized execution (python -O).
Strict isolated-block non-materialization: exact integers A(k, m) are never
formed for m >= 9; all m >= 2 weights are computed modulo 11 (and a_11 modulo
121 via Euler's theorem phi(121) = 110).

Implements:
  - Arithmetic check: a_m mod 11 (m = 2..11), a_11 + 24 == 33 (mod 121),
    v_11(M'(12, 2)) = 1, w_2 = w_6 = w_10 = 0 (mod 11), a_7 + w_5 = 0 (mod 11),
    d_act(12, 2) == 4 (mod 11).
  - Method A: 11-cycle orbit reduction on Z_11 union {inf} with exact
    independence-polynomial recurrence I(G_A, -1) on eligible 5-orbits outside
    the upper shadow of A (memoized by conflict-graph adjacency).
  - Method B: Independent centered-orbit cancellation eliminating the 30
    self-intersecting 5-orbits through inf via a_7 + w_5 = 0 (mod 11), grouped
    by the count |K| of selected lower orbits avoiding inf.
  - Toy brute-force sanity check: verifies the orbit-reduction +
    a_{n-s} + a_s - 1 == 0 (mod p) independence-polynomial lemma against
    literal intersecting-family brute force on (n, p) = (6, 5) and (4, 3)
    across randomized admissible weights modulo p.

Default --out writes to the system temporary directory so frozen artifacts
under data/ are never overwritten unless explicitly unlocked via --write-frozen.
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
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

BASE_DIR = Path(__file__).resolve().parents[1]
DATA_DIR = BASE_DIR / "data"
FROZEN_OUT = DATA_DIR / "results_n12_k2_mod11.json"

P = 11
N = 12
K = 2
INF_BIT = 1 << 11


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


def a_k2_exponents(m: int) -> tuple[int, int]:
    """Return exact (e3, e5) with A(2, m) = 3^e3 * 5^e5 (no unreduced block formed)."""
    _require(m >= 1, f"Expected m >= 1, got {m}")
    e3 = stirling2(m, 1) << (m - 1)
    e5 = (stirling2(m, 2) << (m - 2)) if m >= 2 else 0
    _require(e3 == (1 << (m - 1)), f"Unexpected e3 at m={m}")
    if m >= 2:
        _require(e5 == ((1 << (m - 1)) - 1) * (1 << (m - 2)), f"Unexpected e5 at m={m}")
    return e3, e5


def verify_arithmetic() -> dict[str, Any]:
    """Compute a_m, w_m mod 11, a_11 + 24 mod 121, v_11(M'(12, 2)), and d_act mod 11."""
    a_mod: dict[int, int] = {}
    w_mod: dict[int, int] = {}
    for m in range(2, N):
        e3, e5 = a_k2_exponents(m)
        am = (pow(3, e3 % (P - 1), P) * pow(5, e5 % (P - 1), P)) % P
        a_mod[m] = am
        w_mod[m] = (am - 1) % P

    expected_a = {2: 1, 3: 9, 4: 9, 5: 3, 6: 1, 7: 9, 8: 9, 9: 3, 10: 1, 11: 9}
    _require(a_mod == expected_a, f"a_m mod 11 mismatch: {a_mod}")
    _require(w_mod[2] == 0 and w_mod[6] == 0 and w_mod[10] == 0, "Expected w_2 = w_6 = w_10 = 0 mod 11")
    _require((a_mod[7] + w_mod[5]) % P == 0, f"Expected a_7 + w_5 = 0 mod 11, got {a_mod[7] + w_mod[5]}")
    _require((w_mod[5] * pow(a_mod[7], -1, P)) % P == P - 1, "Expected w_5 / a_7 = -1 mod 11")

    # a_11 mod 121 using phi(121) = 110
    e3_11, e5_11 = a_k2_exponents(11)
    phi_121 = 110
    a11_mod_121 = (pow(3, e3_11 % phi_121, 121) * pow(5, e5_11 % phi_121, 121)) % 121
    m_full_mod_121 = (a11_mod_121 + 2 * N) % 121
    _require(m_full_mod_121 == 33, f"Expected a_11 + 24 == 33 mod 121, got {m_full_mod_121}")
    # gcd(a_11, 24) = gcd(a_11, 12) = 3 (a_11 = 3^1024 * 5^523776 is odd and divisible by 3, not 4)
    gcd_a11_24 = math.gcd(pow(3, e3_11, 24) * pow(5, e5_11, 24), 24)
    gcd_a11_12 = math.gcd(pow(3, e3_11, 12) * pow(5, e5_11, 12), 12)
    _require(gcd_a11_24 == 3 and gcd_a11_12 == 3, f"Unexpected gcd(a_11, 24)={gcd_a11_24}")
    m_prime_mod_121 = (m_full_mod_121 * pow(3, -1, 121)) % 121
    _require(m_prime_mod_121 == 11, f"Expected M'(12, 2) == 11 mod 121, got {m_prime_mod_121}")
    v11_m_prime = 1

    # d_act(12, 2) = prod_{m=2}^{10} a_m^{C(11, m - 1)} mod 11
    d_act = 1
    for m in range(2, N - 1):
        d_act = (d_act * pow(a_mod[m], math.comb(N - 1, m - 1), P)) % P
    _require(d_act == 4, f"Expected d_act(12, 2) == 4 mod 11, got {d_act}")

    return {
        "a_m_mod_11": {str(m): a_mod[m] for m in range(2, N)},
        "w_m_mod_11": {str(m): w_mod[m] for m in range(2, N)},
        "vanishing_layers": [2, 6, 10],
        "a7_plus_w5_mod_11": (a_mod[7] + w_mod[5]) % P,
        "w5_over_a7_mod_11": (w_mod[5] * pow(a_mod[7], -1, P)) % P,
        "a11_mod_121": a11_mod_121,
        "a11_plus_24_mod_121": m_full_mod_121,
        "gcd_a11_24": gcd_a11_24,
        "m_prime_mod_121": m_prime_mod_121,
        "v11_m_prime": v11_m_prime,
        "d_act_mod_11": d_act,
    }


def _rot(mask: int, sh: int, p: int = P) -> int:
    cyc_mask = (1 << p) - 1
    inf_part = mask & ~cyc_mask
    low = mask & cyc_mask
    if sh == 0:
        return mask
    return inf_part | (((low << sh) | (low >> (p - sh))) & cyc_mask)


def build_orbits_n12() -> dict[str, Any]:
    """Enumerate all Z_11 orbits on Z_11 union {inf} for layers 2..10."""
    all_orbit_sizes_eq_11 = True
    layer_orbits: dict[int, list[dict[str, Any]]] = {}
    for m in range(2, N - 1):
        seen: set[int] = set()
        orbs: list[dict[str, Any]] = []
        for comb in itertools.combinations(range(N), m):
            mk = sum(1 << x for x in comb)
            if mk in seen:
                continue
            rots = tuple(dict.fromkeys(_rot(mk, sh) for sh in range(P)))
            if len(rots) != P:
                all_orbit_sizes_eq_11 = False
            seen.update(rots)
            rep = min(rots)
            is_si = all((rep & r) != 0 for r in rots)
            has_inf = bool(rep & INF_BIT)
            orbs.append({"rep": rep, "rots": rots, "size": m, "si": is_si, "inf": has_inf})
        _require(len(seen) == math.comb(N, m), f"Orbit partition incomplete at layer {m}")
        _require(len(orbs) == math.comb(N, m) // P, f"Unexpected orbit count at layer {m}")
        orbs.sort(key=lambda o: o["rep"])
        layer_orbits[m] = orbs
    _require(all_orbit_sizes_eq_11, "Found an orbit of size != 11 in layers 2..10")
    return layer_orbits


def run_method_a(layer_orbits: dict[int, list[dict[str, Any]]]) -> dict[str, Any]:
    """Method A: 11-cycle orbit reduction + I(G_A, -1) independence-polynomial recurrence."""
    counts = {}
    for m in (3, 4, 5):
        orbs = layer_orbits[m]
        si = [o for o in orbs if o["si"]]
        counts[str(m)] = {
            "all": len(orbs),
            "self_intersecting": len(si),
            "through_inf": sum(1 for o in si if o["inf"]),
            "avoiding_inf": sum(1 for o in si if not o["inf"]),
        }
    _require(
        counts == {
            "3": {"all": 20, "self_intersecting": 5, "through_inf": 5, "avoiding_inf": 0},
            "4": {"all": 45, "self_intersecting": 25, "through_inf": 15, "avoiding_inf": 10},
            "5": {"all": 72, "self_intersecting": 67, "through_inf": 30, "avoiding_inf": 37},
        },
        f"Unexpected orbit counts: {counts}",
    )

    si3 = [o for o in layer_orbits[3] if o["si"]]
    si4 = [o for o in layer_orbits[4] if o["si"]]
    si5 = [o for o in layer_orbits[5] if o["si"]]
    all3 = layer_orbits[3]
    all4 = layer_orbits[4]
    all5 = layer_orbits[5]

    # Separate SI lower orbits (layers 3 and 4)
    low_orbs = si3 + si4
    n_low = len(low_orbs)
    _require(n_low == 30, f"Expected 30 SI lower orbits in layers 3-4, got {n_low}")

    # Verify every non-SI 5-orbit contains no SI 3-orbit or SI 4-orbit
    non_si5 = [o for o in all5 if not o["si"]]
    _require(len(non_si5) == 5, f"Expected 5 non-SI 5-orbits, got {len(non_si5)}")
    for o5 in non_si5:
        for ol in low_orbs:
            _require(not any((o5["rep"] & r) == r for r in ol["rots"]), "Non-SI 5-orbit contained an SI lower orbit")

    # Cross-intersection among low_orbs
    low_compat = [0] * n_low
    for i in range(n_low):
        ri = low_orbs[i]["rep"]
        cm = 0
        for j in range(n_low):
            if i != j and all((ri & rj) != 0 for rj in low_orbs[j]["rots"]):
                cm |= 1 << j
        low_compat[i] = cm

    # Upper-shadow masks of each low_orb into all3, all4, all5 (and verify shadow into all5 sits inside si5)
    all5_to_si5 = {}
    for idx_s, o5 in enumerate(si5):
        all5_to_si5[o5["rep"]] = idx_s

    sh3 = [0] * n_low
    sh4 = [0] * n_low
    sh5_all = [0] * n_low
    sh5_si = [0] * n_low
    compat5 = [0] * n_low
    for i, ol in enumerate(low_orbs):
        rots = ol["rots"]
        sh3[i] = sum(1 << j for j, o in enumerate(all3) if any((o["rep"] & r) == r for r in rots))
        sh4[i] = sum(1 << j for j, o in enumerate(all4) if any((o["rep"] & r) == r for r in rots))
        m5a = 0
        m5s = 0
        for j, o in enumerate(all5):
            if any((o["rep"] & r) == r for r in rots):
                m5a |= 1 << j
                _require(o["si"], "Upper 5-shadow hit non-SI 5-orbit")
                m5s |= 1 << all5_to_si5[o["rep"]]
        sh5_all[i] = m5a
        sh5_si[i] = m5s
        ri = ol["rep"]
        compat5[i] = sum(1 << j for j, o5 in enumerate(si5) if all((ri & r5) != 0 for r5 in o5["rots"]))

    # Conflict graph edges on si5 (two 5-orbits conflict iff some rotates are disjoint)
    n_si5 = len(si5)
    all_si5_mask = (1 << n_si5) - 1
    conf5 = [0] * n_si5
    for i in range(n_si5):
        ri = si5[i]["rep"]
        cm = 0
        for j in range(n_si5):
            if i != j and any((ri & rj) == 0 for rj in si5[j]["rots"]):
                cm |= 1 << j
        conf5[i] = cm

    # Verify which vertices of si5 are actually involved in any conflict (inf-containing 5-orbits are isolated!)
    inf5_mask = sum(1 << j for j, o5 in enumerate(si5) if o5["inf"])
    noinf5_mask = all_si5_mask ^ inf5_mask
    _require(inf5_mask.bit_count() == 30 and noinf5_mask.bit_count() == 37, "5-orbit split mismatch")
    for j in range(n_si5):
        if (inf5_mask >> j) & 1:
            _require(conf5[j] & inf5_mask == 0, "Two inf 5-orbits conflicted")

    memo: dict[int, int] = {0: 1}
    # Precompute bitmask -> index table for fast iteration
    bit_to_idx = {1 << i: i for i in range(n_si5)}

    def indep_poly_neg1(mask: int) -> int:
        res = memo.get(mask)
        if res is not None:
            return res
        # Check for any isolated vertex; simultaneously pick a max-degree vertex to branch on
        best_v = -1
        best_deg = -1
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            v = bit_to_idx[lsb]
            deg = (conf5[v] & mask).bit_count()
            if deg == 0:
                memo[mask] = 0
                return 0
            if deg > best_deg:
                best_deg = deg
                best_v = v
            tmp ^= lsb
        v_bit = 1 << best_v
        val = (indep_poly_neg1(mask ^ v_bit) - indep_poly_neg1(mask & ~(v_bit | conf5[best_v]))) % P
        memo[mask] = val
        return val

    # Precompute powers mod 11 (a_m^10 == 1)
    pow3 = [pow(3, e, P) for e in range(256)]
    pow8 = [pow(8, e, P) for e in range(64)]
    pow9 = [pow(9, e, P) for e in range(256)]

    # Dynamically enumerate ALL compatible subsets A of low_orbs (no hardcoding of no-inf counts!)
    by_noinf_count: dict[int, dict[str, int]] = defaultdict(lambda: {"configs": 0, "nonzero": 0, "sum_mod_11": 0})
    is_noinf_low = [not o["inf"] for o in low_orbs]

    # Split low_orbs into inf-containing (first 20) and avoiding-inf (last 10) for clarity
    def dfs_low(
        idx: int,
        allowed: int,
        sz: int,
        n_noinf: int,
        m_sh3: int,
        m_sh4: int,
        m_sh5: int,
        m_c5: int,
    ) -> None:
        if idx == n_low:
            rec = by_noinf_count[n_noinf]
            rec["configs"] += 1
            # Every 5-orbit in m_sh5 is guaranteed compatible with A
            _require((m_sh5 & ~m_c5) == 0, "Shadow 5-orbit not compatible with A")
            g_mask = m_c5 & ~m_sh5
            # Quick isolated-vertex filter via precomputed conflict masks before calling memo
            ip = indep_poly_neg1(g_mask)
            if ip:
                rec["nonzero"] += 1
                b3 = m_sh3.bit_count()
                b4 = m_sh4.bit_count()
                b5 = m_sh5.bit_count()
                term = (pow8[sz] * pow3[20 - b3 + b5] * pow9[45 - b4 + 72 - b5] * ip) % P
                rec["sum_mod_11"] = (rec["sum_mod_11"] + term) % P
            return

        # Skip idx
        dfs_low(idx + 1, allowed, sz, n_noinf, m_sh3, m_sh4, m_sh5, m_c5)
        # Include idx if compatible with all previously chosen elements
        if (allowed >> idx) & 1:
            dfs_low(
                idx + 1,
                allowed & low_compat[idx],
                sz + 1,
                n_noinf + (1 if is_noinf_low[idx] else 0),
                m_sh3 | sh3[idx],
                m_sh4 | sh4[idx],
                m_sh5 | sh5_si[idx],
                m_c5 & compat5[idx],
            )

    dfs_low(0, (1 << n_low) - 1, 0, 0, 0, 0, 0, all_si5_mask)

    _require(sorted(by_noinf_count) == [0, 1], f"Unexpected avoiding-inf 4-orbit counts: {sorted(by_noinf_count)}")
    r0 = by_noinf_count[0]
    r1 = by_noinf_count[1]
    _require(r0["configs"] == 1_048_576, f"Expected 1,048,576 inf-only configs, got {r0['configs']}")
    _require(r0["nonzero"] == 955_908, f"Expected 955,908 nonzero inf-only evals, got {r0['nonzero']}")
    _require(r0["sum_mod_11"] == 6, f"Expected inf-only sum 6 mod 11, got {r0['sum_mod_11']}")
    _require(r1["configs"] == 10 and r1["nonzero"] == 10 and r1["sum_mod_11"] == 8, f"Unexpected no-inf row: {r1}")
    total_sum = (r0["sum_mod_11"] + r1["sum_mod_11"]) % P
    _require(total_sum == 3, f"Expected Method A d_inact == 3 mod 11, got {total_sum}")

    return {
        "orbit_counts": counts,
        "non_si_5_orbits_count": len(non_si5),
        "non_si_5_orbits_contain_no_si_lower_orbit": True,
        "all_layer_2_to_10_orbits_have_size_11": True,
        "inf_only_lower_configs": r0["configs"],
        "inf_only_nonzero_poly_evals": r0["nonzero"],
        "inf_only_sum_mod_11": r0["sum_mod_11"],
        "one_avoiding_inf_lower_configs": r1["configs"],
        "one_avoiding_inf_nonzero_poly_evals": r1["nonzero"],
        "one_avoiding_inf_sum_mod_11": r1["sum_mod_11"],
        "total_lower_configs": r0["configs"] + r1["configs"],
        "total_nonzero_poly_evals": r0["nonzero"] + r1["nonzero"],
        "memoized_graph_states": len(memo),
        "d_inact_mod_11": total_sum,
    }


def run_method_b(layer_orbits: dict[int, list[dict[str, Any]]]) -> dict[str, Any]:
    """Method B: Independent centered-orbit cancellation (30 SI 5-orbits through inf)."""
    all3 = layer_orbits[3]
    all4 = layer_orbits[4]
    all5 = layer_orbits[5]
    all5_idx = {o["rep"]: i for i, o in enumerate(all5)}

    c5 = [o for o in all5 if o["si"] and o["inf"]]  # 30 centered 5-orbits
    l_inf = [o for o in all3 if o["si"] and o["inf"]] + [o for o in all4 if o["si"] and o["inf"]]  # 20
    l_noinf = [o for o in all4 if o["si"] and not o["inf"]] + [o for o in all5 if o["si"] and not o["inf"]]  # 47
    _require(len(c5) == 30 and len(l_inf) == 20 and len(l_noinf) == 47, "Method B partition mismatch")
    _require(sum(1 for o in all3 if o["si"] and not o["inf"]) == 0, "Expected 0 SI 3-orbits avoiding inf")

    n_c5 = len(c5)
    n_inf = len(l_inf)
    n_noinf = len(l_noinf)
    all_c5_mask = (1 << n_c5) - 1
    c5_bit_to_idx = {1 << i: i for i in range(n_c5)}

    # Compatibility inside l_noinf
    noinf_compat = [0] * n_noinf
    for i in range(n_noinf):
        ri = l_noinf[i]["rep"]
        noinf_compat[i] = sum(
            1 << j for j in range(n_noinf) if i != j and all((ri & rj) != 0 for rj in l_noinf[j]["rots"])
        )

    # Compatibility of l_noinf with l_inf and c5
    noinf_compat_inf = [
        sum(1 << j for j, oi in enumerate(l_inf) if all((on["rep"] & ri) != 0 for ri in oi["rots"]))
        for on in l_noinf
    ]
    noinf_compat_c5 = [
        sum(1 << j for j, oc in enumerate(c5) if all((on["rep"] & rc) != 0 for rc in oc["rots"]))
        for on in l_noinf
    ]

    # Shadow masks of l_inf into c5, all3, all4, all5
    inf_sh_c5 = [
        sum(1 << j for j, oc in enumerate(c5) if any((oc["rep"] & r) == r for r in oi["rots"]))
        for oi in l_inf
    ]
    inf_sh3 = [
        sum(1 << j for j, o in enumerate(all3) if any((o["rep"] & r) == r for r in oi["rots"]))
        for oi in l_inf
    ]
    inf_sh4 = [
        sum(1 << j for j, o in enumerate(all4) if any((o["rep"] & r) == r for r in oi["rots"]))
        for oi in l_inf
    ]
    inf_sh5 = [
        sum(1 << j for j, o in enumerate(all5) if any((o["rep"] & r) == r for r in oi["rots"]))
        for oi in l_inf
    ]

    # Shadow masks of l_noinf into all4, all5 (all3 is impossible since size >= 4; c5 is impossible since no inf!)
    noinf_sh4 = [
        sum(1 << j for j, o in enumerate(all4) if any((o["rep"] & r) == r for r in on["rots"]))
        for on in l_noinf
    ]
    noinf_sh5 = [0] * n_noinf
    for i, on in enumerate(l_noinf):
        m5 = sum(1 << j for j, o in enumerate(all5) if any((o["rep"] & r) == r for r in on["rots"]))
        noinf_sh5[i] = m5
        if on["size"] == 5:
            _require(m5 == (1 << all5_idx[on["rep"]]), "5-orbit shadow must be itself")

    # Verify whether a 4-orbit avoiding inf can sit inside a 5-orbit through inf: YES! {a,b,c,d} subset {a,b,c,d,inf}!
    noinf_sh_c5 = [
        sum(1 << j for j, oc in enumerate(c5) if any((oc["rep"] & r) == r for r in on["rots"]))
        for on in l_noinf
    ]
    noinf_w = [8 if on["size"] == 4 else 2 for on in l_noinf]

    # Verify every pair in c5 is mutually compatible and every pair in (l_inf x c5) is compatible
    for i in range(n_c5):
        for j in range(i + 1, n_c5):
            _require(all((c5[i]["rep"] & r) != 0 for r in c5[j]["rots"]), "c5 pair not compatible")

    # For each c5 element y, which l_inf orbits cover y?
    c5_coverers = [
        sum(1 << i for i in range(n_inf) if (inf_sh_c5[i] >> y) & 1)
        for y in range(n_c5)
    ]

    # Weight powers mod 11
    pow3 = [pow(3, e, P) for e in range(256)]
    pow8 = [pow(8, e, P) for e in range(64)]
    pow9 = [pow(9, e, P) for e in range(256)]

    # Exact set-cover DFS over B subset U_inf covering req_c5 = E5(K) \ shadow_c5(K)
    # Using exact cover branching on an uncovered c5 element with fewest available coverers
    inf_bit_to_idx = {1 << i: i for i in range(n_inf)}

    def sum_covers(
        req_c5: int,
        avail_inf: int,
        chosen_sz: int,
        m_sh3: int,
        m_sh4: int,
        m_sh5: int,
        e5_cnt: int,
    ) -> int:
        if req_c5 == 0:
            # All remaining elements of avail_inf are completely free to include or exclude!
            # Wait: including an extra element of avail_inf can STILL block additional upper orbits in all3/all4/all5!
            # So we sum over all subsets of avail_inf (typically very small, or recursive).
            if avail_inf == 0:
                b3 = m_sh3.bit_count()
                b4 = m_sh4.bit_count()
                b5 = m_sh5.bit_count()
                return (pow8[chosen_sz] * pow3[20 - b3 + e5_cnt] * pow9[45 - b4 + 72 - b5]) % P
            lsb = avail_inf & -avail_inf
            i = inf_bit_to_idx[lsb]
            rest = avail_inf ^ lsb
            s0 = sum_covers(0, rest, chosen_sz, m_sh3, m_sh4, m_sh5, e5_cnt)
            s1 = sum_covers(0, rest, chosen_sz + 1, m_sh3 | inf_sh3[i], m_sh4 | inf_sh4[i], m_sh5 | inf_sh5[i], e5_cnt)
            return (s0 + s1) % P

        # Pick uncovered y in req_c5 with minimum number of available coverers in avail_inf
        best_cov = 0
        best_cnt = n_inf + 1
        tmp = req_c5
        while tmp:
            lsb = tmp & -tmp
            y = c5_bit_to_idx[lsb]
            cov = c5_coverers[y] & avail_inf
            cnt = cov.bit_count()
            if cnt == 0:
                return 0
            if cnt < best_cnt:
                best_cnt = cnt
                best_cov = cov
                if cnt == 1:
                    break
            tmp ^= lsb

        # Partition by the first included element of best_cov
        total = 0
        cur_avail = avail_inf
        tmp = best_cov
        while tmp:
            lsb = tmp & -tmp
            i = inf_bit_to_idx[lsb]
            cur_avail ^= lsb
            total += sum_covers(
                req_c5 & ~inf_sh_c5[i],
                cur_avail,
                chosen_sz + 1,
                m_sh3 | inf_sh3[i],
                m_sh4 | inf_sh4[i],
                m_sh5 | inf_sh5[i],
                e5_cnt,
            )
            tmp ^= lsb
        return total % P

    # Wait: for fast exact enumeration of K subset l_noinf, also check |K|=0 via fast bitmask or sum_covers!
    # Check: when K=empty, every y in c5 is in req_c5; each 4-orbit through inf covers 1? No, covers 6 or 7 of c5!
    residue_by_k: dict[int, int] = defaultdict(int)
    k_configs_by_size: dict[int, int] = defaultdict(int)

    def dfs_noinf(
        start: int,
        allowed: int,
        k_sz: int,
        w_prod: int,
        u_inf: int,
        e5_mask: int,
        sh_c5: int,
        m_sh4: int,
        m_sh5: int,
    ) -> None:
        k_configs_by_size[k_sz] += 1
        req_c5 = e5_mask & ~sh_c5
        if req_c5 == 0 or (u_inf != 0):
            val = sum_covers(req_c5, u_inf, 0, 0, m_sh4, m_sh5, e5_mask.bit_count())
            if val:
                residue_by_k[k_sz] = (residue_by_k[k_sz] + w_prod * val) % P

        rem = allowed >> start
        idx = start
        while rem:
            if rem & 1:
                new_e5 = e5_mask & noinf_compat_c5[idx]
                new_u = u_inf & noinf_compat_inf[idx]
                dfs_noinf(
                    idx + 1,
                    allowed & noinf_compat[idx],
                    k_sz + 1,
                    (w_prod * noinf_w[idx]) % P,
                    new_u,
                    new_e5,
                    sh_c5 | noinf_sh_c5[idx],
                    m_sh4 | noinf_sh4[idx],
                    m_sh5 | noinf_sh5[idx],
                )
            rem >>= 1
            idx += 1

    dfs_noinf(0, (1 << n_noinf) - 1, 0, 1, (1 << n_inf) - 1, all_c5_mask, 0, 0, 0)

    max_k = max(k_configs_by_size)
    table = {str(sz): residue_by_k.get(sz, 0) % P for sz in range(max_k + 1)}
    cfg_table = {str(sz): k_configs_by_size.get(sz, 0) for sz in range(max_k + 1)}
    total_sum = sum(residue_by_k.values()) % P
    _require(total_sum == 3, f"Expected Method B d_inact == 3 mod 11, got {total_sum}")
    expected_table = {
        "0": 3, "1": 0, "2": 8, "3": 4, "4": 3, "5": 5, "6": 2,
        "7": 10, "8": 8, "9": 7, "10": 7, "11": 5, "12": 7,
    }
    _require(table == expected_table, f"Method B size-by-size table mismatch: {table}")

    return {
        "centered_5_orbits_count": n_c5,
        "inf_lower_3_4_orbits_count": n_inf,
        "avoiding_inf_lower_4_5_orbits_count": n_noinf,
        "max_avoiding_inf_subset_size": max_k,
        "total_avoiding_inf_compatible_subsets": sum(k_configs_by_size.values()),
        "configs_by_avoiding_inf_size": cfg_table,
        "residue_mod_11_by_avoiding_inf_size": table,
        "d_inact_mod_11": total_sum,
    }


def _literal_d_inact_mod_p(n: int, a_mod: dict[int, int], p: int) -> int:
    """Literal brute force over all intersecting families in layers 2..n-2 of [n]."""
    sets = [
        (m, sum(1 << x for x in comb))
        for m in range(2, n - 1)
        for comb in itertools.combinations(range(n), m)
    ]
    k = len(sets)
    w = [(a_mod[m] - 1) % p for m, _ in sets]
    compat = [sum(1 << j for j in range(k) if (sets[i][1] & sets[j][1]) != 0) for i in range(k)]

    total = 0

    def rec(idx: int, allowed: int, prod: int) -> None:
        nonlocal total
        if idx == k:
            total = (total + prod) % p
            return
        rec(idx + 1, allowed, prod)
        if ((allowed >> idx) & 1) and w[idx] != 0:
            rec(idx + 1, allowed & compat[idx], (prod * w[idx]) % p)

    rec(0, (1 << k) - 1, 1)
    return total


def _orbit_ip_lemma_n6_p5(a_mod: dict[int, int]) -> int:
    """Apply orbit-reduction + a_{n-s} + a_s - 1 == 0 (mod p) lemma at n=6, p=5, s=2."""
    p, n = 5, 6
    _require((a_mod[3] - 1) % p == 0, "Need w_3 = 0 mod 5")
    _require((a_mod[4] + a_mod[2] - 1) % p == 0, "Need a_4 + w_2 = 0 mod 5")
    _require(a_mod[4] % p != 0, "Need a_4 != 0 mod 5")
    # Z_5 orbits on Z_5 union {inf} for layer 2 (size 2; complementary layer 4)
    seen: set[int] = set()
    orbs2: list[tuple[int, tuple[int, ...]]] = []
    for comb in itertools.combinations(range(n), 2):
        mk = sum(1 << x for x in comb)
        if mk in seen:
            continue
        rots = tuple(dict.fromkeys(_rot(mk, sh, p=p) for sh in range(p)))
        _require(len(rots) == p, "Expected orbit size 5")
        seen.update(rots)
        orbs2.append((min(rots), rots))
    si2 = [(rep, rots) for rep, rots in orbs2 if all((rep & r) != 0 for r in rots)]
    # Conflict graph on si2
    ns = len(si2)
    conf = [
        sum(1 << j for j in range(ns) if i != j and any((si2[i][0] & r) == 0 for r in si2[j][1]))
        for i in range(ns)
    ]

    def ip_neg1(mask: int) -> int:
        if mask == 0:
            return 1
        lsb = mask & -mask
        v = lsb.bit_length() - 1
        if (conf[v] & mask) == 0:
            return 0
        return (ip_neg1(mask ^ lsb) - ip_neg1(mask & ~(lsb | conf[v]))) % p

    return (pow(a_mod[4], len(orbs2), p) * ip_neg1((1 << ns) - 1)) % p


def run_toy_sanity_checks() -> dict[str, Any]:
    """Verify orbit-reduction + I(G_A, -1) lemma against literal brute force on (n=4, p=3) and (n=6, p=5)."""
    # (n=4, p=3): middle layer 2 only; test orbit reduction on Z_3 union {inf} across all a_2 mod 3
    p3_trials = []
    for a2 in range(3):
        lit = _literal_d_inact_mod_p(4, {2: a2}, 3)
        # Orbits of 2-subsets of Z_3 union {inf}: 1 SI orbit through inf, 1 SI orbit avoiding inf (pair of 2-sets in Z_3 always meets!)
        seen: set[int] = set()
        orbs = []
        for comb in itertools.combinations(range(4), 2):
            mk = sum(1 << x for x in comb)
            if mk in seen:
                continue
            rots = tuple(dict.fromkeys(_rot(mk, sh, p=3) for sh in range(3)))
            seen.update(rots)
            orbs.append((min(rots), rots))
        si = [(rep, rots) for rep, rots in orbs if all((rep & r) != 0 for r in rots)]
        w2 = (a2 - 1) % 3
        orb_sum = 0
        for sub in range(1 << len(si)):
            ok = True
            for i in range(len(si)):
                if (sub >> i) & 1:
                    for j in range(i + 1, len(si)):
                        if ((sub >> j) & 1) and any((si[i][0] & r) == 0 for r in si[j][1]):
                            ok = False
                            break
                if not ok:
                    break
            if ok:
                orb_sum = (orb_sum + pow(w2, sub.bit_count(), 3)) % 3
        _require(lit == orb_sum, f"(4,3) mismatch at a2={a2}: {lit} != {orb_sum}")
        p3_trials.append({"a2": a2, "d_inact_mod_3": lit})

    # (n=6, p=5): exact complementary-layer cancellation with s=2, w_3=0, a_4 + a_2 - 1 == 0 (mod 5)
    # Test ALL 4 nonzero values of a_4 mod 5, AND verify general (non-cancelling) orbit reduction with a_3=1 on all 25 pairs
    p5_cancel_trials = []
    for a4 in range(1, 5):
        a2 = (1 - a4) % 5
        am = {2: a2, 3: 1, 4: a4}
        lit = _literal_d_inact_mod_p(6, am, 5)
        lem = _orbit_ip_lemma_n6_p5(am)
        _require(lit == lem, f"(6,5) cancel mismatch at {am}: {lit} != {lem}")
        p5_cancel_trials.append({"a2": a2, "a3": 1, "a4": a4, "d_inact_mod_5": lit})

    # Also test a nontrivial general (non-cancelling) random sample of 12 arbitrary (a_2, a_3, a_4) on (6, 5)
    # verifying orbit reduction matches literal brute force!
    # Wait: (6, 5) has C(6,2)+C(6,3)+C(6,4) = 50 sets -> full literal 2^50 is huge, so test n=6 with a_3=1 (30 sets, fast!)
    # and n=5 with a_2, a_3 on p=5 (20 sets, instant!).
    # Wait: above _literal_d_inact_mod_p(6, am, 5) with a_3=1 had w_3=0 so only 30 sets (very fast with compat pruning!).
    # Let's also verify a_4 + w_2 != 0 with a_3 = 1 on (6, 5) directly via orbit reduction vs literal brute force (4 random cases).
    seen2: set[int] = set()
    orbs2 = []
    for comb in itertools.combinations(range(6), 2):
        mk = sum(1 << x for x in comb)
        if mk in seen2:
            continue
        rots = tuple(dict.fromkeys(_rot(mk, sh, p=5) for sh in range(5)))
        seen2.update(rots)
        orbs2.append((min(rots), rots))
    si2 = [o for o in orbs2 if all((o[0] & r) != 0 for r in o[1])]
    p5_general_trials = []
    for a2, a4 in ((0, 3), (1, 4), (4, 3), (3, 1)):
        am = {2: a2, 3: 1, 4: a4}
        lit = _literal_d_inact_mod_p(6, am, 5)
        w2 = (a2 - 1) % 5
        orb_sum = 0
        for sub in range(1 << len(si2)):
            ok = True
            for i in range(len(si2)):
                if (sub >> i) & 1:
                    for j in range(i + 1, len(si2)):
                        if ((sub >> j) & 1) and any((si2[i][0] & r) == 0 for r in si2[j][1]):
                            ok = False
                            break
                if not ok:
                    break
            if ok:
                cnt = sub.bit_count()
                orb_sum = (orb_sum + pow(w2, cnt, 5) * pow(a4, len(orbs2) - cnt, 5)) % 5
        _require(lit == orb_sum, f"(6,5) general mismatch at {am}: {lit} != {orb_sum}")
        p5_general_trials.append({"a2": a2, "a3": 1, "a4": a4, "d_inact_mod_5": lit})

    # Also test (n=4, p=2) is trivial; test (n=5, p=5) orbit reduction on Z_5 across 5 arbitrary (a2, a3) pairs!
    seen5: dict[int, list[tuple[int, tuple[int, ...]]]] = {2: [], 3: []}
    for m in (2, 3):
        sc: set[int] = set()
        for comb in itertools.combinations(range(5), m):
            mk = sum(1 << x for x in comb)
            if mk in sc:
                continue
            rots = tuple(dict.fromkeys(_rot(mk, sh, p=5) for sh in range(5)))
            _require(len(rots) == 5, "Expected orbit size 5 on Z_5")
            sc.update(rots)
            seen5[m].append((min(rots), rots))
    # On Z_5, any 2-orbit is NOT SI (since 2*2=4 < 5), so only layer 3 survives (2 orbits, mutually intersecting!).
    si5_2 = [o for o in seen5[2] if all((o[0] & r) != 0 for r in o[1])]
    _require(len(si5_2) == 0 and len(seen5[3]) == 2, "Unexpected Z_5 orbits")
    p5_n5_trials = []
    for a2, a3 in ((4, 2), (0, 4), (0, 3), (2, 1), (3, 4)):
        lit = _literal_d_inact_mod_p(5, {2: a2, 3: a3}, 5)
        orb_sum = pow(a3, 2, 5)
        _require(lit == orb_sum, f"(5,5) mismatch at {(a2, a3)}: {lit} != {orb_sum}")
        p5_n5_trials.append({"a2": a2, "a3": a3, "d_inact_mod_5": lit})

    # Test the I(G_A, -1) lemma with a nontrivial NON-EMPTY conflict graph G_A (no isolated vertices) on random graphs!
    rng_g = random.Random(1105)
    ip_checks = 0
    ip_nonzero = 0
    for nv in range(1, 9):
        for _ in range(15):
            adj = [0] * nv
            for i in range(nv):
                for j in range(i + 1, nv):
                    if rng_g.random() < 0.45:
                        adj[i] |= 1 << j
                        adj[j] |= 1 << i
            a_up = rng_g.randrange(1, P)
            w_lo = (P - a_up) % P
            direct = 0
            for sub in range(1 << nv):
                ind = True
                for i in range(nv):
                    if ((sub >> i) & 1) and (adj[i] & sub):
                        ind = False
                        break
                if ind:
                    k_s = sub.bit_count()
                    direct = (direct + pow(w_lo, k_s, P) * pow(a_up, nv - k_s, P)) % P

            # Recurrence
            def _ip(mk: int, _adj: list[int] = adj) -> int:
                if mk == 0:
                    return 1
                lsb = mk & -mk
                v = lsb.bit_length() - 1
                if (_adj[v] & mk) == 0:
                    return 0
                return (_ip(mk ^ lsb) - _ip(mk & ~(lsb | _adj[v]))) % P

            via_ip = (pow(a_up, nv, P) * _ip((1 << nv) - 1)) % P
            _require(direct == via_ip, f"IP recurrence mismatch at nv={nv}")
            if direct != 0:
                ip_nonzero += 1
            ip_checks += 1
    _require(ip_nonzero > 0, "Expected at least one nonzero abstract conflict-graph check")

    return {
        "n4_p3_all_a2_trials": p3_trials,
        "n6_p5_cancellation_lemma_trials": p5_cancel_trials,
        "n6_p5_general_w3_zero_trials": p5_general_trials,
        "n5_p5_all_layers_trials": p5_n5_trials,
        "abstract_conflict_graph_ip_checks": ip_checks,
        "abstract_conflict_graph_ip_nonzero": ip_nonzero,
        "all_exact_match": True,
    }


def _default_out() -> Path:
    return Path(os.environ.get("TEMP") or tempfile.gettempdir()) / "results_n12_k2_mod11_replay.json"


def main(argv: list[str] | None = None) -> int:
    if not __debug__:
        raise RuntimeError("Optimized execution (python -O) is disabled for proof verification.")
    parser = argparse.ArgumentParser(description="Verify D_{12}(2) not in Z via 11-cycle orbit reduction.")
    parser.add_argument("--out", type=Path, default=_default_out(), help="Output JSON path (defaults to temp dir).")
    parser.add_argument(
        "--write-frozen",
        action="store_true",
        help="Explicitly write deterministic output to data/results_n12_k2_mod11.json.",
    )
    args = parser.parse_args(argv)
    out_path = FROZEN_OUT if args.write_frozen else args.out
    _reject_locked_out(out_path, allow_target=FROZEN_OUT if args.write_frozen else None)

    arith = verify_arithmetic()
    layer_orbits = build_orbits_n12()
    method_a = run_method_a(layer_orbits)
    method_b = run_method_b(layer_orbits)
    _require(
        method_a["d_inact_mod_11"] == method_b["d_inact_mod_11"] == 3,
        f"Method A/B disagreement: {method_a['d_inact_mod_11']} vs {method_b['d_inact_mod_11']}",
    )
    delta_mod_11 = (method_a["d_inact_mod_11"] - arith["d_act_mod_11"]) % P
    _require(delta_mod_11 == 10, f"Expected Delta(12, 2) == 10 mod 11, got {delta_mod_11}")

    toy = run_toy_sanity_checks()

    payload: dict[str, Any] = {
        "schema_version": "1.0",
        "target": "D_{12}(2) not in Z (O_{2,12})",
        "pair": [12, 2],
        "orbit_notation": "O_{2,12}",
        "prime_modulus": 11,
        "proved_D12_2_not_in_Z": True,
        "homonym_firewall_aligned": True,
        "non_materialization_compliant": True,
        "arithmetic": arith,
        "method_a_independence_polynomial": method_a,
        "method_b_centered_orbit_cancellation": method_b,
        "conclusion": {
            "d_inact_mod_11": 3,
            "d_act_mod_11": 4,
            "delta_mod_11": delta_mod_11,
            "methods_agree": True,
            "divides_m_prime": True,
            "m_prime_divides_delta": False,
        },
        "toy_sanity_checks": toy,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    txt = json.dumps(payload, indent=2, sort_keys=False, allow_nan=False) + "\n"
    out_path.write_bytes(txt.encode("utf-8"))
    print(
        f"[PROVED] D_{{12}}(2) not in Z! Delta(12, 2) = {delta_mod_11} (mod 11); "
        f"Method A = {method_a['d_inact_mod_11']} ({method_a['memoized_graph_states']} memo states), "
        f"Method B = {method_b['d_inact_mod_11']}; saved {out_path} ({len(txt)} bytes).",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
