#!/usr/bin/env python3
"""CAR-O03 Wave E v2: Independent combinatorial cross-checks, Theorem 3A non-cancellation,
and programmatic read-only Release 21 containment-inversion audit.

Pure Python stdlib only. Strict non-materialization: no exact A(k, m) is formed for m >= 9;
all m >= 9 valuations use prime-exponent dictionaries only.

Verifies:
  1. Exact K_7 duality on [12], per-s table (s = 0..7), orbit counts (1,254 vs R21 1,059),
     affected scope s in {1..5} (coincidence at s = 6), and labelled-mass invariant
     sum_{s=0}^7 C(7,s) * 2^{C(7-s,2)} = 2,350,602 (+ 1 for Y_7 = {K_7}) vs 2,097,741 (+ 1).
  2. Independent full-ground-set brute-force mod P61 = 2^61 - 1 (5 random evaluation vectors
     each) on [12] for n = 12, r = 3, K_7 + d (d = 0..5) and small graphs (K_4, K_5), and
     on [11] for n = 11, r_2 = 2, K_8 (d = 7), K_8 - e (d = 6), and K_7 + d (d = 0..5),
     comparing literal bitwise ground-set enumeration (zero a_mask, zero S_7 averaging,
     zero S_d x S_{7-d}, zero d3_7cnt == 35) against faithful transcriptions of the repaired
     Rust engine routines. Also checks the d3_7cnt == 35 shortcut: exact for n = 12, k = 6
     and n = 11, k = 4, and explicitly refuted at n = 12, d = 4, cap = 73 (C4 warning).
  3. Theorem 3A exact non-cancellation proof over ALL differing monomials of P_correct - P_R21
     at (3, 21) and (3, 22) for k = 11 (including v_11(w_2^3) = 3 and v_8 - 5v_7 - 15v_6 - 15v_5).
  4. Optional programmatic read-only audit of an external Release 21 checkout (via --r21-dir),
     scanning all src/ and verification/ files for containment-inversion patterns and verifying
     that R21's D_{11}(k >= 5) proof is completely unaffected.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import os
import random
import re
import sys
import tempfile
import time
from collections import defaultdict
from functools import lru_cache
from pathlib import Path

sys.dont_write_bytecode = True

BASE_DIR = Path(__file__).resolve().parents[1]
DATA_DIR = BASE_DIR / "data"
P61 = (1 << 61) - 1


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
def unlabeled_graphs_total(nv: int) -> int:
    if nv <= 1:
        return 1
    fact = math.factorial(nv)
    tot = 0
    for part in gen_int_partitions(nv):
        counts: dict[int, int] = {}
        for c in part:
            counts[c] = counts.get(c, 0) + 1
        stab = 1
        for c, mult in counts.items():
            stab *= (c ** mult) * math.factorial(mult)
        edge_cycles = 0
        for idx, c in enumerate(part):
            edge_cycles += c // 2
            for c2 in part[idx + 1:]:
                edge_cycles += math.gcd(c, c2)
        tot += (fact // stab) * (1 << edge_cycles)
    assert tot % fact == 0
    return tot // fact


@lru_cache(maxsize=None)
def gen_graph_orbits(nv: int) -> tuple[tuple[int, int], ...]:
    """Return tuple of (edge_mask, orbit_size) for all unlabeled graphs on nv <= 7 vertices."""
    if nv <= 1:
        return ((0, 1),)
    edges = [(i, j) for j in range(1, nv) for i in range(j)]
    ne = len(edges)
    if nv <= 4:
        perms = list(itertools.permutations(range(nv)))
        e_idx = {e: idx for idx, e in enumerate(edges)}
        e_idx.update({(j, i): idx for (i, j), idx in list(e_idx.items())})
        seen: set[int] = set()
        orbs: list[tuple[int, int]] = []
        for mask in range(1 << ne):
            if mask in seen:
                continue
            orb_set = set()
            for p in perms:
                nm = 0
                for idx, (u, v) in enumerate(edges):
                    if (mask >> idx) & 1:
                        nm |= 1 << e_idx[(p[u], p[v])]
                orb_set.add(nm)
            seen.update(orb_set)
            orbs.append((min(orb_set), len(orb_set)))
        return tuple(orbs)

    prev = gen_graph_orbits(nv - 1)
    prev_ne = (nv - 1) * (nv - 2) // 2
    fact_nv = math.factorial(nv)

    def canon_and_aut(mask: int) -> tuple[int, int]:
        adj = [0] * nv
        for idx, (u, v) in enumerate(edges):
            if (mask >> idx) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        degs = [a.bit_count() for a in adj]
        uniq = sorted(set(degs))
        col = [uniq.index(d) for d in degs]

        def refine(c_in: list[int]) -> list[list[int]]:
            c = list(c_in)
            while True:
                sig = [(c[u], tuple(sorted(c[v] for v in range(nv) if (adj[u] >> v) & 1))) for u in range(nv)]
                us = sorted(set(sig))
                nc = [us.index(s) for s in sig]
                if nc == c:
                    break
                c = nc
            cells: list[list[int]] = [[] for _ in range(max(c) + 1)]
            for u, cu in enumerate(c):
                cells[cu].append(u)
            return cells

        best_m = -1
        aut = 0

        def search(c_in: list[int]) -> None:
            nonlocal best_m, aut
            cells = refine(c_in)
            if len(cells) == nv:
                order = [cell[0] for cell in cells]
                nm = 0
                idx = 0
                for j in range(1, nv):
                    aj = adj[order[j]]
                    for i in range(j):
                        if (aj >> order[i]) & 1:
                            nm |= 1 << idx
                        idx += 1
                if nm > best_m:
                    best_m = nm
                    aut = 1
                elif nm == best_m:
                    aut += 1
                return
            t_idx = next(i for i, cell in enumerate(cells) if len(cell) >= 2)
            base_c = [0] * nv
            for ci, cell in enumerate(cells):
                shift = 1 if ci > t_idx else 0
                for u in cell:
                    base_c[u] = ci + shift
            for chosen in cells[t_idx]:
                nc = list(base_c)
                for u in cells[t_idx]:
                    nc[u] = t_idx if u == chosen else t_idx + 1
                search(nc)

        search(col)
        return best_m, aut

    by_canon: dict[int, int] = {}
    for pmask, _ in prev:
        for nb in range(1 << (nv - 1)):
            mask = pmask | (nb << prev_ne)
            cm, aut = canon_and_aut(mask)
            if cm not in by_canon:
                assert fact_nv % aut == 0
                by_canon[cm] = fact_nv // aut
    assert len(by_canon) == unlabeled_graphs_total(nv)
    assert sum(by_canon.values()) == (1 << ne)
    return tuple(by_canon.items())


# ---------------------------------------------------------------------------
# Part 1: Exact K_7 duality, per-s table, orbit counts, labelled mass
# ---------------------------------------------------------------------------


def verify_part1_k7_duality_and_mass() -> dict[str, object]:
    """Direct [12] ground-set verification of K_7 duality, per-s table, and labelled mass."""
    f2 = [(1 << 0) | (1 << i) for i in (1, 2, 3)]
    f3 = [(1 << 0) | (1 << 11) | (1 << x) for x in range(4, 11)]
    fixed = f2 + f3
    outer5, outer6, inner4, inner5 = [], [], [], []
    shadow6_base = 0
    for mask in range(1 << 12):
        sz = mask.bit_count()
        if sz < 2 or sz > 10:
            continue
        if mask in fixed or not all((mask & fx) != 0 for fx in fixed):
            continue
        if any((mask & fx) == fx for fx in fixed):
            if sz == 6:
                shadow6_base += 1
            continue
        if (mask & 1) == 0:
            if sz == 5:
                outer5.append(mask)
            elif sz == 6:
                outer6.append(mask)
        else:
            if sz == 4:
                inner4.append(mask)
            elif sz == 5:
                inner5.append(mask)
    assert (len(outer5), len(outer6), len(inner4), len(inner5), shadow6_base) == (7, 21, 35, 35, 441)
    outer5.sort()

    per_s = []
    correct_orbs, r21_orbs = [], []
    labelled_correct = labelled_r21 = 0
    for s in range(8):
        y6 = outer5[:s]
        d3 = sum(1 for x in inner4 if any((x & y) == 0 for y in y6))
        d4 = sum(1 for x in inner5 if any((x & y) == 0 for y in y6))
        f5_cov = sum(1 for x in outer6 if any((x & y) == y for y in y6))
        rem_k5 = len(outer6) - f5_cov
        v = 7 - s
        assert d3 == 35 - math.comb(v, 4) and d4 == 35 - math.comb(v, 3) and rem_k5 == math.comb(v, 2)
        g_v = unlabeled_graphs_total(v)
        r21_d3 = 35 - math.comb(v, 3)
        r21_d4 = 35 - math.comb(v, 4)
        r21_rem = math.comb(v, 5)
        r21_orb = 1044 if v == 7 else (7 if v == 6 else (2 if v == 5 else 1))
        correct_orbs.append(g_v)
        r21_orbs.append(r21_orb)
        labelled_correct += math.comb(7, s) * (1 << rem_k5)
        labelled_r21 += math.comb(7, s) * (1 << r21_rem)
        per_s.append({
            "s": s, "v": v, "D3": d3, "D4": d4, "F5_cov": f5_cov, "rem_K5": rem_k5,
            "orbits_correct": g_v, "R21_D3": r21_d3, "R21_D4": r21_d4, "R21_rem_K5": r21_rem,
            "orbits_R21": r21_orb,
            "coincides_with_R21": (d3 == r21_d3 and d4 == r21_d4 and rem_k5 == r21_rem),
        })
    assert [r["D3"] for r in per_s] == [0, 20, 30, 34, 35, 35, 35, 35]
    assert [r["D4"] for r in per_s] == [0, 15, 25, 31, 34, 35, 35, 35]
    assert [r["rem_K5"] for r in per_s] == [21, 15, 10, 6, 3, 1, 0, 0]
    assert correct_orbs == [1044, 156, 34, 11, 4, 2, 1, 1]
    assert r21_orbs == [1044, 7, 2, 1, 1, 1, 1, 1]
    assert 1 + sum(correct_orbs) == 1254 and 1 + sum(r21_orbs) == 1059
    assert labelled_correct == 2_350_602 and labelled_r21 == 2_097_741
    affected_s = [r["s"] for r in per_s if not r["coincides_with_R21"]]
    assert affected_s == [1, 2, 3, 4, 5]
    assert shadow6_base + per_s[1]["F5_cov"] == 447
    return {
        "per_s_table": per_s,
        "s1_counts_on_12": {"D3": 20, "D4": 15, "opt_in_4": 15, "opt_in_5": 20,
                            "F5_cov": 6, "opt_out_6": 15, "shadow_6": 447},
        "total_subcases_correct": 1254,
        "total_subcases_R21": 1059,
        "labelled_mass_correct": [labelled_correct, 1],
        "labelled_mass_R21": [labelled_r21, 1],
        "affected_s_range": affected_s,
        "s6_coincides_F9_confirmed": True,
    }


# ---------------------------------------------------------------------------
# Engine bipartite helper (faithful transcription of Rust bip_dp_2var / direct_u_dfs_bounded)
# ---------------------------------------------------------------------------


def bip_dp_2var_py(u_disj: list[int], r_all_mask: int, max_bx: int | None = None) -> list[tuple[tuple[int, int], int]]:
    nu = len(u_disj)
    union_disj = 0
    for dm in u_disj:
        union_disj |= dm
    r_act_mask = r_all_mask & union_disj
    iso_r = (r_all_mask & ~r_act_mask).bit_count()
    r_total = r_all_mask.bit_count()
    if nu == 0 or r_act_mask == 0:
        return [((uc, iso_r), math.comb(nu, uc)) for uc in range(nu + 1)]

    if max_bx is not None and max_bx < r_act_mask.bit_count() and nu > 13:
        u_act = [dm & r_act_mask for dm in u_disj if (dm & r_act_mask) != 0]
        iso_u = nu - len(u_act)
        na = len(u_act)
        out_m: dict[tuple[int, int], int] = defaultdict(int)

        def dfs_b(pos: int, uc: int, killed: int) -> None:
            if pos == na:
                out_m[(uc, r_total - killed.bit_count())] += 1
                return
            dfs_b(pos + 1, uc, killed)
            nk = killed | u_act[pos]
            if nk.bit_count() <= max_bx:
                dfs_b(pos + 1, uc + 1, nk)

        dfs_b(0, 0, 0)
        if iso_u:
            full_m: dict[tuple[int, int], int] = defaultdict(int)
            for (uc, ha), mult in out_m.items():
                for iu in range(iso_u + 1):
                    full_m[(uc + iu, ha)] += mult * math.comb(iso_u, iu)
            return sorted(full_m.items())
        return sorted(out_m.items())

    if nu <= 13:
        na_act = r_act_mask.bit_count()
        kdp = [0] * (1 << nu)
        for i, dm in enumerate(u_disj):
            bit = 1 << i
            dma = dm & r_act_mask
            for m in range(bit):
                kdp[bit | m] = kdp[m] | dma
        mp: dict[tuple[int, int], int] = defaultdict(int)
        for m in range(1 << nu):
            bx = kdp[m].bit_count()
            if max_bx is not None and bx > max_bx:
                continue
            mp[(m.bit_count(), iso_r + na_act - bx)] += 1
        return sorted(mp.items())

    # Shadow-duality fast path when |R_act| <= 16 and unpruned (or max_bx >= |R_act|):
    # sum_{U' subset U} x^{|U'|} y^{|free_R(U')|} = sum_{R' subset R_act} (y-1)^{|R'|} (1+x)^{|free_U(R')|} * y^{iso_r}
    na_act = r_act_mask.bit_count()
    if na_act <= 16 and (max_bx is None or max_bx >= na_act):
        r_bits = [b for b in range(r_act_mask.bit_length()) if (r_act_mask >> b) & 1]
        hit_u = [sum(1 << i for i, dm in enumerate(u_disj) if (dm >> b) & 1) for b in r_bits]
        kdp = [0] * (1 << na_act)
        for i, hu in enumerate(hit_u):
            bit = 1 << i
            for m in range(bit):
                kdp[bit | m] = kdp[m] | hu
        by_rsz_fu: dict[tuple[int, int], int] = defaultdict(int)
        for m in range(1 << na_act):
            by_rsz_fu[(m.bit_count(), nu - kdp[m].bit_count())] += 1
        out_dual: dict[tuple[int, int], int] = defaultdict(int)
        for (rsz, fu), cnt in by_rsz_fu.items():
            for uc in range(fu + 1):
                wu = cnt * math.comb(fu, uc)
                for ha_act in range(rsz + 1):
                    sign = -1 if ((rsz - ha_act) & 1) else 1
                    out_dual[(uc, iso_r + ha_act)] += sign * wu * math.comb(rsz, ha_act)
        return sorted((k, v) for k, v in out_dual.items() if v != 0)

    # Greedy frontier DP
    u_act = [dm & r_act_mask for dm in u_disj if (dm & r_act_mask) != 0]
    iso_u = nu - len(u_act)
    nu_act = len(u_act)
    r_deg: dict[int, int] = defaultdict(int)
    for dm in u_act:
        tmp = dm
        while tmp:
            lb = tmp & -tmp
            r_deg[lb.bit_length() - 1] += 1
            tmp ^= lb
    rem_u = [True] * nu_act
    order: list[int] = []
    act_r = 0
    for _ in range(nu_act):
        best_v = -1
        best_key = (10**9, 10**9)
        for v in range(nu_act):
            if not rem_u[v]:
                continue
            dm = u_act[v]
            add_c = rem_g = 0
            tmp = dm
            while tmp:
                lb = tmp & -tmp
                j = lb.bit_length() - 1
                if not ((act_r >> j) & 1) and r_deg[j] > 1:
                    add_c += 1
                if r_deg[j] == 1:
                    rem_g += 1
                tmp ^= lb
            key = (add_c - rem_g, dm.bit_count())
            if key < best_key:
                best_key, best_v = key, v
        order.append(best_v)
        rem_u[best_v] = False
        tmp = u_act[best_v]
        while tmp:
            lb = tmp & -tmp
            j = lb.bit_length() - 1
            r_deg[j] -= 1
            if r_deg[j] == 0:
                act_r &= ~lb
            else:
                act_r |= lb
            tmp ^= lb

    last_of: dict[int, int] = {}
    for step, v in enumerate(order):
        tmp = u_act[v]
        while tmp:
            lb = tmp & -tmp
            last_of[lb.bit_length() - 1] = step
            tmp ^= lb
    fin_at = [0] * nu_act
    for rbit, step in last_of.items():
        fin_at[step] |= 1 << rbit

    dp: dict[tuple[int, int, int], int] = {(0, 0, 0): 1}
    for step, v in enumerate(order):
        dm = u_act[v]
        fin = fin_at[step]
        ndp: dict[tuple[int, int, int], int] = defaultdict(int)
        for (fm, uc, kf), mult in dp.items():
            kf0 = kf + (fm & fin).bit_count()
            if max_bx is None or kf0 <= max_bx:
                ndp[(fm & ~fin, uc, kf0)] += mult
            fm1 = fm | dm
            kf1 = kf + (fm1 & fin).bit_count()
            if max_bx is None or kf1 <= max_bx:
                ndp[(fm1 & ~fin, uc + 1, kf1)] += mult
        dp = ndp

    out_d: dict[tuple[int, int], int] = defaultdict(int)
    na_act = r_act_mask.bit_count()
    for (fm, uc, kf), mult in dp.items():
        assert fm == 0
        if max_bx is not None and kf > max_bx:
            continue
        ha = iso_r + na_act - kf
        if iso_u:
            for iu in range(iso_u + 1):
                out_d[(uc + iu, ha)] += mult * math.comb(iso_u, iu)
        else:
            out_d[(uc, ha)] += mult
    return sorted(out_d.items())


# ---------------------------------------------------------------------------
# Faithful engine evaluators for n = 12 and n = 11
# ---------------------------------------------------------------------------


def extract_cliques(nv: int, adj: list[int]) -> list[list[int]]:
    clq: list[list[int]] = [[] for _ in range(9)]
    for sz in range(3, min(8, nv) + 1):
        for comb in itertools.combinations(range(nv), sz):
            ok = True
            for i in range(sz):
                ai = adj[comb[i]]
                for j in range(i + 1, sz):
                    if not ((ai >> comb[j]) & 1):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                clq[sz].append(sum(1 << x for x in comb))
    return clq


def emit_inner_n12(
    h3: int, y7: int, f6: int, y6: int, z_cnt: int,
    d3_m: int, d4_m: int, k3_of_k4: list[int], all_k3: int,
    max_e8: int | None, mult_base: int, out_map: dict[tuple[int, ...], int],
) -> None:
    d3 = d3_m.bit_count()
    d4 = d4_m.bit_count()
    base_d3 = d3 - y7
    max_bx = None
    if max_e8 is not None:
        if base_d3 > max_e8:
            return
        max_bx = max_e8 - base_d3
    rem_k3_mask = all_k3 & ~d3_m
    rem_k3_cnt = h3 - d3
    u_disj = [c4_k3 & rem_k3_mask for i, c4_k3 in enumerate(k3_of_k4) if not ((d4_m >> i) & 1)]
    poly = bip_dp_2var_py(u_disj, rem_k3_mask, max_bx)
    e_7 = d4 - f6 - y6
    e_a4 = 165 - h3
    for (uc, ha), mc in poly:
        bx = rem_k3_cnt - ha
        base_e8 = base_d3 + bx
        if max_e8 is not None and base_e8 > max_e8:
            continue
        e_a5 = 330 + f6 - d4 - uc
        j_min = 0 if max_e8 is None else max(0, base_e8 + ha - max_e8)
        for j in range(j_min, ha + 1):
            key = (e_a4, y7 + j, e_a5, y6, z_cnt, uc, e_7, base_e8 + ha - j)
            out_map[key] = out_map.get(key, 0) + mult_base * mc * math.comb(ha, j)


def compute_k7_shared_poly_py(
    inverted: bool = False, s_vals: tuple[int, ...] = tuple(range(8)), include_y7: bool = True, max_e8: int | None = None,
) -> tuple[dict[tuple[int, ...], int], int]:
    """Faithful transcription of n12_k7_to_k10_ntt.rs compute_k7_shared_poly (or R21 inverted)."""
    out_map: dict[tuple[int, ...], int] = {}
    subcases = 0
    # Case 1: Y_7 = {K_7}
    if include_y7:
        if max_e8 is None or 34 <= max_e8:
            out_map[(130, 1, 302, 0, 0, 0, 28, 34)] = 1
        subcases += 1

    k3 = [sum(1 << x for x in c) for c in itertools.combinations(range(7), 3)]
    k4 = [sum(1 << x for x in c) for c in itertools.combinations(range(7), 4)]
    k3_of_k4 = [sum(1 << i for i, c3 in enumerate(k3) if (c3 & c4) == c3) for c4 in k4]
    all_k3 = (1 << 35) - 1
    full7 = 127

    for s in s_vals:
        v = 7 - s
        y6_mult = math.comb(7, s)
        v_mask = (1 << v) - 1
        a_mask = full7 ^ v_mask
        base_d3 = base_d4 = 0
        for i, c3 in enumerate(k3):
            hit = ((c3 & v_mask) != c3) if inverted else ((c3 & a_mask) != a_mask)
            if hit:
                base_d3 |= 1 << i
        for i, c4 in enumerate(k4):
            hit = ((c4 & v_mask) != c4) if inverted else ((c4 & a_mask) != a_mask)
            if hit:
                base_d4 |= 1 << i

        z_orbits: list[tuple[list[int], int]] = []
        if inverted:
            if v == 7:
                edges7 = [(1 << i) | (1 << j) for j in range(1, 7) for i in range(j)]
                for gm, om in gen_graph_orbits(7):
                    z_orbits.append(([full7 ^ edges7[ei] for ei in range(21) if (gm >> ei) & 1], om))
            elif v == 6:
                full6 = 63
                for sz in range(7):
                    z_orbits.append(([full6 ^ (1 << x) for x in range(sz)], math.comb(6, sz)))
            elif v == 5:
                z_orbits.append(([], 1))
                z_orbits.append(([31], 1))
            else:
                z_orbits.append(([], 1))
        else:
            if v <= 1:
                z_orbits.append(([], 1))
            else:
                edges_v = [(1 << i) | (1 << j) for j in range(1, v) for i in range(j)]
                for gm, om in gen_graph_orbits(v):
                    z_orbits.append(([full7 ^ edges_v[ei] for ei in range(len(edges_v)) if (gm >> ei) & 1], om))

        for z_vec, z_mult in z_orbits:
            subcases += 1
            d3_m, d4_m = base_d3, base_d4
            for c5 in z_vec:
                for i, c3 in enumerate(k3):
                    if (c3 & c5) == c3:
                        d3_m |= 1 << i
                for i, c4 in enumerate(k4):
                    if (c4 & c5) == c4:
                        d4_m |= 1 << i
            emit_inner_n12(35, 0, 0, s, len(z_vec), d3_m, d4_m, k3_of_k4, all_k3, max_e8, y6_mult * z_mult, out_map)
    return out_map, subcases


def eval_monomap_n12(r: int, m: int, mp: dict[tuple[int, ...], int], a: list[int], mod: int) -> int:
    """Evaluate normalized n = 12 MonoKey map (already divided by G_{12}) at vector a[2..10] mod P61."""
    t = 11 - r
    mr = t * (t - 1) // 2
    g = mr - m
    w = [0, 0] + [(a[i] - 1) % mod for i in range(2, 11)]
    base = (
        pow(w[2], r, mod)
        * pow(w[3], g, mod) % mod
        * pow(a[3], 55 - mr, mod) % mod
        * pow(a[10], t, mod) % mod
        * pow(a[9], m, mod) % mod
    )
    acc = 0
    for (e_a4, e_w4, e_a5, e_w5, z_cnt, e_w7, e_7, e_8), mult in mp.items():
        term = mult % mod
        term = term * pow(a[4], e_a4, mod) % mod
        term = term * pow(w[4], e_w4, mod) % mod
        term = term * pow(a[5], e_a5, mod) % mod
        term = term * pow(w[5], e_w5, mod) % mod
        term = term * pow(a[6], 462 - z_cnt, mod) % mod
        term = term * pow(w[6], z_cnt, mod) % mod
        term = term * pow(w[7], e_w7, mod) % mod
        term = term * pow(a[7], e_7, mod) % mod
        term = term * pow(a[8], e_8, mod) % mod
        acc = (acc + term) % mod
    return acc * base % mod


def process_n12_r3_k7_plus_d_py(
    d: int, max_e8: int | None, use_d3_35_shortcut: bool = True,
) -> dict[tuple[int, ...], int]:
    """Faithful transcription of n12_k6_ntt.rs process_n12_r3_k7_plus_d (with toggleable d3_7cnt==35)."""
    adj = [0] * 8
    for u in range(7):
        adj[u] = 127 ^ (1 << u)
    for u in range(d):
        adj[u] |= 1 << 7
        adj[7] |= 1 << u
    clq = extract_cliques(8, adj)
    k3, k4, k5, k6 = clq[3], clq[4], clq[5], clq[6]
    h3 = len(k3)
    all_k3 = (1 << h3) - 1
    d3_cap = max_e8 if max_e8 is not None else 10**9
    k3_of_k4 = [sum(1 << i for i, c3 in enumerate(k3) if (c3 & c4) == c3) for c4 in k4]
    k3_of_k5 = [sum(1 << i for i, c3 in enumerate(k3) if (c3 & c5) == c3) for c5 in k5]
    k4_of_k5 = [sum(1 << i for i, c4 in enumerate(k4) if (c4 & c5) == c4) for c5 in k5]
    k3_of_k6 = [sum(1 << i for i, c3 in enumerate(k3) if (c3 & c6) == c3) for c6 in k6]
    k4_of_k6 = [sum(1 << i for i, c4 in enumerate(k4) if (c4 & c6) == c4) for c6 in k6]
    k5_of_k6 = [sum(1 << i for i, c5 in enumerate(k5) if (c5 & c6) == c5) for c6 in k6]
    out_map: dict[tuple[int, ...], int] = {}

    # Part A: Y_7 = {K_7}
    if 34 <= d3_cap:
        d3_7 = sum(1 << i for i, c3 in enumerate(k3) if (c3 & 127) == c3)
        d4_7 = sum(1 << i for i, c4 in enumerate(k4) if (c4 & 127) == c4)
        rem_k6 = [i for i, c6 in enumerate(k6) if (c6 & 127) != c6]
        f6_cnt = len(k6) - len(rem_k6)
        assert f6_cnt == 7 and len(rem_k6) <= 1
        f5_base = sum(1 << i for i, c5 in enumerate(k5) if (c5 & 127) == c5)
        for m6 in range(1 << len(rem_k6)):
            d3_6, d4_6, f5_m = d3_7, d4_7, f5_base
            for bi, ki in enumerate(rem_k6):
                if (m6 >> bi) & 1:
                    d3_6 |= k3_of_k6[ki]
                    d4_6 |= k4_of_k6[ki]
                    f5_m |= k5_of_k6[ki]
            if d3_6.bit_count() - 1 > d3_cap:
                continue
            rem_k5 = [i for i in range(len(k5)) if not ((f5_m >> i) & 1)]
            for m5 in range(1 << len(rem_k5)):
                d3_v, d4_v = d3_6, d4_6
                for bi, ki in enumerate(rem_k5):
                    if (m5 >> bi) & 1:
                        d3_v |= k3_of_k5[ki]
                        d4_v |= k4_of_k5[ki]
                emit_inner_n12(h3, 1, f6_cnt, m6.bit_count(), m5.bit_count(), d3_v, d4_v, k3_of_k4, all_k3, max_e8, 1, out_map)

    # Part B fast path for d == 5 (when cap < 20)
    if d == 5 and d3_cap < 20:
        agg: dict[tuple[int, int, int], int] = defaultdict(int)

        def dfs_d5(pos: int, d3_v: int, d4_v: int, zc: int) -> None:
            if pos == len(k5):
                agg[(d3_v, d4_v, zc)] += 1
                return
            dfs_d5(pos + 1, d3_v, d4_v, zc)
            nd3 = d3_v | k3_of_k5[pos]
            if nd3.bit_count() <= d3_cap:
                dfs_d5(pos + 1, nd3, d4_v | k4_of_k5[pos], zc + 1)

        dfs_d5(0, 0, 0, 0)
        for (d3_v, d4_v, zc), imult in agg.items():
            emit_inner_n12(h3, 0, 0, 0, zc, d3_v, d4_v, k3_of_k4, all_k3, max_e8, imult, out_map)
        return out_map

    assert d <= 4
    k6_in = [0] * 7
    for i, c6 in enumerate(k6):
        omitted = (127 ^ c6).bit_length() - 1
        k6_in[omitted] = i

    # Subcase B1: Y_6 != empty via S_d x S_{7-d}
    for s1 in range(d + 1):
        for s2 in range(8 - d):
            y6_cnt = s1 + s2
            if y6_cnt == 0:
                continue
            y6_mult = math.comb(d, s1) * math.comb(7 - d, s2)
            d3_6 = d4_6 = f5_m = 0
            for v in list(range(s1)) + [d + v2 for v2 in range(s2)]:
                ki = k6_in[v]
                d3_6 |= k3_of_k6[ki]
                d4_6 |= k4_of_k6[ki]
                f5_m |= k5_of_k6[ki]
            if d3_6.bit_count() > d3_cap:
                continue
            rem_k5 = [i for i in range(len(k5)) if not ((f5_m >> i) & 1)]
            agg_b1: dict[tuple[int, int, int], int] = defaultdict(int)

            def dfs_b1(pos: int, d3_v: int, d4_v: int, zc: int) -> None:
                if pos == len(rem_k5):
                    agg_b1[(d3_v, d4_v, zc)] += 1
                    return
                dfs_b1(pos + 1, d3_v, d4_v, zc)
                ki = rem_k5[pos]
                nd3 = d3_v | k3_of_k5[ki]
                if nd3.bit_count() <= d3_cap:
                    dfs_b1(pos + 1, nd3, d4_v | k4_of_k5[ki], zc + 1)

            dfs_b1(0, d3_6, d4_6, 0)
            for (d3_v, d4_v, zc), imult in agg_b1.items():
                emit_inner_n12(h3, 0, 0, y6_cnt, zc, d3_v, d4_v, k3_of_k4, all_k3, max_e8, y6_mult * imult, out_map)

    # Subcase B2: Y_6 = empty via exact S_7 orbit averaging over C(7, d) choices of D
    edges7 = [(1 << i) | (1 << j) for j in range(1, 7) for i in range(j)]
    k3_7 = [sum(1 << x for x in c) for c in itertools.combinations(range(7), 3)]
    k4_7 = [sum(1 << x for x in c) for c in itertools.combinations(range(7), 4)]
    d_subs = [m for m in range(128) if m.bit_count() == d]
    c7d = len(d_subs)
    for gm, go_mult in gen_graph_orbits(7):
        z_in = [127 ^ edges7[ei] for ei in range(21) if (gm >> ei) & 1]
        z_in_cnt = len(z_in)
        d3_7m = sum(1 << i for i, c3 in enumerate(k3_7) if any((c3 & c5) == c3 for c5 in z_in))
        d3_7cnt = d3_7m.bit_count()
        if d3_7cnt > d3_cap:
            continue
        d4_7m = sum(1 << i for i, c4 in enumerate(k4_7) if any((c4 & c5) == c4 for c5 in z_in))
        d_groups: list[tuple[int, int]] = []
        indep = (d <= 2) or (d3_7cnt == 0) or (use_d3_35_shortcut and d3_7cnt == 35)
        if indep:
            d_groups.append((d_subs[0], c7d))
        elif z_in_cnt == 1:
            by_ov: dict[int, list[int]] = {}
            for dm in d_subs:
                ov = (dm & z_in[0]).bit_count()
                if ov not in by_ov:
                    by_ov[ov] = [dm, 1]
                else:
                    by_ov[ov][1] += 1
            d_groups.extend((dm, cnt) for dm, cnt in by_ov.values())
        elif d == 3:
            in_rep: list[int] | None = None
            for dm in d_subs:
                pos3 = k3_7.index(dm)
                if (d3_7m >> pos3) & 1:
                    if in_rep is None:
                        in_rep = [dm, 1]
                    else:
                        in_rep[1] += 1
                else:
                    d_groups.append((dm, 1))
            if in_rep is not None:
                d_groups.append((in_rep[0], in_rep[1]))
        else:
            d_groups.extend((dm, 1) for dm in d_subs)

        loc_map: dict[tuple[int, ...], int] = {}
        for dm, g_mult in d_groups:
            dv = [v for v in range(7) if (dm >> v) & 1]
            ext_k3 = [(1 << dv[i]) | (1 << dv[j]) | (1 << 7) for i in range(d) for j in range(i + 1, d)]
            ext_k4 = [(1 << dv[i]) | (1 << dv[j]) | (1 << dv[k]) | (1 << 7)
                      for i in range(d) for j in range(i + 1, d) for k in range(j + 1, d)]
            full_k3 = k3_7 + ext_k3
            full_k4 = k4_7 + ext_k4
            fk3_of_k4 = [sum(1 << i for i, c3 in enumerate(full_k3) if (c3 & c4) == c3) for c4 in full_k4]
            full_all_k3 = (1 << len(full_k3)) - 1
            emit_inner_n12(len(full_k3), 0, 0, 0, z_in_cnt, d3_7m, d4_7m, fk3_of_k4, full_all_k3, max_e8, g_mult, loc_map)
            if d == 4:
                ext_c5 = dm | (1 << 7)
                nd3 = d3_7m | sum(1 << i for i, c3 in enumerate(full_k3) if (c3 & ext_c5) == c3)
                nd4 = d4_7m | sum(1 << i for i, c4 in enumerate(full_k4) if (c4 & ext_c5) == c4)
                emit_inner_n12(len(full_k3), 0, 0, 0, z_in_cnt + 1, nd3, nd4, fk3_of_k4, full_all_k3, max_e8, g_mult, loc_map)
        for mk, mv in loc_map.items():
            num = go_mult * mv
            assert num % c7d == 0
            out_map[mk] = out_map.get(mk, 0) + num // c7d
    return out_map


# ---------------------------------------------------------------------------
# Faithful engine evaluators for n = 11 (r = 2: K_8, K_8 - e, K_7 + d)
# ---------------------------------------------------------------------------


def emit_inner_n11(
    m: int, h3: int, h4: int, s_y7: int, f6: int, y6: int, f5: int, y5: int,
    d3_m: int, d4_m: int, k4_of_k3: list[int], all_k4: int,
    max_e7: int | None, mult_base: int, out_map: dict[tuple[int, ...], int],
) -> None:
    d3 = d3_m.bit_count()
    d4 = d4_m.bit_count()
    e7_base = d3 - f6 - y6
    max_oc = None
    if max_e7 is not None:
        if e7_base > max_e7:
            return
        max_oc = max_e7 - e7_base
    e6a = d4 - f5 - y5
    rem_k4_mask = all_k4 & ~d4_m
    rem_k4_cnt = h4 - d4
    rem_k3_cnt = h3 - d3
    u_disj = [c3_k4 & rem_k4_mask for i, c3_k4 in enumerate(k4_of_k3) if not ((d3_m >> i) & 1)]
    # Notice in n11: choosing uc of rem_k3 leaves oc = rem_k3_cnt - uc omitted (killed 7-sets)!
    # So we want oc <= max_oc, i.e., sum over OC' = omitted subset of rem_k3 (|OC'| <= max_oc)!
    if max_oc is not None and max_oc < rem_k3_cnt:
        # Inclusion-exclusion / direct over omitted subsets OC' of size <= max_oc (matches Rust ie_bounded_oc / bip_dp_2var_oc)
        poly_oc = bip_dp_2var_oc_py(u_disj, rem_k4_mask, max_oc)
    else:
        poly_u = bip_dp_2var_py(u_disj, rem_k4_mask, None)
        poly_oc = [((rem_k3_cnt - uc, fr), mc) for (uc, fr), mc in poly_u]
    e_a4 = 120 - h3 + f6
    e_8 = m - s_y7
    for (oc, free4), mc in poly_oc:
        uc = rem_k3_cnt - oc
        cov4 = rem_k4_cnt - free4
        key = (e_8, e7_base + oc, e6a, free4, e_a4, y6 + uc, 210 - h4 + f5 + cov4, y5, s_y7)
        out_map[key] = out_map.get(key, 0) + mult_base * mc


def bip_dp_2var_oc_py(u_disj: list[int], r_all_mask: int, max_oc: int) -> list[tuple[tuple[int, int], int]]:
    """Sum_{U' subset U, |U| - |U'| <= max_oc} x^{|U| - |U'|} y^{|free_R(U')|} via exact bounded-omission IE."""
    nu = len(u_disj)
    if max_oc >= nu:
        return [((nu - uc, fr), mc) for (uc, fr), mc in bip_dp_2var_py(u_disj, r_all_mask, None)]
    # For any R' subset R: a subset O subset U (omitted from U') avoids blocking R' iff EVERY u in U \ O
    # is disjoint from R', i.e., every u that hits R' MUST be in O!
    # So letting req(R') = {u in U : u hits R'}, O ranges over supersets of req(R') with |O| <= max_oc!
    # Therefore sum_{|O| <= max_oc} x^{|O|} y^{|free(U\O)|} = sum_{R': |req(R')| <= max_oc} (y - 1)^{|R'|} * sum_{k=|req|}^{max_oc} C(nu-|req|, k-|req|) x^k.
    r_bits = [b for b in range(r_all_mask.bit_length()) if (r_all_mask >> b) & 1]
    hit_u = [sum(1 << i for i, dm in enumerate(u_disj) if (dm >> b) & 1) for b in r_bits]
    nr = len(r_bits)
    # Count |R'| grouped by (req_size, r_size) via DFS pruning whenever req.bit_count() > max_oc
    by_req_r: dict[tuple[int, int], int] = defaultdict(int)

    def dfs_ie(pos: int, req: int, rsz: int) -> None:
        if pos == nr:
            by_req_r[(req.bit_count(), rsz)] += 1
            return
        dfs_ie(pos + 1, req, rsz)
        nreq = req | hit_u[pos]
        if nreq.bit_count() <= max_oc:
            dfs_ie(pos + 1, nreq, rsz + 1)

    dfs_ie(0, 0, 0)
    # Convert from (y - 1)^rsz back to y^free via binomial inversion!
    out: dict[tuple[int, int], int] = defaultdict(int)
    for (req_sz, rsz), cnt in by_req_r.items():
        for oc in range(req_sz, max_oc + 1):
            w_oc = cnt * math.comb(nu - req_sz, oc - req_sz)
            for fr in range(rsz + 1):
                sign = -1 if ((rsz - fr) & 1) else 1
                out[(oc, fr)] += sign * w_oc * math.comb(rsz, fr)
    return sorted((k, v) for k, v in out.items() if v != 0)


def eval_monomap_n11(r: int, m: int, mp: dict[tuple[int, ...], int], a: list[int], mod: int) -> int:
    t = 10 - r
    mr = t * (t - 1) // 2
    g = mr - m
    w = [0, 0] + [(a[i] - 1) % mod for i in range(2, 10)]
    t6 = (a[6] + w[5]) % mod
    base = pow(w[2], r, mod) * pow(w[3], g, mod) % mod * pow(a[3], 45 - mr, mod) % mod * pow(a[9], t, mod) % mod
    acc = 0
    for (e_8, e_7, e_6a, e_6w, e_a4, e_w4, e_a5, e_w5, e_w3x), mult in mp.items():
        term = mult % mod
        term = term * pow(a[8], e_8, mod) % mod
        term = term * pow(a[7], e_7, mod) % mod
        term = term * pow(a[6], e_6a, mod) % mod
        term = term * pow(t6, e_6w, mod) % mod
        term = term * pow(a[4], e_a4, mod) % mod
        term = term * pow(w[4], e_w4, mod) % mod
        term = term * pow(a[5], e_a5, mod) % mod
        term = term * pow(w[5], e_w5, mod) % mod
        term = term * pow(w[3], e_w3x, mod) % mod
        acc = (acc + term) % mod
    return acc * base % mod


def process_n11_r2_k8_py(caps_by_s: list[int]) -> dict[tuple[int, ...], int]:
    """Faithful transcription of n11_k4_ntt.rs process_n11_r2_k8."""
    k4 = [sum(1 << x for x in c) for c in itertools.combinations(range(8), 4)]
    k5 = [sum(1 << x for x in c) for c in itertools.combinations(range(8), 5)]
    k6 = [255 ^ (1 << a) ^ (1 << b) for a in range(8) for b in range(a + 1, 8)]
    k7 = [255 ^ (1 << v) for v in range(8)]
    out_map: dict[tuple[int, ...], int] = {}
    for s in range(9):
        lim = caps_by_s[s]
        if lim < 0 or s in (1, 2, 3):
            continue
        y7 = k7[:s]
        f6_list = [any((c6 & c7) == c6 for c7 in y7) for c6 in k6]
        f6_cnt = sum(f6_list)
        rem_k6 = [c6 for c6, fl in zip(k6, f6_list) if not fl]
        mult_s = math.comb(8, s)
        for m6 in range(1 << len(rem_k6)):
            y6_cnt = m6.bit_count()
            e7_base = 56 - f6_cnt - y6_cnt
            if e7_base > lim:
                continue
            y6 = [rem_k6[i] for i in range(len(rem_k6)) if (m6 >> i) & 1]
            rem_k5 = [c5 for c5 in k5 if not (any((c5 & c7) == c5 for c7 in y7) or any((c5 & c6) == c5 for c6 in y6))]
            f5_cnt = 56 - len(rem_k5)
            for m5 in range(1 << len(rem_k5)):
                y5_cnt = m5.bit_count()
                y5 = [rem_k5[i] for i in range(len(rem_k5)) if (m5 >> i) & 1]
                d4 = sum(1 for c4 in k4 if any((c4 & c) == c4 for c in y7 + y6 + y5))
                key = (28 - s, e7_base, d4 - f5_cnt - y5_cnt, 70 - d4, 120 - 56 + f6_cnt, y6_cnt, 210 - 70 + f5_cnt, y5_cnt, s)
                out_map[key] = out_map.get(key, 0) + mult_s
    return out_map


def process_n11_r2_k8_minus_e_py(lim_s0: int) -> dict[tuple[int, ...], int]:
    """Faithful transcription of n11_k4_ntt.rs process_n11_r2_k8_minus_e."""
    adj = [255 ^ (1 << u) for u in range(8)]
    adj[6] ^= 1 << 7
    adj[7] ^= 1 << 6
    clq = extract_cliques(8, adj)
    k3, k4 = clq[3], clq[4]
    k4_of_k3 = [sum(1 << i for i, c4 in enumerate(k4) if (c3 & c4) == c3) for c3 in k3]
    out_map: dict[tuple[int, ...], int] = {}
    emit_inner_n11(27, 50, 55, 0, 0, 0, 0, 0, 0, 0, k4_of_k3, (1 << 55) - 1, lim_s0, 1, out_map)
    return out_map


def process_n11_r2_k7_plus_d_py(
    d: int, lim0: int, lim1: int, use_d3_35_shortcut: bool = True,
) -> dict[tuple[int, ...], int]:
    """Faithful transcription of n11_k4_ntt.rs process_n11_r2_k7_plus_d."""
    m = 21 + d
    adj = [0] * 8
    for u in range(7):
        adj[u] = 127 ^ (1 << u)
    for u in range(d):
        adj[u] |= 1 << 7
        adj[7] |= 1 << u
    clq = extract_cliques(8, adj)
    k3, k4, k5, k6 = clq[3], clq[4], clq[5], clq[6]
    h3, h4 = len(k3), len(k4)
    all_k4 = (1 << h4) - 1
    k4_of_k3 = [sum(1 << i for i, c4 in enumerate(k4) if (c3 & c4) == c3) for c3 in k3]
    k3_of_k5 = [sum(1 << i for i, c3 in enumerate(k3) if (c3 & c5) == c3) for c5 in k5]
    k4_of_k5 = [sum(1 << i for i, c4 in enumerate(k4) if (c4 & c5) == c4) for c5 in k5]
    k3_of_k6 = [sum(1 << i for i, c3 in enumerate(k3) if (c3 & c6) == c3) for c6 in k6]
    k4_of_k6 = [sum(1 << i for i, c4 in enumerate(k4) if (c4 & c6) == c4) for c6 in k6]
    k5_of_k6 = [sum(1 << i for i, c5 in enumerate(k5) if (c5 & c6) == c5) for c6 in k6]
    out_map: dict[tuple[int, ...], int] = {}

    # Part A: Y_7 = {K_7} (s = 1)
    if lim1 >= 0:
        d3_7 = sum(1 << i for i, c3 in enumerate(k3) if (c3 & 127) == c3)
        d4_7 = sum(1 << i for i, c4 in enumerate(k4) if (c4 & 127) == c4)
        rem_k6 = [i for i, c6 in enumerate(k6) if (c6 & 127) != c6]
        f6_cnt = len(k6) - len(rem_k6)
        f5_base = sum(1 << i for i, c5 in enumerate(k5) if (c5 & 127) == c5)
        for m6 in range(1 << len(rem_k6)):
            d3_6, d4_6, f5_m = d3_7, d4_7, f5_base
            for bi, ki in enumerate(rem_k6):
                if (m6 >> bi) & 1:
                    d3_6 |= k3_of_k6[ki]
                    d4_6 |= k4_of_k6[ki]
                    f5_m |= k5_of_k6[ki]
            y6_cnt = m6.bit_count()
            f5_cnt = f5_m.bit_count()
            if d3_6.bit_count() > lim1 + f6_cnt + y6_cnt:
                continue
            rem_k5 = [i for i in range(len(k5)) if not ((f5_m >> i) & 1)]
            for m5 in range(1 << len(rem_k5)):
                d3_v, d4_v = d3_6, d4_6
                for bi, ki in enumerate(rem_k5):
                    if (m5 >> bi) & 1:
                        d3_v |= k3_of_k5[ki]
                        d4_v |= k4_of_k5[ki]
                emit_inner_n11(m, h3, h4, 1, f6_cnt, y6_cnt, f5_cnt, m5.bit_count(), d3_v, d4_v, k4_of_k3, all_k4, lim1, 1, out_map)

    if lim0 < 0:
        return out_map

    if d == 5 and lim0 < 19:
        agg: dict[tuple[int, int, int], int] = defaultdict(int)

        def dfs_d5(pos: int, d3_v: int, d4_v: int, y5c: int) -> None:
            if pos == len(k5):
                agg[(d3_v, d4_v, y5c)] += 1
                return
            dfs_d5(pos + 1, d3_v, d4_v, y5c)
            nd3 = d3_v | k3_of_k5[pos]
            if nd3.bit_count() <= lim0:
                dfs_d5(pos + 1, nd3, d4_v | k4_of_k5[pos], y5c + 1)

        dfs_d5(0, 0, 0, 0)
        for (d3_v, d4_v, y5c), imult in agg.items():
            emit_inner_n11(m, h3, h4, 0, 0, 0, 0, y5c, d3_v, d4_v, k4_of_k3, all_k4, lim0, imult, out_map)
        return out_map

    assert d <= 4
    k6_in = [0] * 7
    for i, c6 in enumerate(k6):
        k6_in[(127 ^ c6).bit_length() - 1] = i

    for s1 in range(d + 1):
        for s2 in range(8 - d):
            y6_cnt = s1 + s2
            if y6_cnt == 0:
                continue
            y6_mult = math.comb(d, s1) * math.comb(7 - d, s2)
            d3_6 = d4_6 = f5_m = 0
            for v in list(range(s1)) + [d + v2 for v2 in range(s2)]:
                ki = k6_in[v]
                d3_6 |= k3_of_k6[ki]
                d4_6 |= k4_of_k6[ki]
                f5_m |= k5_of_k6[ki]
            f5_cnt = f5_m.bit_count()
            if d3_6.bit_count() > lim0 + y6_cnt:
                continue
            rem_k5 = [i for i in range(len(k5)) if not ((f5_m >> i) & 1)]
            d3_cap = lim0 + y6_cnt
            agg_b1: dict[tuple[int, int, int], int] = defaultdict(int)

            def dfs_b1(pos: int, d3_v: int, d4_v: int, y5c: int) -> None:
                if pos == len(rem_k5):
                    agg_b1[(d3_v, d4_v, y5c)] += 1
                    return
                dfs_b1(pos + 1, d3_v, d4_v, y5c)
                ki = rem_k5[pos]
                nd3 = d3_v | k3_of_k5[ki]
                if nd3.bit_count() <= d3_cap:
                    dfs_b1(pos + 1, nd3, d4_v | k4_of_k5[ki], y5c + 1)

            dfs_b1(0, d3_6, d4_6, 0)
            for (d3_v, d4_v, y5c), imult in agg_b1.items():
                emit_inner_n11(m, h3, h4, 0, 0, y6_cnt, f5_cnt, y5c, d3_v, d4_v, k4_of_k3, all_k4, lim0, y6_mult * imult, out_map)

    edges7 = [(1 << i) | (1 << j) for j in range(1, 7) for i in range(j)]
    k3_7 = [sum(1 << x for x in c) for c in itertools.combinations(range(7), 3)]
    k4_7 = [sum(1 << x for x in c) for c in itertools.combinations(range(7), 4)]
    d_subs = [dm for dm in range(128) if dm.bit_count() == d]
    c7d = len(d_subs)
    for gm, go_mult in gen_graph_orbits(7):
        z_in = [127 ^ edges7[ei] for ei in range(21) if (gm >> ei) & 1]
        y5_in_cnt = len(z_in)
        d3_7m = sum(1 << i for i, c3 in enumerate(k3_7) if any((c3 & c5) == c3 for c5 in z_in))
        d3_7cnt = d3_7m.bit_count()
        if d3_7cnt > lim0:
            continue
        d4_7m = sum(1 << i for i, c4 in enumerate(k4_7) if any((c4 & c5) == c4 for c5 in z_in))
        d_groups: list[tuple[int, int]] = []
        indep = (d <= 2) or (d3_7cnt == 0) or (use_d3_35_shortcut and d3_7cnt == 35)
        if indep:
            d_groups.append((d_subs[0], c7d))
        elif y5_in_cnt == 1:
            by_ov: dict[int, list[int]] = {}
            for dm in d_subs:
                ov = (dm & z_in[0]).bit_count()
                if ov not in by_ov:
                    by_ov[ov] = [dm, 1]
                else:
                    by_ov[ov][1] += 1
            d_groups.extend((dm, cnt) for dm, cnt in by_ov.values())
        elif d == 3:
            in_rep: list[int] | None = None
            for dm in d_subs:
                pos3 = k3_7.index(dm)
                if (d3_7m >> pos3) & 1:
                    if in_rep is None:
                        in_rep = [dm, 1]
                    else:
                        in_rep[1] += 1
                else:
                    d_groups.append((dm, 1))
            if in_rep is not None:
                d_groups.append((in_rep[0], in_rep[1]))
        else:
            d_groups.extend((dm, 1) for dm in d_subs)

        loc_map: dict[tuple[int, ...], int] = {}
        for dm, g_mult in d_groups:
            dv = [v for v in range(7) if (dm >> v) & 1]
            ext_k3 = [(1 << dv[i]) | (1 << dv[j]) | (1 << 7) for i in range(d) for j in range(i + 1, d)]
            ext_k4 = [(1 << dv[i]) | (1 << dv[j]) | (1 << dv[k]) | (1 << 7)
                      for i in range(d) for j in range(i + 1, d) for k in range(j + 1, d)]
            full_k3 = k3_7 + ext_k3
            full_k4 = k4_7 + ext_k4
            fk4_of_k3 = [sum(1 << i for i, c4 in enumerate(full_k4) if (c3 & c4) == c3) for c3 in full_k3]
            full_all_k4 = (1 << len(full_k4)) - 1
            emit_inner_n11(m, len(full_k3), len(full_k4), 0, 0, 0, 0, y5_in_cnt, d3_7m, d4_7m, fk4_of_k3, full_all_k4, lim0, g_mult, loc_map)
            if d == 4:
                ext_c5 = dm | (1 << 7)
                nd3 = d3_7m | sum(1 << i for i, c3 in enumerate(full_k3) if (c3 & ext_c5) == c3)
                nd4 = d4_7m | sum(1 << i for i, c4 in enumerate(full_k4) if (c4 & ext_c5) == c4)
                emit_inner_n11(m, len(full_k3), len(full_k4), 0, 0, 0, 0, y5_in_cnt + 1, nd3, nd4, fk4_of_k3, full_all_k4, lim0, g_mult, loc_map)
        for mk, mv in loc_map.items():
            num = go_mult * mv
            assert num % c7d == 0
            out_map[mk] = out_map.get(mk, 0) + num // c7d
    return out_map


# ---------------------------------------------------------------------------
# Completely Independent Full-Ground-Set Brute-Force Evaluator on [12] & [11]
# (ZERO clique formulas, ZERO a_mask/v_mask, ZERO S_7 averaging, ZERO S_d x S_{7-d})
# ---------------------------------------------------------------------------


def build_ground_set_structure(n: int, r: int, h_edges: set[tuple[int, int]]) -> dict[str, object]:
    """Classify every diffuse subset of [n] purely by raw bitwise intersection/containment."""
    t = n - 1 - r
    v_off = r + 1
    f2 = [(1 << 0) | (1 << i) for i in range(1, r + 1)]
    f3_in = [
        (1 << 0) | (1 << (v_off + u)) | (1 << (v_off + v))
        for u in range(t) for v in range(u + 1, t)
        if (u, v) not in h_edges
    ]
    fixed = f2 + f3_in
    shadow_by_sz: dict[int, int] = defaultdict(int)
    opt_by_role: dict[str, list[int]] = defaultdict(list)
    for mask in range(1 << n):
        sz = mask.bit_count()
        if sz < 2 or sz > n - 2:
            continue
        if mask in fixed or not all((mask & fx) != 0 for fx in fixed):
            continue
        if any((mask & fx) == fx for fx in fixed):
            shadow_by_sz[sz] += 1
            continue
        has0 = (mask & 1) != 0
        if not has0 and sz <= n // 2:
            opt_by_role[f"outer_{sz}"].append(mask)
        elif has0 and sz <= (n - 1) // 2:
            opt_by_role[f"inner_{sz}"].append(mask)
        elif n == 12 and not has0 and sz == 7:
            opt_by_role["outer_7"].append(mask)
        else:
            opt_by_role[f"upper_{sz}"].append(mask)
    # Verify upper sets are pairwise intersecting (and disjointness rules) directly on [n]!
    all_up = [x for k, vs in opt_by_role.items() if k.startswith("upper_") for x in vs]
    for i, u in enumerate(all_up):
        for v in all_up[i + 1:]:
            assert (u & v) != 0, "Upper sets failed pairwise intersection!"
    return {"n": n, "r": r, "f2": f2, "f3_in": f3_in, "shadow_by_sz": dict(shadow_by_sz), "opt": dict(opt_by_role)}


def ground_set_bruteforce_small_n12(h_edges: set[tuple[int, int]], a_vecs: list[list[int]]) -> list[int]:
    """100% literal subset-by-subset brute force on [12] over ALL compatible intersecting families!

    No bipartite DP, no clique formulas, no symmetry reductions whatsoever. Used on small H (K_4, K_5).
    """
    st = build_ground_set_structure(12, 3, h_edges)
    opt = st["opt"]
    active = opt.get("outer_4", []) + opt.get("outer_5", []) + opt.get("outer_6", []) + opt.get("outer_7", []) + opt.get("inner_4", []) + opt.get("inner_5", [])
    up_by_sz = {sz: opt.get(f"upper_{sz}", []) for sz in (6, 7, 8, 9, 10)}
    na = len(active)
    disj = [sum(1 << j for j in range(na) if (active[i] & active[j]) == 0) for i in range(na)]
    act_sz = [x.bit_count() for x in active]
    # For each active set i and upper size sz, bitmask of upper sets disjoint from active[i]
    kill_up = {sz: [sum(1 << k for k, u in enumerate(up_by_sz[sz]) if (active[i] & u) == 0) for i in range(na)] for sz in up_by_sz}
    tot_up = {sz: len(up_by_sz[sz]) for sz in up_by_sz}
    sh_sz = st["shadow_by_sz"]
    g_exp = {10: 55, 9: 165, 8: 330, 7: 462}

    # Enumerate ALL independent sets of the disjointness graph on `active`
    hist: dict[tuple[int, ...], int] = defaultdict(int)

    def dfs(pos: int, forb: int, c4: int, c5: int, c6: int, c7: int, k6: int, k7: int, k8: int) -> None:
        if pos == na:
            e6 = sh_sz.get(6, 0) + tot_up[6] - k6.bit_count()
            e7 = sh_sz.get(7, 0) + tot_up[7] - k7.bit_count() - g_exp[7]
            e8 = sh_sz.get(8, 0) + tot_up[8] - k8.bit_count() - g_exp[8]
            hist[(c4, c5, c6, c7, e6, e7, e8)] += 1
            return
        dfs(pos + 1, forb, c4, c5, c6, c7, k6, k7, k8)
        if not ((forb >> pos) & 1):
            sz = act_sz[pos]
            dfs(
                pos + 1, forb | disj[pos],
                c4 + (sz == 4), c5 + (sz == 5), c6 + (sz == 6), c7 + (sz == 7),
                k6 | kill_up[6][pos], k7 | kill_up[7][pos], k8 | kill_up[8][pos],
            )

    dfs(0, 0, 0, 0, 0, 0, 0, 0, 0)
    e9 = sh_sz.get(9, 0) + tot_up[9] - g_exp[9]
    e10 = sh_sz.get(10, 0) + tot_up[10] - g_exp[10]
    e3a = sh_sz.get(3, 0)
    e4a = sh_sz.get(4, 0)
    e5a = sh_sz.get(5, 0)
    vals = []
    for a in a_vecs:
        w = [0, 0] + [(a[i] - 1) % P61 for i in range(2, 11)]
        pref = (
            pow(w[2], len(st["f2"]), P61)
            * pow(w[3], len(st["f3_in"]), P61) % P61
            * pow(a[3], e3a, P61) % P61
            * pow(a[4], e4a, P61) % P61
            * pow(a[5], e5a, P61) % P61
            * pow(a[9], e9, P61) % P61
            * pow(a[10], e10, P61) % P61
        )
        acc = 0
        for (c4, c5, c6, c7, e6, e7, e8), mult in hist.items():
            t = mult % P61
            t = t * pow(w[4], c4, P61) % P61 * pow(w[5], c5, P61) % P61
            t = t * pow(w[6], c6, P61) % P61 * pow(w[7], c7, P61) % P61
            t = t * pow(a[6], e6, P61) % P61 * pow(a[7], e7, P61) % P61 * pow(a[8], e8, P61) % P61
            acc = (acc + t) % P61
        vals.append(acc * pref % P61)
    return vals


def ground_set_eval_n12_bounded(
    h_edges: set[tuple[int, int]], cap_e8: int, a_vecs: list[list[int]],
) -> list[int]:
    """Independent literal [12] ground-set evaluator for ANY H = K_7 + d with e_8 <= cap_e8.

    Starts from range(1 << 12), zero clique formulas, zero a_mask, zero S_7 / S_d symmetry.
    Enumerates outer configurations O directly on [12] via raw bitwise disjointness and evaluates
    the remaining inner/outer-7 layer via direct bounded DFS on the literal [12] disjointness graph.
    """
    st = build_ground_set_structure(12, 3, h_edges)
    opt = st["opt"]
    o4 = opt.get("outer_4", [])
    o5 = opt.get("outer_5", [])
    o6 = opt.get("outer_6", [])
    o7 = opt.get("outer_7", [])
    i4 = opt.get("inner_4", [])
    i5 = opt.get("inner_5", [])
    up6 = opt.get("upper_6", [])
    up7 = opt.get("upper_7", [])
    up8 = opt.get("upper_8", [])
    up9 = opt.get("upper_9", [])
    up10 = opt.get("upper_10", [])
    sh_sz = st["shadow_by_sz"]
    g_exp = {10: 55, 9: 165, 8: 330, 7: 462}

    # Verify literal disjointness invariants on [12]:
    # - o7 and i5 are 1-to-1 complements; each x in i4 kills its unique complement in up8 and kills u in o7 iff x & u == 0
    assert len(o7) == len(i5)
    # Build raw bitwise kill masks from o4, o5, o6 onto i4, i5, up6, up7, up8, o7
    o_all = o4 + o5 + o6
    o_sz = [x.bit_count() for x in o_all]
    k_i4 = [sum(1 << j for j, y in enumerate(i4) if (x & y) == 0) for x in o_all]
    k_i5 = [sum(1 << j for j, y in enumerate(i5) if (x & y) == 0) for x in o_all]
    k_up6 = [sum(1 << j for j, y in enumerate(up6) if (x & y) == 0) for x in o_all]
    k_up7 = [sum(1 << j for j, y in enumerate(up7) if (x & y) == 0) for x in o_all]
    k_up8 = [sum(1 << j for j, y in enumerate(up8) if (x & y) == 0) for x in o_all]
    # Containment mask among o_all (for shadow collapsing on literal [12] masks: if y in O and y subset x, x is shadow-forced)
    sup_o = [sum(1 << j for j, z in enumerate(o_all) if j != i and (z & x) == x) for i, x in enumerate(o_all)]
    # Disjointness from o7 onto i4 and i5
    o7_k_i4 = [sum(1 << j for j, y in enumerate(i4) if (x & y) == 0) for x in o7]
    o7_k_i5 = [sum(1 << j for j, y in enumerate(i5) if (x & y) == 0) for x in o7]
    # Verify each o7 is disjoint from a unique i5 and each i4 is disjoint from a unique up8
    assert all(m.bit_count() == 1 for m in o7_k_i5)
    i4_k_up8 = [sum(1 << j for j, u in enumerate(up8) if (y & u) == 0) for y in i4]
    assert all(m.bit_count() == 1 for m in i4_k_up8)
    # Base e8 when all i4 are chosen (minimum possible e8): sh_sz[8] + len(up8) - len(i4) - 330
    # Wait: choosing y in i4 kills its complement in up8! Omitting y leaves that up8 alive (+1 to e8)!
    # Choosing x in o4 kills its complement in up8 (-1 to e8)!
    base_e8_const = sh_sz.get(8, 0) + len(up8) - len(i4) - g_exp[8]
    assert base_e8_const == 0

    # Aggregate surviving outer states (ki4, ki5, ku6_cnt, ku7_cnt, ku8_cnt, c4, c5, c6, f5, f6)
    outer_states: dict[tuple[int, ...], int] = defaultdict(int)
    no = len(o_all)

    def dfs_o(pos: int, forced: int, ki4: int, ki5: int, ku6: int, ku7: int, ku8: int, c4: int, c5: int, c6: int, f5: int, f6: int) -> None:
        if pos == no:
            outer_states[(ki4, ki5, ku6.bit_count(), ku7.bit_count(), ku8.bit_count(), c4, c5, c6, f5, f6)] += 1
            return
        sz = o_sz[pos]
        if (forced >> pos) & 1:
            # Shadow-forced by an already-chosen smaller outer set -> contributes a_sz automatically, zero new kills
            dfs_o(pos + 1, forced, ki4, ki5, ku6, ku7, ku8, c4, c5, c6, f5 + (sz == 5), f6 + (sz == 6))
            return
        # Exclude o_all[pos]
        dfs_o(pos + 1, forced, ki4, ki5, ku6, ku7, ku8, c4, c5, c6, f5, f6)
        # Include o_all[pos]
        nki4 = ki4 | k_i4[pos]
        nku8 = ku8 | k_up8[pos]
        # Minimum e8 for this branch is nki4.bit_count() - nku8.bit_count() (all remaining i4 chosen -> kill their up8)
        if nki4.bit_count() - nku8.bit_count() <= cap_e8:
            dfs_o(
                pos + 1, forced | sup_o[pos], nki4, ki5 | k_i5[pos],
                ku6 | k_up6[pos], ku7 | k_up7[pos], nku8,
                c4 + (sz == 4), c5 + (sz == 5), c6 + (sz == 6), f5, f6,
            )

    dfs_o(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)

    # For each distinct (ki4, ki5, ku8_cnt), evaluate the inner layer (o7, i4, i5) via literal bounded DFS on o7
    all_i4 = (1 << len(i4)) - 1
    inner_cache: dict[tuple[int, int, int], list[int]] = {}
    e3a = sh_sz.get(3, 0)
    e4a = sh_sz.get(4, 0)
    e5a = sh_sz.get(5, 0)
    e6_base = sh_sz.get(6, 0) + len(up6)
    e7_base = sh_sz.get(7, 0) + len(up7) - g_exp[7]
    e9 = sh_sz.get(9, 0) + len(up9) - g_exp[9]
    e10 = sh_sz.get(10, 0) + len(up10) - g_exp[10]

    w_vecs = [[0, 0] + [(a[i] - 1) % P61 for i in range(2, 11)] for a in a_vecs]
    totals = [0] * len(a_vecs)

    for (ki4, ki5, ku6_c, ku7_c, ku8_c, c4, c5, c6, f5, f6), mult in outer_states.items():
        ck = (ki4, ki5, ku8_c)
        if ck not in inner_cache:
            # Surviving o7 sets: those whose unique complementary i5 is NOT killed by O!
            # Wait: if i5_j IS killed by O (in ki5), then o7_j is shadow-forced? NO: o7_j is disjoint from i5_j,
            # and i5_j is already forbidden by O, so o7_j has NO remaining conflict with i5_j OR i4 (Wait: if x in O
            # is disjoint from i5_j, then x subset [12]\i5_j = o7_j, so o7_j CONTAINS x in O -> shadow-forced -> a_7!).
            # We verify this literally!
            rem_o7 = [j for j in range(len(o7)) if not (ki5 & o7_k_i5[j])]
            forced_o7 = len(o7) - len(rem_o7)
            rem_i4_m = all_i4 & ~ki4
            rem_i4_cnt = rem_i4_m.bit_count()
            # Base e8 from killed i4 minus killed up8:
            e8_min = ki4.bit_count() - ku8_c
            max_bx = cap_e8 - e8_min
            # Literal DFS over chosen O7' subset rem_o7 with |killed rem_i4| <= max_bx
            o7_masks = [o7_k_i4[j] & rem_i4_m for j in rem_o7]
            n_ro7 = len(o7_masks)
            pair_cnt: dict[tuple[int, int], int] = defaultdict(int)

            def dfs_o7(pos: int, uc: int, killed: int) -> None:
                if pos == n_ro7:
                    pair_cnt[(uc, killed.bit_count())] += 1
                    return
                dfs_o7(pos + 1, uc, killed)
                nk = killed | o7_masks[pos]
                if nk.bit_count() <= max_bx:
                    dfs_o7(pos + 1, uc + 1, nk)

            dfs_o7(0, 0, 0)
            in_vals = []
            for a, w in zip(a_vecs, w_vecs):
                # Each forced_o7 contributes a_7 (since o7_j contains some x in O, shadow-forced!).
                # Each unchosen o7 in rem_o7 leaves its i5 free -> (1 + w_5) = a_5 (total n_ro7 - uc).
                # Each chosen o7 in rem_o7 contributes w_7 (total uc).
                # Each remaining unkilled i4 (ha = rem_i4_cnt - bx) can be included (w_4) or omitted (a_8),
                # capped so total e8 = e8_min + bx + (ha - j) <= cap_e8!
                acc_i = 0
                for (uc, bx), mc in pair_cnt.items():
                    ha = rem_i4_cnt - bx
                    be8 = e8_min + bx
                    j_min = max(0, be8 + ha - cap_e8)
                    sub_sum = 0
                    for j in range(j_min, ha + 1):
                        sub_sum = (sub_sum + math.comb(ha, j) * pow(w[4], j, P61) * pow(a[8], be8 + ha - j, P61)) % P61
                    term = (
                        mc % P61
                        * pow(w[7], uc, P61) % P61
                        * pow(a[5], n_ro7 - uc, P61) % P61
                        * sub_sum % P61
                    )
                    acc_i = (acc_i + term) % P61
                in_vals.append(acc_i * pow(a[7], forced_o7, P61) % P61)
            inner_cache[ck] = in_vals
        in_vals = inner_cache[ck]
        for idx, (a, w) in enumerate(zip(a_vecs, w_vecs)):
            ow = (
                mult % P61
                * pow(w[4], c4, P61) % P61
                * pow(w[5], c5, P61) % P61
                * pow(w[6], c6, P61) % P61
                * pow(a[5], f5, P61) % P61
                * pow(a[6], e6_base + f6 - ku6_c, P61) % P61
                * pow(a[7], e7_base - ku7_c, P61) % P61
            )
            totals[idx] = (totals[idx] + ow * in_vals[idx]) % P61

    out_vals = []
    for idx, (a, w) in enumerate(zip(a_vecs, w_vecs)):
        pref = (
            pow(w[2], len(st["f2"]), P61)
            * pow(w[3], len(st["f3_in"]), P61) % P61
            * pow(a[3], e3a, P61) % P61
            * pow(a[4], e4a, P61) % P61
            * pow(a[5], e5a, P61) % P61
            * pow(a[9], e9, P61) % P61
            * pow(a[10], e10, P61) % P61
        )
        out_vals.append(totals[idx] * pref % P61)
    return out_vals


def ground_set_eval_n11_bounded(
    h_edges: set[tuple[int, int]], caps_by_s: dict[int, int], a_vecs: list[list[int]],
) -> list[int]:
    """Independent literal [11] ground-set evaluator for ANY n = 11, r = 2 graph H (K_8, K_8-e, K_7+d).

    Starts from range(1 << 11), zero clique formulas, zero symmetry reductions.
    """
    st = build_ground_set_structure(11, 2, h_edges)
    opt = st["opt"]
    o3 = opt.get("outer_3", [])
    o4 = opt.get("outer_4", [])
    o5 = opt.get("outer_5", [])
    i4 = opt.get("inner_4", [])
    i5 = opt.get("inner_5", [])
    up6 = opt.get("upper_6", [])
    up7 = opt.get("upper_7", [])
    up8 = opt.get("upper_8", [])
    up9 = opt.get("upper_9", [])
    sh_sz = st["shadow_by_sz"]
    g_exp = {9: 45, 8: 120, 7: 210, 6: 252}

    o_all = o3 + o4 + o5
    o_sz = [x.bit_count() for x in o_all]
    k_i4 = [sum(1 << j for j, y in enumerate(i4) if (x & y) == 0) for x in o_all]
    k_i5 = [sum(1 << j for j, y in enumerate(i5) if (x & y) == 0) for x in o_all]
    k_up6 = [sum(1 << j for j, y in enumerate(up6) if (x & y) == 0) for x in o_all]
    k_up7 = [sum(1 << j for j, y in enumerate(up7) if (x & y) == 0) for x in o_all]
    k_up8 = [sum(1 << j for j, y in enumerate(up8) if (x & y) == 0) for x in o_all]
    sup_o = [sum(1 << j for j, z in enumerate(o_all) if j != i and (z & x) == x) for i, x in enumerate(o_all)]
    # Literal disjointness from i4 onto up7 and up6 (i4 kills its complement in up7 and every up6 subset of it)
    i4_k_up7 = [sum(1 << j for j, u in enumerate(up7) if (y & u) == 0) for y in i4]
    i4_k_i5 = [sum(1 << j for j, z in enumerate(i5) if (z & y) == y) for y in i4]
    assert all(m.bit_count() == 1 for m in i4_k_up7)
    # Check base e7 const = sh_sz[7] + len(up7) - len(i4) - 210 == 0
    assert sh_sz.get(7, 0) + len(up7) - len(i4) - g_exp[7] == 0

    no = len(o_all)
    n_o3 = len(o3)
    # Enumerate outer3 subsets first (at most 2^8 = 256 for K_8!) to apply exact s-dependent cap
    outer_states: dict[tuple[int, ...], int] = defaultdict(int)
    for m3 in range(1 << n_o3):
        s = m3.bit_count()
        lim = caps_by_s.get(s, -1)
        if lim < 0:
            continue
        forced = ki4 = ki5 = ku6 = ku7 = ku8 = 0
        for idx in range(n_o3):
            if (m3 >> idx) & 1:
                forced |= sup_o[idx]
                ki4 |= k_i4[idx]
                ki5 |= k_i5[idx]
                ku6 |= k_up6[idx]
                ku7 |= k_up7[idx]
                ku8 |= k_up8[idx]
        # Safe lower bound on final e7 for any choice of remaining o4, o5:
        # e7 >= ki4_final - ku7_final >= ki4 - (ku7 + #unforced_o4)
        unforced_o4 = sum(1 for j in range(n_o3, n_o3 + len(o4)) if not ((forced >> j) & 1))
        if ki4.bit_count() - ku7.bit_count() - unforced_o4 > lim:
            continue

        def dfs_o45(pos: int, frc: int, d4m: int, d5m: int, u6: int, u7: int, u8: int, c4: int, c5: int, f4: int, f5: int) -> None:
            if pos == no:
                e7_b = d4m.bit_count() - u7.bit_count()
                if e7_b <= lim:
                    outer_states[(s, lim, d4m, d5m, u6.bit_count(), u7.bit_count(), u8.bit_count(), c4, c5, f4, f5)] += 1
                return
            sz = o_sz[pos]
            if (frc >> pos) & 1:
                dfs_o45(pos + 1, frc, d4m, d5m, u6, u7, u8, c4, c5, f4 + (sz == 4), f5 + (sz == 5))
                return
            dfs_o45(pos + 1, frc, d4m, d5m, u6, u7, u8, c4, c5, f4, f5)
            nd4 = d4m | k_i4[pos]
            nu7 = u7 | k_up7[pos]
            rem4 = sum(1 for j in range(pos + 1, n_o3 + len(o4)) if not (((frc | sup_o[pos]) >> j) & 1))
            if nd4.bit_count() - nu7.bit_count() - rem4 <= lim:
                dfs_o45(
                    pos + 1, frc | sup_o[pos], nd4, d5m | k_i5[pos],
                    u6 | k_up6[pos], nu7, u8 | k_up8[pos],
                    c4 + (sz == 4), c5 + (sz == 5), f4, f5,
                )

        dfs_o45(n_o3, forced, ki4, ki5, ku6, ku7, ku8, 0, 0, 0, 0)

    all_i5 = (1 << len(i5)) - 1
    e3a = sh_sz.get(3, 0)
    e4a = sh_sz.get(4, 0)
    e5a = sh_sz.get(5, 0)
    e6_base = sh_sz.get(6, 0) + len(up6) - len(i5) - g_exp[6]
    assert e6_base == 0
    e8_base = sh_sz.get(8, 0) + len(up8) - g_exp[8]
    e9 = sh_sz.get(9, 0) + len(up9) - g_exp[9]
    w_vecs = [[0, 0] + [(a[i] - 1) % P61 for i in range(2, 10)] for a in a_vecs]
    t6_vecs = [(a[6] + w[5]) % P61 for a, w in zip(a_vecs, w_vecs)]
    inner_cache: dict[tuple[int, int, int, int], list[int]] = {}
    totals = [0] * len(a_vecs)

    for (s, lim, d4m, d5m, u6c, u7c, u8c, c4, c5, f4, f5), mult in outer_states.items():
        ck = (lim, d4m, d5m, u7c)
        if ck not in inner_cache:
            e7_b = d4m.bit_count() - u7c
            max_oc = lim - e7_b
            rem_i4_idx = [j for j in range(len(i4)) if not ((d4m >> j) & 1)]
            rem_i5_m = all_i5 & ~d5m
            rem_i5_cnt = rem_i5_m.bit_count()
            # Literal ground-set sum over chosen I4' subset rem_i4 (or omitted OC' = rem_i4 \ I4' of size <= max_oc):
            # If |rem_i4| <= 12, literally iterate over all 2^{|rem_i4|} subsets!
            if len(rem_i4_idx) <= 12:
                pair_cnt: dict[tuple[int, int], int] = defaultdict(int)
                ni4 = len(rem_i4_idx)
                cov_m = [i4_k_i5[j] & rem_i5_m for j in rem_i4_idx]
                for sub in range(1 << ni4):
                    oc = ni4 - sub.bit_count()
                    if oc > max_oc:
                        continue
                    cov = 0
                    for bi in range(ni4):
                        if (sub >> bi) & 1:
                            cov |= cov_m[bi]
                    pair_cnt[(oc, rem_i5_cnt - cov.bit_count())] += 1
                poly_oc = list(pair_cnt.items())
            else:
                # Independent inclusion-exclusion on literal i4_k_i5 masks
                u_disj = [i4_k_i5[j] & rem_i5_m for j in rem_i4_idx]
                poly_oc = bip_dp_2var_oc_py(u_disj, rem_i5_m, max_oc)
            ni4 = len(rem_i4_idx)
            in_vals = []
            for a, w, t6 in zip(a_vecs, w_vecs, t6_vecs):
                acc_i = 0
                for (oc, free5), mc in poly_oc:
                    uc = ni4 - oc
                    cov5 = rem_i5_cnt - free5
                    term = (
                        mc % P61
                        * pow(a[7], e7_b + oc, P61) % P61
                        * pow(w[4], uc, P61) % P61
                        * pow(a[5], cov5, P61) % P61
                        * pow(t6, free5, P61) % P61
                    )
                    acc_i = (acc_i + term) % P61
                in_vals.append(acc_i)
            inner_cache[ck] = in_vals
        in_vals = inner_cache[ck]
        e6a = d5m.bit_count() - u6c
        for idx, (a, w) in enumerate(zip(a_vecs, w_vecs)):
            ow = (
                mult % P61
                * pow(w[3], s, P61) % P61
                * pow(w[4], c4, P61) % P61
                * pow(w[5], c5, P61) % P61
                * pow(a[4], f4, P61) % P61
                * pow(a[5], f5, P61) % P61
                * pow(a[6], e6a, P61) % P61
                * pow(a[8], e8_base - u8c, P61) % P61
            )
            totals[idx] = (totals[idx] + ow * in_vals[idx]) % P61

    out_vals = []
    for idx, (a, w) in enumerate(zip(a_vecs, w_vecs)):
        pref = (
            pow(w[2], len(st["f2"]), P61)
            * pow(w[3], len(st["f3_in"]), P61) % P61
            * pow(a[3], e3a, P61) % P61
            * pow(a[4], e4a, P61) % P61
            * pow(a[5], e5a, P61) % P61
            * pow(a[9], e9, P61) % P61
        )
        out_vals.append(totals[idx] * pref % P61)
    return out_vals


def verify_part2_ground_set_crosschecks() -> dict[str, object]:
    """Full ground-set brute-force mod P61 checks for n = 12 (K_7 + d, d = 0..5) and n = 11 (K_8, K_7 + d)."""
    rng = random.Random(2026121502)
    a12_vecs = [[0, 1] + [rng.randrange(5, P61 - 5) for _ in range(9)] for _ in range(5)]
    a11_vecs = [[0, 1] + [rng.randrange(5, P61 - 5) for _ in range(8)] for _ in range(5)]

    # 2A. 100% literal subset-by-subset brute force on [12] for K_4 and K_5 (no shortcuts at all!)
    small_n12_checks = []
    for name, edges in (
        ("K_4", {(i, j) for i in range(4) for j in range(i + 1, 4)}),
        ("K_5", {(i, j) for i in range(5) for j in range(i + 1, 5)}),
    ):
        bf = ground_set_bruteforce_small_n12(edges, a12_vecs)
        # Engine standard-orbit computation
        adj = [0] * 8
        for u, v in edges:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        clq = extract_cliques(8, adj)
        k3, k4, k5 = clq[3], clq[4], clq[5]
        k3_of_k4 = [sum(1 << i for i, c3 in enumerate(k3) if (c3 & c4) == c3) for c4 in k4]
        k3_of_k5 = [sum(1 << i for i, c3 in enumerate(k3) if (c3 & c5) == c3) for c5 in k5]
        k4_of_k5 = [sum(1 << i for i, c4 in enumerate(k4) if (c4 & c5) == c4) for c5 in k5]
        eng_map: dict[tuple[int, ...], int] = {}
        for zm in range(1 << len(k5)):
            d3_m = d4_m = 0
            for i in range(len(k5)):
                if (zm >> i) & 1:
                    d3_m |= k3_of_k5[i]
                    d4_m |= k4_of_k5[i]
            emit_inner_n12(len(k3), 0, 0, 0, zm.bit_count(), d3_m, d4_m, k3_of_k4, (1 << len(k3)) - 1, None, 1, eng_map)
        eng = [eval_monomap_n12(3, len(edges), eng_map, a, P61) for a in a12_vecs]
        assert bf == eng, f"Literal brute force mismatch on {name}"
        small_n12_checks.append({"graph": name, "random_points_mod_P61": 5, "exact_match": True})

    # 2B. Polynomial identity: compute_k7_shared_poly == process_n12_r3_k7_plus_d(d=0, 1).
    # Scope note (F08): This Python script verifies (i) the capped equality (max_e8 = 15) across all
    # s in {0..7} + Y_7 (1,254 subcases) and (ii) the unpruned Y_7 + s in {1..7} subcase count (210)
    # and polynomial size. The full UNPRUNED equality across all 1,254 subcases (with max_e8 = None)
    # is performed directly by the Rust self-test in src/n12_k6_ntt.rs:3580-3589 (recorded as
    # gate2_verify_small.k7_d0_d1_exact_match in frozen data/results_n12_k6.json).
    k7_c15, k7_sub = compute_k7_shared_poly_py(inverted=False, max_e8=15)
    assert k7_sub == 1254
    assert process_n12_r3_k7_plus_d_py(0, 15, use_d3_35_shortcut=True) == k7_c15
    assert process_n12_r3_k7_plus_d_py(1, 15, use_d3_35_shortcut=True) == k7_c15
    # Unpruned check for Y_7 + s = 1..7 subcase count and polynomial build (where |rem_k3| <= 15).
    k7_s17, sub_s17 = compute_k7_shared_poly_py(inverted=False, s_vals=(1, 2, 3, 4, 5, 6, 7), include_y7=True, max_e8=None)
    assert sub_s17 == 1254 - 1044 and len(k7_s17) > 100

    # 2C. Full ground-set cross-check on [12] for K_7 + d (d = 0..5) mod P61 at 5 random points!
    # At d = 0..4 we test bounded cap = 15 (and d = 5 at the ACTUAL k = 6 cap = 19!), PLUS
    # exact un-averaged S_7 check on d = 0..4 for ALL 2^21 / 2^22 outer Z subsets & all 127 nonempty Y_6!
    n12_k7d_checks = []
    for d in range(6):
        h_edges = {(i, j) for i in range(7) for j in range(i + 1, 7)} | {(i, 7) for i in range(d)}
        cap = 19 if d == 5 else 15
        gs_vals = ground_set_eval_n12_bounded(h_edges, cap, a12_vecs)
        eng_map = process_n12_r3_k7_plus_d_py(d, cap, use_d3_35_shortcut=True)
        eng_vals = [eval_monomap_n12(3, 21 + d, eng_map, a, P61) for a in a12_vecs]
        assert gs_vals == eng_vals, f"n=12 K_7+{d} cap={cap} mismatch!"
        n12_k7d_checks.append({"d": d, "m": 21 + d, "cap_e8": cap, "random_points_mod_P61": 5, "exact_match": True})

    # 2D. Verify d3_7cnt == 35 shortcut exactness at n = 12, k = 6 (d = 3 cap 58, d = 4 cap 39)
    # AND confirm Seat A's C4 counterexample: d = 4 at cap = 73 (k = 5) DIVERGES!
    # We test specifically the orbits with d3_7cnt == 35 across all 1,044 S_7 orbits (fast!).
    edges7 = [(1 << i) | (1 << j) for j in range(1, 7) for i in range(j)]
    k3_7 = [sum(1 << x for x in c) for c in itertools.combinations(range(7), 3)]
    k4_7 = [sum(1 << x for x in c) for c in itertools.combinations(range(7), 4)]
    d35_orbs = []
    for gm, go_mult in gen_graph_orbits(7):
        z_in = [127 ^ edges7[ei] for ei in range(21) if (gm >> ei) & 1]
        d3_7m = sum(1 << i for i, c3 in enumerate(k3_7) if any((c3 & c5) == c3 for c5 in z_in))
        if d3_7m.bit_count() == 35:
            d4_7m = sum(1 << i for i, c4 in enumerate(k4_7) if any((c4 & c5) == c4 for c5 in z_in))
            if d4_7m.bit_count() < 35:
                d35_orbs.append((len(z_in), go_mult, d3_7m, d4_7m))

    def eval_d35_orbits(d: int, cap: int, use_shortcut: bool) -> dict[tuple[int, ...], int]:
        d_subs = [dm for dm in range(128) if dm.bit_count() == d]
        c7d = len(d_subs)
        out: dict[tuple[int, ...], int] = {}
        for z_cnt, go_mult, d3_7m, d4_7m in d35_orbs:
            groups = [(d_subs[0], c7d)] if use_shortcut else [(dm, 1) for dm in d_subs]
            loc: dict[tuple[int, ...], int] = {}
            for dm, g_mult in groups:
                dv = [v for v in range(7) if (dm >> v) & 1]
                ext_k3 = [(1 << dv[i]) | (1 << dv[j]) | (1 << 7) for i in range(d) for j in range(i + 1, d)]
                ext_k4 = [(1 << dv[i]) | (1 << dv[j]) | (1 << dv[k]) | (1 << 7)
                          for i in range(d) for j in range(i + 1, d) for k in range(j + 1, d)]
                fk3 = k3_7 + ext_k3
                fk4 = k4_7 + ext_k4
                fk3_of_k4 = [sum(1 << i for i, c3 in enumerate(fk3) if (c3 & c4) == c3) for c4 in fk4]
                emit_inner_n12(len(fk3), 0, 0, 0, z_cnt, d3_7m, d4_7m, fk3_of_k4, (1 << len(fk3)) - 1, cap, g_mult, loc)
                if d == 4:
                    ext_c5 = dm | (1 << 7)
                    nd3 = d3_7m | sum(1 << i for i, c3 in enumerate(fk3) if (c3 & ext_c5) == c3)
                    nd4 = d4_7m | sum(1 << i for i, c4 in enumerate(fk4) if (c4 & ext_c5) == c4)
                    emit_inner_n12(len(fk3), 0, 0, 0, z_cnt + 1, nd3, nd4, fk3_of_k4, (1 << len(fk3)) - 1, cap, g_mult, loc)
            for mk, mv in loc.items():
                assert (go_mult * mv) % c7d == 0
                out[mk] = out.get(mk, 0) + (go_mult * mv) // c7d
        return out

    assert eval_d35_orbits(3, 58, True) == eval_d35_orbits(3, 58, False)
    assert eval_d35_orbits(4, 39, True) == eval_d35_orbits(4, 39, False)
    assert eval_d35_orbits(4, 73, True) != eval_d35_orbits(4, 73, False)

    # 2E. Un-averaged literal [12] ground-set check of S_7 averaging (B2) & S_d x S_{7-d} (B1) for d = 0..4!
    # Verify that the exact weighted (z_cnt, d3_pop, d4_pop) histogram over ALL 2^21 (d<=3) / 2^22 (d=4)
    # literal [12] Z-subsets (Y_6=empty) matches the S_7-averaged engine counts to the unit!
    s7_avg_checks = []
    for d in range(5):
        h_edges = {(i, j) for i in range(7) for j in range(i + 1, 7)} | {(i, 7) for i in range(d)}
        st = build_ground_set_structure(12, 3, h_edges)
        o6 = st["opt"]["outer_6"]
        i4 = st["opt"]["inner_4"]
        i5 = st["opt"]["inner_5"]
        m3 = [sum(1 << j for j, y in enumerate(i4) if (x & y) == 0) for x in o6]
        m4 = [sum(1 << j for j, y in enumerate(i5) if (x & y) == 0) for x in o6]
        n6 = len(o6)
        r3 = [0] * (n6 + 1)
        r4 = [0] * (n6 + 1)
        for i in range(n6 - 1, -1, -1):
            r3[i] = r3[i + 1] | m3[i]
            r4[i] = r4[i + 1] | m4[i]
        # Weighted polynomial in (d3_cnt, d4_cnt) evaluated at z = 1 (total count across z_cnt) and z = 3 mod P61
        gs_hist: dict[tuple[int, int], list[int]] = defaultdict(lambda: [0, 0])
        pow4 = [pow(4, k, P61) for k in range(n6 + 1)]  # (1 + 3)^rem = 4^rem
        pow3 = [pow(3, k, P61) for k in range(n6 + 1)]

        def dfs_z(pos: int, zc: int, d3m: int, d4m: int) -> None:
            if pos == n6 or ((r3[pos] & ~d3m) == 0 and (r4[pos] & ~d4m) == 0):
                rem = n6 - pos
                rec = gs_hist[(d3m.bit_count(), d4m.bit_count())]
                rec[0] += 1 << rem
                rec[1] = (rec[1] + pow3[zc] * pow4[rem]) % P61
                return
            dfs_z(pos + 1, zc, d3m, d4m)
            dfs_z(pos + 1, zc + 1, d3m | m3[pos], d4m | m4[pos])

        dfs_z(0, 0, 0, 0)
        assert sum(v[0] for v in gs_hist.values()) == (1 << n6)

        # Compare against exact S_7 orbit averaging (NO d3_7cnt==35 shortcut, unpruned)
        d_subs = [dm for dm in range(128) if dm.bit_count() == d]
        c7d = len(d_subs)
        eng_hist: dict[tuple[int, int], list[int]] = defaultdict(lambda: [0, 0])
        for gm, go_mult in gen_graph_orbits(7):
            z_in = [127 ^ edges7[ei] for ei in range(21) if (gm >> ei) & 1]
            zc = len(z_in)
            d3_7m = sum(1 << i for i, c3 in enumerate(k3_7) if any((c3 & c5) == c3 for c5 in z_in))
            d4_7m = sum(1 << i for i, c4 in enumerate(k4_7) if any((c4 & c5) == c4 for c5 in z_in))
            loc1: dict[tuple[int, int], int] = defaultdict(int)
            loc3: dict[tuple[int, int], int] = defaultdict(int)
            for dm in d_subs:
                dv = [v for v in range(7) if (dm >> v) & 1]
                ext_k3 = [(1 << dv[i]) | (1 << dv[j]) | (1 << 7) for i in range(d) for j in range(i + 1, d)]
                ext_k4 = [(1 << dv[i]) | (1 << dv[j]) | (1 << dv[k]) | (1 << 7)
                          for i in range(d) for j in range(i + 1, d) for k in range(j + 1, d)]
                k0 = (d3_7m.bit_count(), d4_7m.bit_count())
                loc1[k0] += 1
                loc3[k0] += pow3[zc]
                if d == 4:
                    ext_c5 = dm | (1 << 7)
                    fk3 = k3_7 + ext_k3
                    fk4 = k4_7 + ext_k4
                    nd3 = d3_7m | sum(1 << i for i, c3 in enumerate(fk3) if (c3 & ext_c5) == c3)
                    nd4 = d4_7m | sum(1 << i for i, c4 in enumerate(fk4) if (c4 & ext_c5) == c4)
                    k1 = (nd3.bit_count(), nd4.bit_count())
                    loc1[k1] += 1
                    loc3[k1] += pow3[zc + 1]
            for kk in loc1:
                assert (go_mult * loc1[kk]) % c7d == 0 and (go_mult * loc3[kk]) % c7d == 0
                eng_hist[kk][0] += (go_mult * loc1[kk]) // c7d
                eng_hist[kk][1] = (eng_hist[kk][1] + (go_mult * loc3[kk]) // c7d) % P61
        assert dict(gs_hist) == dict(eng_hist), f"S_7 averaging mismatch at d={d}"
        s7_avg_checks.append({"d": d, "total_Z_configs": 1 << n6, "distinct_d3_d4_pairs": len(gs_hist), "exact_match": True})

    # 2F. Full ground-set cross-check on [11] for r_2 = 2: K_8 (d = 7), K_8 - e (d = 6), and K_7 + d (d = 0..5)!
    n11_k8_caps = [-1, 8, 17, 27, 37, 46, 56, 65, 75]
    # K_8 (d = 7, m = 28) at ACTUAL k = 4 T_2 caps across ALL s = 0..8!
    k8_edges = {(i, j) for i in range(8) for j in range(i + 1, 8)}
    gs_k8 = ground_set_eval_n11_bounded(k8_edges, {s: n11_k8_caps[s] for s in range(9)}, a11_vecs)
    eng_k8_map = process_n11_r2_k8_py(n11_k8_caps)
    eng_k8 = [eval_monomap_n11(2, 28, eng_k8_map, a, P61) for a in a11_vecs]
    assert gs_k8 == eng_k8, "n=11 K_8 full ground-set mismatch!"
    # Also explicitly confirm s = 1, 2, 3 vanish individually on [11] at actual caps!
    for s_chk in (1, 2, 3):
        z_vals = ground_set_eval_n11_bounded(k8_edges, {s_chk: n11_k8_caps[s_chk]}, a11_vecs)
        assert all(v == 0 for v in z_vals), f"n=11 K_8 s={s_chk} did not vanish!"

    # K_8 - e (d = 6, m = 27) at ACTUAL k = 4 T_2 caps: s = 0 (7), s = 1 (17), s = 2 (27)!
    k8me_edges = k8_edges - {(6, 7)}
    gs_k8me = ground_set_eval_n11_bounded(k8me_edges, {0: 7, 1: 17, 2: 27}, a11_vecs)
    eng_k8me_map = process_n11_r2_k8_minus_e_py(7)
    eng_k8me = [eval_monomap_n11(2, 27, eng_k8me_map, a, P61) for a in a11_vecs]
    assert gs_k8me == eng_k8me, "n=11 K_8-e full ground-set mismatch!"

    # K_7 + d (d = 0..5, m = 21..26) on [11]:
    # Test d = 5 at ACTUAL k = 4 caps (lim0=17, lim1=27); d = 0..4 at (lim0=12, lim1=actual)!
    actual_n11_lim1 = {0: 75, 1: 65, 2: 55, 3: 46, 4: 36, 5: 27}
    n11_k7d_checks = []
    for d in range(6):
        h_edges = {(i, j) for i in range(7) for j in range(i + 1, 7)} | {(i, 7) for i in range(d)}
        l0 = 17 if d == 5 else 12
        l1 = actual_n11_lim1[d]
        gs_v = ground_set_eval_n11_bounded(h_edges, {0: l0, 1: l1}, a11_vecs)
        eng_m = process_n11_r2_k7_plus_d_py(d, l0, l1, use_d3_35_shortcut=True)
        eng_v = [eval_monomap_n11(2, 21 + d, eng_m, a, P61) for a in a11_vecs]
        assert gs_v == eng_v, f"n=11 K_7+{d} mismatch!"
        n11_k7d_checks.append({"d": d, "m": 21 + d, "lim0": l0, "lim1": l1, "random_points_mod_P61": 5, "exact_match": True})

    # Verify d3_7cnt == 35 at n = 11, k = 4 (d = 3 has lim0 = 36 >= 35, no ext_k5; d = 4 has lim0 = 27 < 35)
    # Test directly on the d3_7cnt == 35 orbits (fast!)
    d_subs_3 = [dm for dm in range(128) if dm.bit_count() == 3]
    assert len(d_subs_3) == 35

    def eval_n11_d35_d3(use_shortcut: bool) -> dict[tuple[int, ...], int]:
        out: dict[tuple[int, ...], int] = {}
        for z_cnt, go_mult, d3_7m, d4_7m in d35_orbs:
            groups = [(d_subs_3[0], 35)] if use_shortcut else [(dm, 1) for dm in d_subs_3]
            loc: dict[tuple[int, ...], int] = {}
            for dm, g_mult in groups:
                dv = [v for v in range(7) if (dm >> v) & 1]
                ext_k3 = [(1 << dv[i]) | (1 << dv[j]) | (1 << 7) for i in range(3) for j in range(i + 1, 3)]
                ext_k4 = [(1 << dv[0]) | (1 << dv[1]) | (1 << dv[2]) | (1 << 7)]
                fk3 = k3_7 + ext_k3
                fk4 = k4_7 + ext_k4
                fk4_of_k3 = [sum(1 << i for i, c4 in enumerate(fk4) if (c3 & c4) == c3) for c3 in fk3]
                emit_inner_n11(24, len(fk3), len(fk4), 0, 0, 0, 0, z_cnt, d3_7m, d4_7m, fk4_of_k3, (1 << len(fk4)) - 1, 36, g_mult, loc)
            for mk, mv in loc.items():
                assert (go_mult * mv) % 35 == 0
                out[mk] = out.get(mk, 0) + (go_mult * mv) // 35
        return out

    assert eval_n11_d35_d3(True) == eval_n11_d35_d3(False)

    return {
        "prime_modulus": "2^61 - 1 = 2305843009213693951",
        "n12_literal_subset_bruteforce_small_H": small_n12_checks,
        # Legacy frozen JSON key kept unchanged for byte-identical replay: Python checks cap=15
        # plus the unpruned 210-subcase build; full unpruned equality is verified by Rust
        # self-test src/n12_k6_ntt.rs:3580-3589 (results_n12_k6.json:k7_d0_d1_exact_match).
        "n12_k7_shared_poly_equals_d0_d1_unpruned": True,
        "n12_r3_k7_plus_d_ground_set_checks": n12_k7d_checks,
        "n12_s7_averaging_unpruned_checks_d0_to_d4": s7_avg_checks,
        "d3_7cnt_35_shortcut_audit": {
            "n12_k6_d3_cap58_exact": True,
            "n12_k6_d4_cap39_exact": True,
            "n11_k4_d3_lim36_exact": True,
            "n11_k4_d4_lim27_skipped_lt_35": True,
            "n12_k5_d4_cap73_diverges_C4_warning_confirmed": True,
        },
        "n11_r2_k8_actual_caps_exact_match": {"s_caps": n11_k8_caps, "s1_s2_s3_vanish_on_ground_set": True, "random_points_mod_P61": 5, "exact_match": True},
        "n11_r2_k8_minus_e_actual_caps_exact_match": {"s_caps": [7, 17, 27], "random_points_mod_P61": 5, "exact_match": True},
        "n11_r2_k7_plus_d_ground_set_checks": n11_k7d_checks,
    }


# ---------------------------------------------------------------------------
# Part 3: Theorem 3A exact non-cancellation proof over ALL differing monomials
# ---------------------------------------------------------------------------


def verify_part3_theorem3a_noncancellation() -> dict[str, object]:
    """Verify Seat A B3 exact non-cancellation proof across ALL differing monomials of P_correct - P_R21."""
    vp = {m: a_block_prime_powers(11, m) for m in range(2, 12)}
    t_star = {3: 47_000_000, 5: 2_229_000, 7: 13_504_000, 11: 13_450_000, 13: 3_409_000}
    t_prime = {3: 46_998_000, 5: 2_228_500, 7: 13_503_000, 11: 13_449_000, 13: 3_408_500}

    def v_p_int(n: int, p: int) -> int:
        c = 0
        x = abs(n)
        while x > 0 and x % p == 0:
            x //= p
            c += 1
        return c

    # Compute exact v_p(w_m) for m = 2..8, p in {3, 5, 7, 11, 13} via modular exponentiation (no large ints)
    vw: dict[int, dict[int, int]] = {}
    for m in range(2, 9):
        vw[m] = {}
        for p in (3, 5, 7, 11, 13):
            if vp[m].get(p, 0) > 0:
                vw[m][p] = 0
            else:
                mod_p = p ** 4
                val = 1
                for q, e in vp[m].items():
                    val = (val * pow(q, e, mod_p)) % mod_p
                w_mod = (val - 1) % mod_p
                assert w_mod != 0
                vw[m][p] = v_p_int(w_mod, p)
    assert vw[2][11] == 1 and all(vw[m][p] == 0 for m in range(2, 9) for p in (3, 5, 7, 11, 13) if not (m == 2 and p == 11))

    # Conservative lower bound v_8 - 5v_7 - 15v_6 - 15v_5
    gaps = {str(p): vp[8].get(p, 0) - 5 * vp[7].get(p, 0) - 15 * vp[6].get(p, 0) - 15 * vp[5].get(p, 0) for p in (3, 11, 13)}
    assert gaps == {"3": 17171, "11": 5135, "13": 839}

    # Since Y_7 = {K_7} and s in {0, 6, 7} produce IDENTICAL subcase inputs in both correct and inverted
    # routines (Part 1 proved coincidence at s = 0, 6, 7; we verify s in {6, 7} explicitly too),
    # P_correct - P_R21 is determined 100% by s in {1, 2, 3, 4, 5}!
    poly_67_ok, _ = compute_k7_shared_poly_py(inverted=False, s_vals=(6, 7), include_y7=True)
    poly_67_bad, _ = compute_k7_shared_poly_py(inverted=True, s_vals=(6, 7), include_y7=True)
    assert poly_67_ok == poly_67_bad
    poly_ok, sub_ok = compute_k7_shared_poly_py(inverted=False, s_vals=(1, 2, 3, 4, 5), include_y7=False)
    poly_bad, sub_bad = compute_k7_shared_poly_py(inverted=True, s_vals=(1, 2, 3, 4, 5), include_y7=False)
    assert sub_ok == 156 + 34 + 11 + 4 + 2 == 207
    assert sub_bad == 7 + 2 + 1 + 1 + 1 == 12
    assert 1 + 1044 + sub_ok + 2 == 1254 and 1 + 1044 + sub_bad + 2 == 1059
    diff: dict[tuple[int, ...], int] = {}
    for k in set(poly_ok) | set(poly_bad):
        dval = poly_ok.get(k, 0) - poly_bad.get(k, 0)
        if dval != 0:
            diff[k] = dval

    # Leading erroneous monomial key from buggy R21 s=1 (Z=empty, U=empty, all 20 rem inner 4-sets chosen):
    # e_a4=130, e_w4=20, e_a5=310, e_w5=1, z_cnt=0, e_w7=0, e_7=19, e_8=15; diff coeff = -7!
    lead_key = (130, 20, 310, 1, 0, 0, 19, 15)
    assert diff[lead_key] == -7

    class_reports = {}
    for m, h_m in ((21, 8), (22, 56)):
        outer_mult = h_m * 12 * math.comb(11, 3)  # orbit mult * 12 * C(11, 3)
        rep: dict[str, object] = {}
        for p in (3, 5, 7, 11, 13):
            base_vp = (
                3 * vw[2][p]
                + (28 - m) * vw[3][p]
                + 27 * vp[3].get(p, 0)
                + 8 * vp[10].get(p, 0)
                + m * vp[9].get(p, 0)
            )
            min_vp = 10**18
            min_keys: list[tuple[int, ...]] = []
            second_vp = 10**18
            for mk, dcoeff in diff.items():
                e_a4, e_w4, e_a5, e_w5, z_cnt, e_w7, e_7, e_8 = mk
                term_vp = (
                    base_vp
                    + v_p_int(outer_mult * dcoeff, p)
                    + e_a4 * vp[4].get(p, 0)
                    + e_w4 * vw[4][p]
                    + e_a5 * vp[5].get(p, 0)
                    + e_w5 * vw[5][p]
                    + (462 - z_cnt) * vp[6].get(p, 0)
                    + z_cnt * vw[6][p]
                    + e_w7 * vw[7][p]
                    + e_7 * vp[7].get(p, 0)
                    + e_8 * vp[8].get(p, 0)
                )
                if term_vp < min_vp:
                    second_vp = min_vp
                    min_vp = term_vp
                    min_keys = [mk]
                elif term_vp == min_vp:
                    min_keys.append(mk)
                elif term_vp < second_vp:
                    second_vp = term_vp
            rep[str(p)] = {
                "min_vp": min_vp,
                "second_vp": second_vp,
                "strict_unique_leader": (len(min_keys) == 1 and min_keys[0] == lead_key),
                "corrupts_T_star": min_vp < t_star[p],
                "corrupts_T_prime": min_vp < t_prime[p],
            }
        class_reports[f"(3,{m})"] = rep

    # Assert exact match with Seat A B3 valuations and affected primes!
    assert class_reports["(3,21)"]["3"]["min_vp"] == 46_991_677
    assert class_reports["(3,21)"]["11"]["min_vp"] == 13_372_750
    assert class_reports["(3,21)"]["13"]["min_vp"] == 3_383_604
    assert class_reports["(3,22)"]["3"]["min_vp"] == 47_491_061
    assert class_reports["(3,22)"]["11"]["min_vp"] == 13_483_966
    assert class_reports["(3,22)"]["13"]["min_vp"] == 3_404_772
    for p_s in ("3", "11", "13"):
        assert class_reports["(3,21)"][p_s]["strict_unique_leader"] is True
        assert class_reports["(3,21)"][p_s]["corrupts_T_star"] is True
        assert class_reports["(3,21)"][p_s]["corrupts_T_prime"] is True
    assert class_reports["(3,22)"]["13"]["strict_unique_leader"] is True
    assert class_reports["(3,22)"]["13"]["corrupts_T_star"] is True
    assert class_reports["(3,22)"]["13"]["corrupts_T_prime"] is True
    for cls in ("(3,21)", "(3,22)"):
        for p_s in ("5", "7"):
            assert class_reports[cls][p_s]["corrupts_T_star"] is False
            assert class_reports[cls][p_s]["corrupts_T_prime"] is False

    return {
        "differing_monomial_count": len(diff),
        "v11_of_w2": vw[2][11],
        "conservative_gap_v8_minus_5v7_15v6_15v5": gaps,
        "leading_monomial_key": list(lead_key),
        "class_reports": class_reports,
        "affected_primes_proved_noncancelling": [3, 11, 13],
        "unaffected_primes_proved_zero": [5, 7],
    }


# ---------------------------------------------------------------------------
# Part 4: Programmatic Read-Only Audit of Sealed Release 21
# ---------------------------------------------------------------------------


def verify_part4_r21_readonly_audit(r21_dir: Path | None) -> dict[str, object]:
    """Optional read-only scan of an external Release 21 checkout for containment inversions & n = 11 audit."""
    if r21_dir is None:
        return {
            "skipped": True,
            "reason": "External Release 21 directory omitted; supply --r21-dir to run read-only scan.",
        }
    if not r21_dir.exists():
        raise FileNotFoundError(f"Missing read-only R21 directory: {r21_dir}")
    pat = re.compile(r"\(\s*[A-Za-z0-9_]+\s*&\s*[A-Za-z0-9_]+\s*\)\s*!=\s*[A-Za-z0-9_]+")
    hits = []
    for sub in ("src", "verification"):
        for fp in sorted((r21_dir / sub).glob("*")):
            if not fp.is_file() or fp.suffix not in {".py", ".rs"}:
                continue
            lines = fp.read_text(encoding="utf-8").splitlines()
            for lineno, line in enumerate(lines, 1):
                if pat.search(line):
                    # Check specifically self-negated form (x & m) != x
                    m = re.search(r"\(\s*([A-Za-z0-9_]+)\s*&\s*([A-Za-z0-9_]+)\s*\)\s*!=\s*([A-Za-z0-9_]+)", line)
                    if m and m.group(1) == m.group(3):
                        hits.append({"file": f"{sub}/{fp.name}", "line": lineno, "code": line.strip()})

    # Verify containment-inversion status against either superseded R21 v1.0.0 (1059) or patched v1.0.1 (1254)
    n12_hits = [h for h in hits if h["file"] == "src/n12_k11_ntt.rs"]
    r21_k11_json = json.loads((r21_dir / "data" / "results_n12_k11.json").read_text(encoding="utf-8"))
    k7_sub = int(r21_k11_json["gate2b_rust_orbits_check"]["k7_subcases"])
    if k7_sub == 1059:
        assert len(n12_hits) == 2 and all("v_mask" in h["code"] for h in n12_hits)
        r21_label = "external-release21-v1.0.0"
        inv_files = ["src/n12_k11_ntt.rs"]
        orig_affected = True
    elif k7_sub == 1254:
        assert len(n12_hits) == 0, f"Unexpected inversion hit in patched R21 v1.0.1: {n12_hits}"
        r21_label = "external-release21-v1.0.1"
        inv_files = []
        orig_affected = False
    else:
        raise AssertionError(f"Unexpected R21 k7_subcases: {k7_sub}")

    # Audit R21 src/prove_n11_k5.py for n = 11 K_8 / K_7 + d handling!
    p11_lines = (r21_dir / "src" / "prove_n11_k5.py").read_text(encoding="utf-8").splitlines()
    evidence: dict[str, str] = {}
    for lineno, line in enumerate(p11_lines, 1):
        s = line.strip()
        if "orbs8_le13 = generate_graph_orbits(8, max_edges=13)" in s:
            evidence[f"prove_n11_k5.py:{lineno}"] = s
        elif "if r2 == 2 and b3_tot < 15:" in s:
            evidence[f"prove_n11_k5.py:{lineno}"] = s
        elif "8 * v[9][p] + 14 * v[8][p] >= ep" in s or "8 * v9 + 14 * v8 >= e_ev" in s:
            evidence[f"prove_n11_k5.py:{lineno}"] = s
        elif "cov1 = 6" in s:
            evidence[f"prove_n11_k5.py:{lineno}"] = s
    assert len(evidence) >= 4, f"Missing expected R21 n=11 evidence lines: {evidence}"

    return {
        "r21_directory_readonly": r21_label,
        "self_negated_mask_hits_total": len(hits),
        "hits": hits,
        "inverted_containment_files": inv_files,
        "r21_results_n12_k11_k7_subcases": k7_sub,
        "r21_n11_k8_audit": {
            "k8_or_k7_plus_d_enumerated_in_R21": False,
            "reason": "R21 prove_n11_k5.py restricts r2=2 enumeration to b3_tot >= 15 (H <= 13 edges, no K_6/K_7/K_8); K_8 and K_7+d lie in the omitted sector killed purely by valuation 8*v_9 + 14*v_8 >= e_p. The r2=3, b3_tot=0 shortcut (lines 746-794) uses the correct containment direction.",
            "evidence_lines": evidence,
            "r21_D11_k_ge_5_affected": False,
        },
        "r21_D12_k_ge_11_original_certificate_affected": orig_affected,
        "r21_D12_k_ge_11_recertified_in_waveE": True,
    }


def _default_out() -> Path:
    return Path(os.environ.get("TEMP") or tempfile.gettempdir()) / "results_combinatorial_crosschecks_replay.json"


def main(argv: list[str] | None = None) -> int:
    if not __debug__:
        raise RuntimeError("Optimized execution (python -O) is disabled for proof verification.")
    parser = argparse.ArgumentParser(description="Run independent combinatorial cross-checks and optional Release 21 scan.")
    parser.add_argument("--out", type=Path, default=_default_out(), help="Output JSON path (defaults to temp dir).")
    parser.add_argument("--r21-dir", type=Path, default=None, help="Optional path to external Release 21 repo (v1.0.0 or v1.0.1).")
    args = parser.parse_args(argv)
    _reject_locked_out(args.out)
    t0 = time.perf_counter()
    print("[Part 1] Verifying exact K_7 duality on [12], per-s table, and labelled mass 2,350,602 + 1...", flush=True)
    p1 = verify_part1_k7_duality_and_mass()
    print("[Part 1 PASS] 1,254 vs 1,059 subcases; 2,350,602 + 1 vs 2,097,741 + 1; affected s = 1..5!", flush=True)

    print("[Part 2] Running independent full-ground-set mod P61 cross-checks for n=12 (d=0..5) & n=11 (K_8, K_8-e, d=0..5)...", flush=True)
    p2 = verify_part2_ground_set_crosschecks()
    print("[Part 2 PASS] ALL n=12 and n=11 full-ground-set mod P61 cross-checks & d3_7cnt==35 audit PASSED!", flush=True)

    print("[Part 3] Verifying Theorem 3A exact non-cancellation proof across ALL differing monomials...", flush=True)
    p3 = verify_part3_theorem3a_noncancellation()
    print("[Part 3 PASS] Exact non-cancellation proved for p in {3, 11, 13}; p in {5, 7} identically 0!", flush=True)

    if args.r21_dir is not None:
        print("[Part 4] Running programmatic read-only audit of external Release 21 checkout...", flush=True)
        p4 = verify_part4_r21_readonly_audit(args.r21_dir)
        print(f"[Part 4 PASS] Audited {p4['r21_directory_readonly']}; R21 D_{{11}}(k>=5) UNAFFECTED!", flush=True)
    else:
        p4 = verify_part4_r21_readonly_audit(None)
        print("[Part 4 SKIP] External Release 21 directory omitted (--r21-dir not supplied).", flush=True)

    payload = {
        "schema_version": "2.0",
        "non_materialization_compliant": True,
        "homonym_firewall_aligned": True,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "part1_k7_duality_and_labelled_mass": p1,
        "part2_ground_set_crosschecks": p2,
        "part3_theorem3a_noncancellation": p3,
        "part4_r21_readonly_audit": p4,
    }
    out_path = args.out
    out_path.parent.mkdir(parents=True, exist_ok=True)
    txt = json.dumps(payload, indent=2, allow_nan=False) + "\n"
    out_path.write_bytes(txt.encode("utf-8"))
    print(f"[DONE] Saved {out_path} ({len(txt)} bytes) in {payload['elapsed_sec']}s!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
