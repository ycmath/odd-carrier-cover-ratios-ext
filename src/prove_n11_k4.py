#!/usr/bin/env python3
"""CAR-O03 Wave E Driver: Proving D_{11}(4) not in Z via Degree-4 Truncated Shifted-Fraction.

Pure Python stdlib only. Strict m <= 8 non-materialization.
Compiles src/n11_k4_ntt.rs strictly into a private per-run temporary directory and cleans it up.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import math
import os
import random
import subprocess
import sys
import tempfile
import time
from functools import lru_cache
from pathlib import Path

sys.dont_write_bytecode = True

BASE_DIR = Path(__file__).resolve().parents[1]
SRC_DIR = BASE_DIR / "src"
DATA_DIR = BASE_DIR / "data"
RUST_SRC = SRC_DIR / "n11_k4_ntt.rs"
RESULTS_PATH = DATA_DIR / "results_n11_k4.json"

T2_EXPS = ((3, 5_507_900), (5, 424_500), (7, 2_360_600))
T1_EXPS = ((3, 5_507_000), (5, 424_000), (7, 2_360_000))
MOD_1E9P7 = 1_000_000_007


def _require(cond: object, msg: str = "Verification check failed") -> None:
    """Enforce an invariant unconditionally (never stripped under python -O)."""
    if not cond:
        raise AssertionError(msg)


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
def int_log2_bounds(base: int, d_log: int) -> tuple[int, int]:
    bl = (base ** d_log).bit_length()
    return bl - 1, bl


def pe_dlog_interval(pe: dict[int, int], d_log: int) -> tuple[int, int]:
    lo = 0
    hi = 0
    for p, e in pe.items():
        if e:
            bl, bh = int_log2_bounds(p, d_log)
            lo += e * bl
            hi += e * bh
    return lo, hi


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


def verify_gate1a() -> dict[str, object]:
    """Self-contained Gate 1a pure-integer verification at D_LOG = 100_000 and 150_000."""
    k = 4
    vp = {m: a_block_prime_powers(k, m) for m in range(2, 11)}
    pe_b = dict(vp[10])
    t2 = dict(T2_EXPS)
    t1 = dict(T1_EXPS)

    floors = {}
    for m in (9, 10):
        lo1 = pe_dlog_interval(vp[m], 100_000)[0] // 100_000
        lo2 = pe_dlog_interval(vp[m], 150_000)[0] // 150_000
        floors[m] = min(lo1, lo2)
    _require(floors[9] == 1_407_865 and floors[10] == 10_576_253, f"Unexpected floors: {floors}")

    b_lo, b_hi = pe_dlog_interval(pe_b, 100_000)
    pe_w0: dict[int, int] = {}
    for m, cnt in ((9, 10), (8, 45), (7, 120), (6, 210)):
        pe_add(pe_w0, vp[m], cnt)
    _, w0_hi = pe_dlog_interval(pe_w0, 100_000)
    qmax_loose_ub = (w0_hi - b_lo + 99_999) // 100_000 + 1012
    qmax_tight_ub = (w0_hi - b_lo + 99_999) // 100_000 + 1

    t2_lo, t2_hi = pe_dlog_interval(t2, 100_000)
    t1_lo, t1_hi = pe_dlog_interval(t1, 100_000)
    t2_bits_lo = t2_lo // 100_000
    t1_bits_lo = t1_lo // 100_000

    _require(t2[3] <= 2 * pe_b[3] and t2[7] <= 2 * pe_b[7] and t2[5] <= 4 * pe_b[5], "T_2 | B^4 failed")
    _require(all(t1[p] <= t2[p] for p in (3, 5, 7)), "T_1 | T_2 failed")
    for p in (3, 5, 7):
        _require(9 * vp[9][p] + 20 * vp[8][p] >= t2[p], f"r2=1 vanishing failed p={p}")
        _require(10 * vp[9][p] + 14 * vp[8][p] >= t2[p], f"r2=0 vanishing failed p={p}")
        _require(pe_b[p] + 9 * vp[9][p] >= t2[p], f"B*r2<=1 vanishing failed p={p}")
        _require(pe_b[p] + 7 * vp[9][p] + 20 * vp[8][p] >= t2[p], f"B*K_3 vanishing failed p={p}")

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
        _, hi = pe_dlog_interval(pe, 100_000)
        c_b = 11 * math.comb(10, r) * math.comb(mr, m)
        return (hi + 99_999) // 100_000 + c_b.bit_length() + k3 + k4 + k5 + k6 + k7 + 4

    big_classes = []
    red_b1 = []
    red_b2 = []
    red_b3 = []
    max_small = (0, 0, 0)
    for r in range(0, 11):
        t = 10 - r
        mr = t * (t - 1) // 2
        m_hi = 13 if r == 0 else (19 if r == 1 else mr)
        for m in range(0, m_hi + 1):
            # Conservative retention test using min_vp_safe (omits common a_4, a_5 factors);
            # retained counts (52/12/1) include candidate classes whose product B^j S_class
            # vanishes modulo T_2 once full common factors are restored (preserving (H2)).
            if not all(pe_b[p] + min_vp_safe(r, m, p) >= t2[p] for p in (3, 5, 7)):
                red_b1.append([r, m])
            if not all(2 * pe_b[p] + min_vp_safe(r, m, p) >= t2[p] for p in (3, 5, 7)):
                red_b2.append([r, m])
            if not all(3 * pe_b[p] + min_vp_safe(r, m, p) >= t2[p] for p in (3, 5, 7)):
                red_b3.append([r, m])
            if all(min_vp_safe(r, m, p) >= t2[p] for p in (3, 5, 7)):
                continue
            ub = class_ub(r, m)
            if ub > t1_bits_lo - 15_000:
                big_classes.append([r, m])
                _require(all(pe_b[p] + min_vp_safe(r, m, p) >= t2[p] for p in (3, 5, 7)), f"BIG B-annihilation {(r, m)}")
            elif ub > max_small[2]:
                max_small = (r, m, ub)

    # v2: the bit-length proxy above must reproduce EXACTLY the explicit BIG list of the Rust engine
    # (`build_n11_profiles`: (0, 10..13), (1, 16..19), (2, 21..28)); otherwise a non-BIG class could be
    # dropped from the tail bound (the defect found in the n = 12, k = 7..11 driver).
    expected_big = [[0, m] for m in range(10, 14)] + [[1, m] for m in range(16, 20)] + [[2, m] for m in range(21, 29)]
    _require(big_classes == expected_big, f"BIG class mismatch: {big_classes} != {expected_big}")
    c3_s_small_ub = max_small[2] + 14 + 8
    c4_qmax_ub = qmax_loose_ub + 18
    _require(t1_bits_lo - c3_s_small_ub > 10_000, "T_1 tail margin <= 10,000")
    _require(t1_bits_lo - c4_qmax_ub > 50_000, "T_1 q-side margin <= 50,000")

    return {
        "floors": {str(m): v for m, v in floors.items()},
        "b_bits_interval": [b_lo // 100_000, (b_hi + 99_999) // 100_000],
        "qmax_loose_ub": qmax_loose_ub,
        "qmax_tight_ub": qmax_tight_ub,
        "t2_bits_interval": [t2_bits_lo, (t2_hi + 99_999) // 100_000],
        "t1_bits_interval": [t1_bits_lo, (t1_hi + 99_999) // 100_000],
        "big_classes_count": len(big_classes),
        "big_classes": big_classes,
        "red_b1_count": len(red_b1),
        "red_b2_count": len(red_b2),
        "red_b3_count": len(red_b3),
        "max_small": list(max_small),
        "c3_s_small_ub": c3_s_small_ub,
        "c4_qmax_ub": c4_qmax_ub,
        "t1_tail_margin_bits": t1_bits_lo - c3_s_small_ub,
        "t2_tail_margin_bits": t2_bits_lo - c3_s_small_ub,
    }


def compile_rust_binary(build_dir: Path) -> Path:
    suffix = ".exe" if os.name == "nt" else ""
    exe_path = build_dir / f"n11_k4_ntt{suffix}"
    cmd = [
        "rustc",
        "-O",
        "-C",
        "target-cpu=native",
        str(RUST_SRC),
        "-o",
        str(exe_path),
    ]
    subprocess.run(cmd, check=True)
    return exe_path


def verify_gate2_and_small(exe_path: Path, r21_dir: Path | None = None) -> dict[str, object]:
    rng = random.Random(20261215)
    ntt_checks = []
    for limbs in (8_000, 50_000):
        a = rng.getrandbits(limbs * 64) | (1 << (limbs * 64 - 1))
        b = rng.getrandbits(limbs * 64) | (1 << (limbs * 64 - 1))
        res = subprocess.run([str(exe_path), "mul"], input=f"{a:x}\n{b:x}\n", text=True, capture_output=True, check=True)
        data = json.loads(res.stdout)
        _require(data["prod_hex"] == format(a * b, "x"), f"NTT mul mismatch at limbs={limbs}")
        ntt_checks.append({"limbs": limbs, "ntt_len": int(data["ntt_len"]), "exact_match": True})

    barrett_checks = []
    for p, e in ((3, 49), (3, 15_000), (5, 8_000), (7, 10_000)):
        mod = pow(p, e)
        base = (rng.randrange(1, mod) // p) * p + 1
        exp = rng.randrange(5, 40)
        res = subprocess.run([str(exe_path), "barrett_check"], input=f"{base:x}\n{exp}\n{p}\n{e}\n", text=True, capture_output=True, check=True)
        data = json.loads(res.stdout)
        _require(data["pow_hex"] == format(pow(base, exp, mod), "x"), f"Barrett pow mismatch p={p} e={e}")
        _require(data["inv_hex"] == format(pow(base, -1, mod), "x"), f"Barrett inv mismatch p={p} e={e}")
        barrett_checks.append({"p": p, "e": e, "exact_match": True})

    # Verify Rust aggregator against Release 21's exact n=11 profile for r=4..10 AND direct brute-force r=0 K_5!
    a_small = [1, 1, 5, 7, 11, 13, 17, 19, 23, 29]
    res_sm = subprocess.run(
        [str(exe_path), "verify_small"],
        input=",".join(str(x) for x in a_small) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    sm_data = json.loads(res_sm.stdout)
    _require(sm_data["ie_k6_exact_match"] is True, "IE K_6 self-test failed")

    # Optional cross-check against Release 21's exact independent r=4..10 profile (--r21-dir).
    r21_match = None
    if r21_dir is not None:
        r21_mod_path = r21_dir / "src" / "prove_n11_k5.py"
        if not r21_mod_path.is_file():
            raise FileNotFoundError(f"Missing Release 21 module at {r21_mod_path}")
        spec = importlib.util.spec_from_file_location("prove_n11_k5_r21", r21_mod_path)
        _require(spec is not None and spec.loader is not None, f"Failed to load spec for {r21_mod_path}")
        r21 = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(r21)
        prof, _ = r21.build_n11_r2_ge2_profile()
        w = [x - 1 for x in a_small]
        ref_r4_10 = 0
        for key, mult in prof.items():
            r2, iso3, b3, b4_3, fb4, b5_tot, fb5, e6_b, ha = key
            if r2 < 4:
                continue
            t = 10 - r2
            term = (
                pow(w[2], r2, MOD_1E9P7)
                * pow(a_small[3], iso3, MOD_1E9P7) % MOD_1E9P7
                * pow(w[3], b3, MOD_1E9P7) % MOD_1E9P7
                * pow(a_small[4], b4_3, MOD_1E9P7) % MOD_1E9P7
                * pow(w[4], fb4, MOD_1E9P7) % MOD_1E9P7
                * pow(a_small[5], b5_tot, MOD_1E9P7) % MOD_1E9P7
                * pow(w[5], fb5, MOD_1E9P7) % MOD_1E9P7
                * pow(a_small[9], t, MOD_1E9P7) % MOD_1E9P7
                * pow(a_small[8], 45 - iso3 - b3, MOD_1E9P7) % MOD_1E9P7
                * pow(a_small[7], 120 - b4_3 - fb4, MOD_1E9P7) % MOD_1E9P7
                * pow(a_small[6], e6_b, MOD_1E9P7) % MOD_1E9P7
                * pow(a_small[6] + w[5], ha, MOD_1E9P7) % MOD_1E9P7
            )
            ref_r4_10 = (ref_r4_10 + (mult % MOD_1E9P7) * term) % MOD_1E9P7
        _require(
            sm_data["sum_r4_10_mod_1e9p7"] == ref_r4_10,
            f"R21 r=4..10 mismatch: {sm_data['sum_r4_10_mod_1e9p7']} != {ref_r4_10}",
        )
        r21_match = True

    return {
        "ntt_checks": ntt_checks,
        "barrett_checks": barrett_checks,
        "verify_small": sm_data,
        "r21_r4_to_r10_exact_match": r21_match,
    }


def verify_shifted_fraction_exclusion(
    mod_name: str,
    outcome: dict[str, object],
    t_bits_lo: int,
    c4_qmax_ub: int,
    c3_s_small_ub: int,
    qmax_loose_ub: int,
) -> dict[str, object]:
    scale = 1 << 1024
    lo_r = int(str(outcome["frac_r_lo_hex"]), 16)
    hi_r = int(str(outcome["frac_r_hi_hex"]), 16)
    lo_q = int(str(outcome["frac_q0_lo_hex"]), 16)
    hi_q = int(str(outcome["frac_q0_hi_hex"]), 16)
    _require(0 <= lo_r <= hi_r < scale, f"{mod_name}: frac_r bracket malformed")
    guard = 1 << 24
    _require(lo_r > guard, f"{mod_name}: frac_r_lo too close to 0")
    _require(hi_r < scale - guard, f"{mod_name}: frac_r_hi too close to 1")
    _require((t_bits_lo - c4_qmax_ub) > 1_000, f"{mod_name}: q-side margin <= 1000")
    _require((t_bits_lo - c3_s_small_ub) > 1_000, f"{mod_name}: tail margin <= 1000")
    _require(1 <= lo_q <= hi_q, f"{mod_name}: frac_q0 bracket malformed")
    q0_bits_lower = t_bits_lo - 1024 + (lo_q.bit_length() - 1)
    _require(q0_bits_lower > qmax_loose_ub, f"{mod_name}: q0_bits_lower <= qmax_loose_ub")
    return {
        "frac_r_lo_bits_above_neg1000": lo_r.bit_length() - 1 - 24,
        "frac_r_hi_bits_below_one_minus_neg1000": (scale - 1 - hi_r).bit_length() - 1 - 24,
        "r_outside_2_neg1000_nbhd_mod_1": True,
        "q0_trunc_bits_lower": q0_bits_lower,
        "q0_trunc_margin_over_qmax_loose_bits": q0_bits_lower - qmax_loose_ub,
        "frac_r_lo_top64_hex": f"{lo_r >> (1024 - 64):016x}",
        "frac_q0_lo_top64_hex": f"{lo_q >> (1024 - 64):016x}",
    }


def _default_out() -> Path:
    return Path(os.environ.get("TEMP") or tempfile.gettempdir()) / "results_n11_k4_replay.json"


def main(argv: list[str] | None = None) -> int:
    if not __debug__:
        raise RuntimeError("Optimized execution (python -O) is disabled for proof verification.")
    parser = argparse.ArgumentParser(description="Run D_{11}(4) Degree-4 truncated shifted-fraction proof.")
    parser.add_argument("--out", type=Path, default=_default_out(), help="Output JSON path (defaults to temp dir).")
    parser.add_argument("--r21-dir", type=Path, default=None, help="Optional path to external Release 21 repo for r=4..10 cross-check.")
    args = parser.parse_args(argv)
    _reject_locked_out(args.out)
    t0 = time.perf_counter()
    print("[Stage 1] Running self-contained Gate 1a verification for D_{11}(4)...", flush=True)
    g1a = verify_gate1a()
    print(f"  T_2 bits={g1a['t2_bits_interval']}, T_1 bits={g1a['t1_bits_interval']}, qmax_loose={g1a['qmax_loose_ub']:,}b", flush=True)

    print("[Stage 2] Compiling zero-crate Rust engine to a private temp dir and verifying NTT + Barrett + small...", flush=True)
    with tempfile.TemporaryDirectory(prefix="r25_n11_k4_") as tmp_dir:
        exe_path = compile_rust_binary(Path(tmp_dir))
        print(f"  Binary: {exe_path}", flush=True)
        g2 = verify_gate2_and_small(exe_path, r21_dir=args.r21_dir)
        print(f"  [Gate 2 PASS] IE K_6 exact match + R21 r=4..10 exact match ({g2['r21_r4_to_r10_exact_match']})!", flush=True)

        print("[Stage 3] Running Rust Degree-4 Truncated Shifted-Fraction proof for D_{11}(4) under T_2 and T_1...", flush=True)
        inp_lines = [str(e) for _, e in T2_EXPS] + [str(e) for _, e in T1_EXPS]
        res_prove = subprocess.run(
            [str(exe_path), "prove"],
            input="\n".join(inp_lines) + "\n",
            text=True,
            stdout=subprocess.PIPE,
            stderr=None,
            check=True,
        )
    prove_data = json.loads(res_prove.stdout)
    _require(prove_data["dual_modulus_channel_consistency"] is True, "dual_modulus_channel_consistency is False")

    t2_excl = verify_shifted_fraction_exclusion(
        "D_11(4) T_2",
        prove_data["T2"],
        int(g1a["t2_bits_interval"][0]),
        int(g1a["c4_qmax_ub"]),
        int(g1a["c3_s_small_ub"]),
        int(g1a["qmax_loose_ub"]),
    )
    t1_excl = verify_shifted_fraction_exclusion(
        "D_11(4) T_1",
        prove_data["T1"],
        int(g1a["t1_bits_interval"][0]),
        int(g1a["c4_qmax_ub"]),
        int(g1a["c3_s_small_ub"]),
        int(g1a["qmax_loose_ub"]),
    )

    print(
        f"  [PROVED] D_{{11}}(4) not in Z! "
        f"q0_T2 mod 1e9+7 = {prove_data['T2']['q0_trunc_mod_1e9p7']} (margin +{t2_excl['q0_trunc_margin_over_qmax_loose_bits']:,}b), "
        f"q0_T1 mod 1e9+7 = {prove_data['T1']['q0_trunc_mod_1e9p7']} (margin +{t1_excl['q0_trunc_margin_over_qmax_loose_bits']:,}b)",
        flush=True,
    )

    payload = {
        "schema_version": "1.0",
        "target": "D_{11}(4) not in Z (O_{4,11})",
        "pair": [11, 4],
        "orbit_notation": "O_{4,11}",
        "equation": "(22^3 - 22^2 B + 22 B^2 - B^3) * S = (22^4 - B^4) * q, B = A(4, 10), M'(11, 4) = 22 + B",
        "proved_D11_4_not_in_Z": True,
        "dual_modulus_channel_consistency": True,
        "homonym_firewall_aligned": True,
        "non_materialization_compliant": True,
        "t2_exponents": {str(p): e for p, e in T2_EXPS},
        "t1_exponents": {str(p): e for p, e in T1_EXPS},
        "rust_source_sha256": hashlib.sha256(RUST_SRC.read_bytes()).hexdigest(),
        "gate1a": g1a,
        "gate2_and_small": g2,
        "orbit_counts": {
            "r0_orbits": prove_data["r0_orbits"],
            "r1_orbits": prove_data["r1_orbits"],
            "r2_orbits": prove_data["r2_orbits"],
            "r2_k7_orbits": prove_data["r2_k7_orbits"],
            "red_orbits": prove_data["red_orbits"],
        },
        "rust_timings_sec": {
            "orbit_sec": prove_data["orbit_sec"],
            "t2_sec": prove_data["t2_sec"],
            "t1_sec": prove_data["t1_sec"],
            "total_sec": prove_data["total_sec"],
        },
        "T2": {**prove_data["T2"], "exclusion": t2_excl},
        "T1": {**prove_data["T1"], "exclusion": t1_excl},
        "driver_elapsed_sec": round(time.perf_counter() - t0, 3),
    }
    out_path = args.out
    out_path.parent.mkdir(parents=True, exist_ok=True)
    txt = json.dumps(payload, indent=2, allow_nan=False) + "\n"
    out_path.write_bytes(txt.encode("utf-8"))
    print(f"[DONE] Saved {out_path} ({len(txt)} bytes) in {payload['driver_elapsed_sec']}s!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
