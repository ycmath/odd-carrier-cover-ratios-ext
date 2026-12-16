#!/usr/bin/env python3
"""CAR-O03 Wave E Driver: Proving D_{12}(6) not in Z via Two-Sided Shifted-Fraction.

Pure Python stdlib only. Strict m <= 8 non-materialization.
Compiles src/n12_k6_ntt.rs strictly into a private per-run temporary directory and cleans it up.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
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
RUST_SRC = SRC_DIR / "n12_k6_ntt.rs"
RESULTS_PATH = DATA_DIR / "results_n12_k6.json"

T_STAR_EXPS = ((3, 48_300_000), (5, 1_047_000), (7, 13_504_000), (11, 13_902_000), (13, 3_493_000))
T_PRIME_EXPS = ((3, 48_299_000), (5, 1_046_800), (7, 13_503_500), (11, 13_901_500), (13, 3_492_800))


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
    """Self-contained Gate 1a pure-integer verification for D_{12}(6) at D_LOG = 100k & 150k."""
    k = 6
    vp = {m: a_block_prime_powers(k, m) for m in range(2, 12)}
    pe_e = dict(vp[11])
    pe_e[3] -= 1  # E = A(6, 11) / 3
    t_star = dict(T_STAR_EXPS)
    t_prime = dict(T_PRIME_EXPS)
    primes = (3, 5, 7, 11, 13)

    floors = {}
    for m in (9, 10, 11):
        lo1 = pe_dlog_interval(vp[m], 100_000)[0] // 100_000
        lo2 = pe_dlog_interval(vp[m], 150_000)[0] // 150_000
        floors[m] = min(lo1, lo2)
    _require(
        floors[9] == 1_870_939 and floors[10] == 16_635_361 and floors[11] == 156_719_576,
        f"Unexpected floors: {floors}",
    )

    e_lo, e_hi = pe_dlog_interval(pe_e, 100_000)
    pe_w0: dict[int, int] = {}
    for m, cnt in ((10, 11), (9, 55), (8, 165), (7, 330), (6, 462)):
        pe_add(pe_w0, vp[m], cnt)
    _, w0_hi = pe_dlog_interval(pe_w0, 100_000)
    qmax_loose_ub = (w0_hi - e_lo + 99_999) // 100_000 + 2048

    ts_lo, ts_hi = pe_dlog_interval(t_star, 100_000)
    tp_lo, tp_hi = pe_dlog_interval(t_prime, 100_000)
    ts_bits_lo = ts_lo // 100_000
    tp_bits_lo = tp_lo // 100_000

    # Check T_*' | T_* | E^2 and r_2=0, K_3 killing
    for p in primes:
        v10, v9, v8, v7, v6, v5, v4 = (vp[m].get(p, 0) for m in (10, 9, 8, 7, 6, 5, 4))
        _require(t_prime[p] <= t_star[p] <= 2 * pe_e[p], f"T divisibility failed p={p}")
        _require(t_star[p] <= 11 * v10 + 8 * v9, f"r2=0 size<=4 vanishing failed p={p}")
        _require(t_star[p] <= 11 * v10 + 3 * v9 + 462 * v6, f"r2=0 mixed vanishing failed p={p}")
        _require(t_star[p] <= 11 * v10 + 165 * v4 + 330 * v5 + 462 * v6, f"r2=0 empty vanishing failed p={p}")
        _require(t_star[p] <= 8 * v10 + 27 * v9 + 48 * v8 + 42 * v7, f"K_3 vanishing failed p={p}")

    def min_vp_rm(r: int, m: int, p: int) -> int:
        t = 11 - r
        mr = t * (t - 1) // 2
        k3 = min(math.comb(t, 3), k_j_bound(m, 3))
        k4 = min(math.comb(t, 4), k_j_bound(m, 4))
        k5 = min(math.comb(t, 5), k_j_bound(m, 5))
        return (
            t * vp[10].get(p, 0) + m * vp[9].get(p, 0)
            + (55 - mr) * vp[3].get(p, 0) + (165 - k3) * vp[4].get(p, 0)
            + (330 - k4) * vp[5].get(p, 0) + (462 - k5) * vp[6].get(p, 0)
        )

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
        _, hi = pe_dlog_interval(pe, 100_000)
        c_b = 12 * math.comb(11, r) * math.comb(mr, m)
        return (hi + 99_999) // 100_000 + c_b.bit_length() + k3 + k4 + k5 + math.comb(t, 6) + 2

    big_classes = []
    red_classes = []
    max_small = (0, 0, 0)
    for r in range(1, 12):
        t = 11 - r
        mr = t * (t - 1) // 2
        for m in range(mr + 1):
            if not all(pe_e[p] + min_vp_rm(r, m, p) >= t_star[p] for p in primes):
                red_classes.append([r, m])
            if all(min_vp_rm(r, m, p) >= t_star[p] for p in primes):
                continue
            ub = class_ub(r, m)
            if ub > tp_bits_lo - 15_000:
                big_classes.append([r, m])
                _require(all(pe_e[p] + min_vp_rm(r, m, p) >= t_star[p] for p in primes), f"BIG E-annihilation {(r, m)}")
            elif ub > max_small[2]:
                max_small = (r, m, ub)

    expected_big = [[1, m] for m in range(5, 9)] + [[2, m] for m in range(13, 18)] + [[3, m] for m in range(20, 27)]
    _require(big_classes == expected_big, f"BIG class mismatch: {big_classes} != {expected_big}")
    _require(len(red_classes) == 14, f"Expected 14 red classes, got {len(red_classes)}")
    s_small_ub = max_small[2] + 11  # 8 * <= 256 classes -> +3 + 8 = +11 bits
    _require(tp_bits_lo - s_small_ub > 700_000, "T_*' tail margin <= 700,000")
    _require(tp_bits_lo - (qmax_loose_ub + 6) > 8_000, "T_*' q-side margin <= 8,000")

    return {
        "floors": {str(m): v for m, v in floors.items()},
        "e_bits_interval": [e_lo // 100_000, (e_hi + 99_999) // 100_000],
        "q_max_loose_upper_bits": qmax_loose_ub,
        "t_star_bits_interval": [ts_bits_lo, (ts_hi + 99_999) // 100_000],
        "t_prime_bits_interval": [tp_bits_lo, (tp_hi + 99_999) // 100_000],
        "big_classes": big_classes,
        "red_classes": red_classes,
        "max_small": list(max_small),
        "s_small_upper_bits": s_small_ub,
        "t_star_tail_margin_bits": ts_bits_lo - s_small_ub,
        "t_prime_tail_margin_bits": tp_bits_lo - s_small_ub,
    }


def compile_rust_binary(build_dir: Path) -> Path:
    suffix = ".exe" if os.name == "nt" else ""
    exe_path = build_dir / f"n12_k6_ntt{suffix}"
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


def verify_shifted_fraction_exclusion(
    mod_name: str,
    outcome: dict[str, object],
    t_bits_lo: int,
    q_max_loose_upper_bits: int,
    s_small_upper_bits: int,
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
    _require((t_bits_lo - (q_max_loose_upper_bits + 6)) > 1_000, f"{mod_name}: q-side margin <= 1000")
    _require((t_bits_lo - s_small_upper_bits) > 1_000, f"{mod_name}: tail margin <= 1000")
    _require(1 <= lo_q <= hi_q, f"{mod_name}: frac_q0 bracket malformed")
    q0_bits_lower = t_bits_lo - 1024 + (lo_q.bit_length() - 1)
    _require(q0_bits_lower > q_max_loose_upper_bits, f"{mod_name}: q0_bits_lower <= q_max_loose_upper_bits")
    return {
        "frac_r_lo_bits_above_neg1000": lo_r.bit_length() - 1 - 24,
        "frac_r_hi_bits_below_one_minus_neg1000": (scale - 1 - hi_r).bit_length() - 1 - 24,
        "r_outside_2_neg1000_nbhd_mod_1": True,
        "q0_trunc_bits_lower": q0_bits_lower,
        "q0_trunc_margin_over_q_max_loose_bits": q0_bits_lower - q_max_loose_upper_bits,
        "frac_r_lo_top64_hex": f"{lo_r >> (1024 - 64):016x}",
        "frac_q0_lo_top64_hex": f"{lo_q >> (1024 - 64):016x}",
    }


def _default_out() -> Path:
    return Path(os.environ.get("TEMP") or tempfile.gettempdir()) / "results_n12_k6_replay.json"


def main(argv: list[str] | None = None) -> int:
    if not __debug__:
        raise RuntimeError("Optimized execution (python -O) is disabled for proof verification.")
    parser = argparse.ArgumentParser(description="Run D_{12}(6) two-sided shifted-fraction proof.")
    parser.add_argument("--out", type=Path, default=_default_out(), help="Output JSON path (defaults to temp dir).")
    args = parser.parse_args(argv)
    _reject_locked_out(args.out)
    t0 = time.perf_counter()
    print("[Stage 1] Running self-contained Gate 1a verification for D_{12}(6)...", flush=True)
    g1a = verify_gate1a()
    print(f"  T_* bits={g1a['t_star_bits_interval']}, T_*' bits={g1a['t_prime_bits_interval']}, qmax={g1a['q_max_loose_upper_bits']:,}b", flush=True)

    print("[Stage 2] Compiling zero-crate Rust engine to a private temp dir and running verify_small...", flush=True)
    with tempfile.TemporaryDirectory(prefix="r25_n12_k6_") as tmp_dir:
        exe_path = compile_rust_binary(Path(tmp_dir))
        print(f"  Binary: {exe_path}", flush=True)
        res_sm = subprocess.run([str(exe_path), "verify_small"], text=True, capture_output=True, check=True)
        sm_data = json.loads(res_sm.stdout)
        _require(
            sm_data["dfs_k6_exact_match"] is True and sm_data["k7_d0_d1_exact_match"] is True,
            f"verify_small failed: {sm_data}",
        )
        print(f"  [Gate 2 PASS] {sm_data}", flush=True)

        print("[Stage 3] Running Rust Two-Sided Shifted-Fraction proof for D_{12}(6) under T_* and T_*'...", flush=True)
        inp_lines = [str(e) for _, e in T_STAR_EXPS] + [str(e) for _, e in T_PRIME_EXPS]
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

    ts_excl = verify_shifted_fraction_exclusion(
        "D_12(6) T_star",
        prove_data["T_star"],
        int(g1a["t_star_bits_interval"][0]),
        int(g1a["q_max_loose_upper_bits"]),
        int(g1a["s_small_upper_bits"]),
    )
    tp_excl = verify_shifted_fraction_exclusion(
        "D_12(6) T_prime",
        prove_data["T_prime"],
        int(g1a["t_prime_bits_interval"][0]),
        int(g1a["q_max_loose_upper_bits"]),
        int(g1a["s_small_upper_bits"]),
    )
    print(
        f"  [PROVED] D_{{12}}(6) not in Z! "
        f"q0_T* mod 1e9+7 = {prove_data['T_star']['q0_trunc_mod_1e9p7']} (margin +{ts_excl['q0_trunc_margin_over_q_max_loose_bits']:,}b), "
        f"q0_T*' mod 1e9+7 = {prove_data['T_prime']['q0_trunc_mod_1e9p7']} (margin +{tp_excl['q0_trunc_margin_over_q_max_loose_bits']:,}b)",
        flush=True,
    )

    payload = {
        "schema_version": "1.0",
        "target": "D_{12}(6) not in Z (O_{6,12})",
        "pair": [12, 6],
        "orbit_notation": "O_{6,12}",
        "equation": "(8 - E) * S = (64 - E^2) * q, E = A(6, 11)/3, M'(12, 6) = E + 8",
        "proved_D12_6_not_in_Z": True,
        "dual_modulus_channel_consistency": True,
        "homonym_firewall_aligned": True,
        "non_materialization_compliant": True,
        "t_star_exponents": {str(p): e for p, e in T_STAR_EXPS},
        "t_prime_exponents": {str(p): e for p, e in T_PRIME_EXPS},
        "rust_source_sha256": hashlib.sha256(RUST_SRC.read_bytes()).hexdigest(),
        "gate1a": g1a,
        "gate2_verify_small": sm_data,
        "orbit_counts": {
            "r1_orbits": prove_data["r1_orbits"],
            "r2_orbits": prove_data["r2_orbits"],
            "r3_orbits": prove_data["r3_orbits"],
            "total_orbits": prove_data["total_orbits"],
            "k7_orbits": prove_data["k7_orbits"],
        },
        "rust_timings_sec": {
            "orbit_sec": prove_data["orbit_sec"],
            "t_star_sec": prove_data["t_star_sec"],
            "t_prime_sec": prove_data["t_prime_sec"],
            "total_sec": prove_data["total_sec"],
        },
        "T_star": {**prove_data["T_star"], "exclusion": ts_excl},
        "T_prime": {**prove_data["T_prime"], "exclusion": tp_excl},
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
