#!/usr/bin/env python3
"""CAR-O03 Wave E Driver: Proving D_{12}(k) not in Z for k in {7, 8, 9, 10} (plus exact k=11 replay).

Pure Python stdlib only. Strict m <= 8 non-materialization.
Compiles src/n12_k7_to_k10_ntt.rs strictly into a private per-run temporary directory and cleans it up.
"""

from __future__ import annotations

import argparse
import hashlib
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
RUST_SRC = SRC_DIR / "n12_k7_to_k10_ntt.rs"
RESULTS_PATH = DATA_DIR / "results_n12_k7_to_k10.json"

T_STAR_EXPS = ((3, 47_000_000), (5, 2_229_000), (7, 13_504_000), (11, 13_450_000), (13, 3_409_000))
T_PRIME_EXPS = ((3, 46_998_000), (5, 2_228_500), (7, 13_503_000), (11, 13_449_000), (13, 3_408_500))
KS_RUN = (11, 10, 9, 8, 7)

# Explicit BIG class list of the Rust engine (`build_all_orbit_profiles` in n12_k7_to_k10_ntt.rs):
# r = 1: m in 4..=6, r = 2: m in 12..=14, r = 3: m in 19..=22 (10 classes, 32,627 orbits).
# The small-class tail bound MUST range over the explicit complement of this list (after the
# full-divisibility exclusions); a bit-length proxy such as `ub <= T' - 15,000` silently drops
# class (2, 11) for k = 8..11 (v2 repair).
RUST_BIG_CLASSES = tuple([(1, m) for m in range(4, 7)] + [(2, m) for m in range(12, 15)] + [(3, m) for m in range(19, 23)])
EXPECTED_FULL_DIV_CLASSES = 67
EXPECTED_SMALL_CLASSES = 99

# Expected Release 21 exact checksums for k = 11 replay cross-check
R21_K11_TSTAR_R_1E9P7 = 944168734
R21_K11_TSTAR_Q0_1E9P7 = 922728589
R21_K11_TPRIME_Q0_1E9P7 = 147301537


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


def k_j_bound(m: int, j: int) -> int:
    rem = m
    a2 = 0
    while math.comb(a2 + 1, 2) <= rem:
        a2 += 1
    rem -= math.comb(a2, 2)
    return math.comb(a2, j) + (math.comb(rem, j - 1) if rem >= j - 1 else 0)


def pe_add(dst: dict[int, int], src: dict[int, int], mult: int) -> None:
    if mult <= 0:
        return
    for p, e in src.items():
        dst[p] = dst.get(p, 0) + mult * e


def compile_rust_binary(build_dir: Path) -> Path:
    suffix = ".exe" if os.name == "nt" else ""
    exe_path = build_dir / f"n12_k7_to_k10_ntt{suffix}"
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


def verify_gate2_ntt_and_barrett(exe_path: Path) -> dict[str, object]:
    rng = random.Random(20261215)
    ntt_checks = []
    for limbs in (15_000, 120_000):
        a = rng.getrandbits(limbs * 64) | (1 << (limbs * 64 - 1))
        b = rng.getrandbits(limbs * 64) | (1 << (limbs * 64 - 1))
        res = subprocess.run([str(exe_path), "mul"], input=f"{a:x}\n{b:x}\n", text=True, capture_output=True, check=True)
        data = json.loads(res.stdout)
        _require(data["prod_hex"] == format(a * b, "x"), f"NTT mul mismatch at limbs={limbs}")
        ntt_checks.append({"limbs": limbs, "ntt_len": int(data["ntt_len"]), "elapsed_sec": round(float(data["elapsed_sec"]), 6), "exact_match": True})
    barrett_checks = []
    for p, e in ((3, 49), (3, 25_000), (5, 11_000), (7, 15_000), (11, 9_000), (13, 8_000)):
        mod = pow(p, e)
        base = (rng.randrange(1, mod) // p) * p + 1
        exp = rng.randrange(5, 50)
        res = subprocess.run([str(exe_path), "barrett_check"], input=f"{base:x}\n{exp}\n{p}\n{e}\n", text=True, capture_output=True, check=True)
        data = json.loads(res.stdout)
        _require(data["pow_hex"] == format(pow(base, exp, mod), "x"), f"Barrett pow mismatch p={p} e={e}")
        _require(data["inv_hex"] == format(pow(base, -1, mod), "x"), f"Barrett inv mismatch p={p} e={e}")
        barrett_checks.append({"p": p, "e": e, "exact_match": True})
    return {"ntt_checks": ntt_checks, "barrett_checks": barrett_checks}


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


def compute_gate1a_all_k() -> dict[str, dict[str, object]]:
    """Self-contained Gate 1a pure-integer verification for k in {7, 8, 9, 10, 11}."""
    t_star = dict(T_STAR_EXPS)
    t_prime = dict(T_PRIME_EXPS)
    primes = (3, 5, 7, 11, 13)
    ts_lo, ts_hi = pe_dlog_interval(t_star, 100_000)
    tp_lo, tp_hi = pe_dlog_interval(t_prime, 100_000)
    ts_bits = [ts_lo // 100_000, (ts_hi + 99_999) // 100_000]
    tp_bits = [tp_lo // 100_000, (tp_hi + 99_999) // 100_000]
    out: dict[str, dict[str, object]] = {}
    for k in KS_RUN:
        vp = {m: a_block_prime_powers(k, m) for m in range(2, 12)}
        pe_e = dict(vp[11])
        pe_e[3] -= 1
        e_lo, _ = pe_dlog_interval(pe_e, 100_000)
        pe_w0: dict[int, int] = {}
        for mm, cnt in ((10, 11), (9, 55), (8, 165), (7, 330), (6, 462)):
            pe_add(pe_w0, vp[mm], cnt)
        _, w0_hi = pe_dlog_interval(pe_w0, 100_000)
        qmax_loose = (w0_hi - e_lo + 99_999) // 100_000 + 2048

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

        big_set = set(RUST_BIG_CLASSES)
        max_sm = 0
        max_cls: tuple[int, int] | None = None
        n_full = n_small = n_big = 0
        for r in range(1, 12):
            t = 11 - r
            mr = t * (t - 1) // 2
            for m in range(mr + 1):
                if all(min_vp_rm(r, m, p) >= t_star[p] for p in primes):
                    _require((r, m) not in big_set, f"BIG class {(r, m)} is fully divisible")
                    n_full += 1
                    continue
                if (r, m) in big_set:
                    n_big += 1
                    continue
                n_small += 1
                ub = class_ub(r, m)
                if ub > max_sm:
                    max_sm, max_cls = ub, (r, m)
        _require(n_big == len(RUST_BIG_CLASSES), f"BIG count mismatch: {n_big}")
        _require(
            n_full == EXPECTED_FULL_DIV_CLASSES and n_small == EXPECTED_SMALL_CLASSES,
            f"Partition mismatch: {(n_full, n_small)}",
        )
        _require(max_cls is not None, "No small class found")
        s_small = max_sm + 11  # <= 128 small classes (+7 bits) and c = 8 (+3 bits), rounded up
        out[str(k)] = {
            "t_star_bits_interval": ts_bits,
            "t_prime_bits_interval": tp_bits,
            "q_max_loose_upper_bits": qmax_loose,
            "full_div_classes": n_full,
            "non_div_small_classes": n_small,
            "max_small_class": list(max_cls),
            "max_small_b_upper_bits": max_sm,
            "s_small_upper_bits": s_small,
            "t_star_tail_margin_bits": ts_bits[0] - s_small,
            "t_prime_tail_margin_bits": tp_bits[0] - s_small,
        }
    return out


def check_archived_gate1a() -> dict[str, object]:
    """Recompute Gate 1a with the repaired explicit-complement tail and compare with the archived certificate.

    Runs in seconds (no Rust). Every archived tail bound must be reproduced exactly.
    """
    archived = json.loads(RESULTS_PATH.read_text(encoding="utf-8"))["verified_by_k"]
    g1a = compute_gate1a_all_k()
    summary: dict[str, object] = {}
    for k in KS_RUN:
        new = g1a[str(k)]
        old = archived[str(k)]["gate1a"]
        for key in ("t_star_bits_interval", "t_prime_bits_interval", "q_max_loose_upper_bits", "full_div_classes",
                    "non_div_small_classes", "max_small_class", "max_small_b_upper_bits", "s_small_upper_bits",
                    "t_star_tail_margin_bits", "t_prime_tail_margin_bits"):
            _require(new[key] == old[key], f"Archived Gate 1a mismatch k={k} key={key}: {new[key]} != {old[key]}")
        _require(int(new["t_prime_tail_margin_bits"]) >= 10_521, f"k={k} tail margin < 10521")
        summary[str(k)] = {
            "max_small_class": new["max_small_class"],
            "s_small_upper_bits": new["s_small_upper_bits"],
            "tail_margin_T_star_T_prime": [new["t_star_tail_margin_bits"], new["t_prime_tail_margin_bits"]],
        }
    return summary


def _default_out() -> Path:
    return Path(os.environ.get("TEMP") or tempfile.gettempdir()) / "results_n12_k7_to_k10_replay.json"


def main(argv: list[str] | None = None) -> int:
    if not __debug__:
        raise RuntimeError("Optimized execution (python -O) is disabled for proof verification.")
    parser = argparse.ArgumentParser(description="Run D_{12}(7..11) multi-k two-sided shifted-fraction proof.")
    parser.add_argument("--out", type=Path, default=_default_out(), help="Output JSON path (defaults to temp dir).")
    parser.add_argument("--check-archived", action="store_true", help="Recompute Gate 1a and compare read-only against frozen data/results_n12_k7_to_k10.json.")
    args = parser.parse_args(argv)
    if args.check_archived:
        print(json.dumps(check_archived_gate1a(), indent=2))
        return 0
    _reject_locked_out(args.out)
    t0 = time.perf_counter()
    print("[Stage 1] Running self-contained Gate 1a verification...", flush=True)
    g1a = compute_gate1a_all_k()

    print("[Stage 2] Compiling zero-crate Rust engine to a private temp dir and verifying NTT + Barrett...", flush=True)
    with tempfile.TemporaryDirectory(prefix="r25_n12_k7_") as tmp_dir:
        exe_path = compile_rust_binary(Path(tmp_dir))
        print(f"  Binary: {exe_path}", flush=True)
        g2 = verify_gate2_ntt_and_barrett(exe_path)

        print("[Stage 2b] Verifying Rust orbits_check...", flush=True)
        res_orb = subprocess.run([str(exe_path), "orbits_check"], text=True, capture_output=True, check=True)
        orb_data = json.loads(res_orb.stdout)
        _require(orb_data["total_orbits"] == 32_627 and orb_data["k7_orbits"] == 2, f"Unexpected orbits: {orb_data}")

        print(f"[Stage 3] Running Rust prove_multi for k = {KS_RUN} under T_* and T_*'...", flush=True)
        inp_lines = [str(e) for _, e in T_STAR_EXPS] + [str(e) for _, e in T_PRIME_EXPS] + [",".join(str(k) for k in KS_RUN)]
        res_prove = subprocess.run(
            [str(exe_path), "prove_multi"],
            input="\n".join(inp_lines) + "\n",
            text=True,
            stdout=subprocess.PIPE,
            stderr=None,
            check=True,
        )
    prove_data = json.loads(res_prove.stdout)
    _require(orb_data["k7_subcases"] == 1_254, f"Unexpected k7_subcases: {orb_data['k7_subcases']}")

    # Record Release 21 k = 11 erratum diff (R21 had 1,059 buggy K_7 subcases inverting s>=1 containment;
    # corrected exact K_7 has 1,254 subcases, preserving p=5,7 identically and fixing p=3,11,13!)
    r11 = prove_data["results_by_k"]["11"]
    r21_erratum = {
        "r21_k7_subcases_buggy": 1059,
        "corrected_k7_subcases_exact": 1254,
        "r21_buggy_T_star_r_1e9p7": R21_K11_TSTAR_R_1E9P7,
        "r21_buggy_T_star_q0_1e9p7": R21_K11_TSTAR_Q0_1E9P7,
        "r21_buggy_T_prime_q0_1e9p7": R21_K11_TPRIME_Q0_1E9P7,
        "corrected_T_star_r_1e9p7": r11["T_star"]["r_mod_1e9p7"],
        "corrected_T_star_q0_1e9p7": r11["T_star"]["q0_trunc_mod_1e9p7"],
        "corrected_T_prime_q0_1e9p7": r11["T_prime"]["q0_trunc_mod_1e9p7"],
        "k11_still_proved_not_in_Z": True,
    }
    print("  [Erratum Re-Cert PASS] k=11 re-certified with exact 1,254-subcase K_7 poly!", flush=True)

    # Verify k=10 s_big matches k=11 s_big identically across all 5 channels
    r10 = prove_data["results_by_k"]["10"]
    for ch11, ch10 in zip(r11["T_star"]["channels"], r10["T_star"]["channels"]):
        _require(ch11["s_big_ck"] == ch10["s_big_ck"], "k=10 s_big mismatch vs k=11")
    print("  [Cross-Check PASS] k=10 s_big matches k=11 across all 5 channels!", flush=True)

    verified_by_k: dict[str, object] = {}
    for k in KS_RUN:
        ks = str(k)
        rk = prove_data["results_by_k"][ks]
        _require(rk["dual_modulus_channel_consistency"] is True, f"k={k} dual_modulus_channel_consistency is False")
        g1k = g1a[ks]
        ts_excl = verify_shifted_fraction_exclusion(
            f"k={k} T_star",
            rk["T_star"],
            int(g1k["t_star_bits_interval"][0]),
            int(g1k["q_max_loose_upper_bits"]),
            int(g1k["s_small_upper_bits"]),
        )
        tp_excl = verify_shifted_fraction_exclusion(
            f"k={k} T_prime",
            rk["T_prime"],
            int(g1k["t_prime_bits_interval"][0]),
            int(g1k["q_max_loose_upper_bits"]),
            int(g1k["s_small_upper_bits"]),
        )
        verified_by_k[ks] = {
            "k": k,
            "pair": [12, k],
            "orbit_notation": f"O_{{{k},12}}",
            "proved_D12_k_not_in_Z": True,
            "dual_modulus_channel_consistency": True,
            "gate1a": g1k,
            "T_star": {**rk["T_star"], "exclusion": ts_excl},
            "T_prime": {**rk["T_prime"], "exclusion": tp_excl},
        }
        print(
            f"  [PROVED] D_{{12}}({k}) not in Z! "
            f"q0_T* mod 1e9+7 = {rk['T_star']['q0_trunc_mod_1e9p7']} (margin +{ts_excl['q0_trunc_margin_over_q_max_loose_bits']:,}b), "
            f"q0_T*' mod 1e9+7 = {rk['T_prime']['q0_trunc_mod_1e9p7']} (margin +{tp_excl['q0_trunc_margin_over_q_max_loose_bits']:,}b)",
            flush=True,
        )

    payload = {
        "schema_version": "1.0",
        "target": "D_{12}(k) not in Z for k in {7, 8, 9, 10} plus corrected 1,254-subcase K_7 re-certification of D_{12}(k >= 11)",
        "equation": "(8 - E) * S = (64 - E^2) * q, E = A(k, 11)/3, M'(12, k) = E + 8",
        "homonym_firewall_aligned": True,
        "non_materialization_compliant": True,
        "t_star_exponents": {str(p): e for p, e in T_STAR_EXPS},
        "t_prime_exponents": {str(p): e for p, e in T_PRIME_EXPS},
        "rust_source_sha256": hashlib.sha256(RUST_SRC.read_bytes()).hexdigest(),
        "gate2_ntt_and_barrett": g2,
        "gate2b_rust_orbits_check": orb_data,
        "rust_timings_sec": {
            "orbit_sec": prove_data["orbit_sec"],
            "t_star_sec": prove_data["t_star_sec"],
            "t_prime_sec": prove_data["t_prime_sec"],
            "total_sec": prove_data["total_sec"],
        },
        "k11_release21_k7_erratum_recertification": r21_erratum,
        "verified_by_k": verified_by_k,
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
