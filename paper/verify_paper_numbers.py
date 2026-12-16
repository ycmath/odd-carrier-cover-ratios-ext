#!/usr/bin/env python3
"""Positional number, table, derived-value, firewall, digest, and mutation gate for the manuscript."""

from __future__ import annotations

import argparse
import copy
import difflib
import hashlib
import json
import math
import re
import shutil
import sys
import tempfile
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

PAPER_DIR = Path(__file__).resolve().parent
REPO_DIR = PAPER_DIR.parent
DATA_DIR = REPO_DIR / "data"
SRC_DIR = REPO_DIR / "src"
MANIFEST_PATH = PAPER_DIR / "number_manifest.json"

SEC = "sections/"
F_ABS = SEC + "00_title_abstract.tex"
F_INTRO = SEC + "01_introduction.tex"
F_CRIT = SEC + "02_degree_d_criterion.tex"
F_CLOS = SEC + "03_closures_n11_n12.tex"
F_STRUCT = SEC + "04_structural_theorems.tex"
F_P17 = SEC + "05_exceptional_orbits_p17.tex"
F_FEAS = SEC + "06_feasibility_and_open_problems.tex"
F_APP = SEC + "A_artifact_map.tex"
F_ROOT = "paper.tex"
F_BIB = "references.bib"

DATA_FILES = (
    "results_n11_k4.json",
    "results_n12_k6.json",
    "results_n12_k7_to_k10.json",
    "results_frontier_audit_and_theorems.json",
    "results_frontier_v2_sharpenings.json",
    "results_p17_exceptional_orbits.json",
    "results_combinatorial_crosschecks.json",
    "results_parity_adjudication_repro.json",
    "results_n12_k2_mod11.json",
    "results_r25_sharp_bounds.json",
    "data_manifest_sha256.json",
)
CK_MODS = (1_000_000_007, (1 << 61) - 1, 998_244_353)
CK_KEYS = ("mod_1e9p7", "mod_2p61m1", "mod_998")

RE_TOKEN = re.compile(
    r"\d+(?:\{,\}\d{3})*(?:\.\d+)?|\\le\b|\\ge\b|\\leq\b|\\geq\b|\\notin\b|\\nmid\b|\\mid\b"
    r"|\\not\\equiv|\\equiv|\\not\\subseteq|\\subseteq|\\neq\b|\\ne\b"
    r"|[<>+\-=]|\b(?:bits?|digits?|bytes?|units?)\b"
)
RE_TABLE_ENV = re.compile(r"\\begin\{table\}.*?\\end\{table\}", re.S)
RE_TABULAR = re.compile(r"\\begin\{tabular\}\{(?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*\}(.*?)\\end\{tabular\}", re.S)
RE_LABEL = re.compile(r"\\label\{(tab:[^}]+)\}")


def _vendor_regex() -> re.Pattern[str]:
    """Build the forbidden-vendor regex from split fragments so this file holds no plain tokens."""
    substr_parts = (
        ("gem", "ini"), ("cla", "ude"), ("open", "ai"), ("anth", "ropic"), ("co", "dex"),
        ("chatg", "pt"), ("deep", "mind"), ("deep", "seek"), ("anti", "gravity"),
        ("perpl", "exity"), ("wind", "surf"), ("as", "tra"), ("q", "wen"),
        ("mis", "tral"), ("lla", "ma"), ("copi", "lot"),
    )
    word_parts = (
        ("g", "pt"), ("op", "us"), ("son", "net"), ("hai", "ku"), ("bar", "d"), ("gr", "ok"), ("ll", "m"),
    )
    sub_alts = [re.escape(a + b) for a, b in substr_parts]
    sub_alts.append(re.escape("g" + "pt") + r"[-0-9]")
    word_alts = [r"(?<![A-Za-z])" + re.escape(a + b) + r"(?![A-Za-z])" for a, b in word_parts]
    return re.compile("(?:" + "|".join(sub_alts + word_alts) + ")", re.I)


def _host_fragments() -> tuple[str, ...]:
    bs = "\\"
    fs = "/"
    return (
        "d" + ":" + bs + "etc",
        "c" + ":" + bs + "users",
        "d" + ":" + fs + "etc",
        "c" + ":" + fs + "users",
        fs + "us" + "ers" + fs,
        fs + "ho" + "me" + fs,
        "." + "gem" + "ini",
        "app" + "data" + bs,
        "app" + "data" + fs,
    )


def _drive_path_regex() -> re.Pattern[str]:
    return re.compile(r"(?<![A-Za-z0-9_])[A-Za-z]" + ":" + r"[/\\]")


# ---------------------------------------------------------------------------
# Generic helpers
# ---------------------------------------------------------------------------


def tex_int(value: int) -> str:
    return f"{value:,}".replace(",", "{,}")


def strip_num(text: str) -> str:
    return re.sub(r"[\s$]", "", text.replace("{,}", "").replace(",", ""))


def token_sequence(src: str) -> list[str]:
    body = re.sub(r"(?<!\\)%[^\n]*", "", src)
    return [m.group(0) for m in RE_TOKEN.finditer(body)]


def extract_caption(block: str) -> str:
    idx = block.find(r"\caption{")
    if idx < 0:
        return ""
    pos = idx + len(r"\caption{")
    depth = 1
    out: list[str] = []
    while pos < len(block):
        ch = block[pos]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                break
        out.append(ch)
        pos += 1
    return "".join(out)


def parse_tables(texts: dict[str, str]) -> dict[str, dict[str, Any]]:
    """Extract every labeled table with booktabs header rows and data rows."""
    found: dict[str, dict[str, Any]] = {}
    for rel, src in sorted(texts.items()):
        if not rel.startswith(SEC):
            continue
        for tm in RE_TABLE_ENV.finditer(src):
            block = tm.group(0)
            lm = RE_LABEL.search(block)
            tab = RE_TABULAR.search(block)
            if not lm or not tab:
                raise AssertionError(f"Unlabeled or malformed table in {rel}")
            label = lm.group(1)
            if label in found:
                raise AssertionError(f"Duplicate table label {label}")
            body = tab.group(1)
            top, mid, bot = body.find(r"\toprule"), body.find(r"\midrule"), body.rfind(r"\bottomrule")
            if min(top, mid, bot) < 0:
                raise AssertionError(f"Table {label} lacks booktabs rules")

            def rows_of(chunk: str) -> list[list[str]]:
                out = []
                cleaned = re.sub(r"\\addlinespace(?:\[[^\]]*\])?", "", chunk)
                for raw in cleaned.replace(r"\midrule", r"\\").split(r"\\"):
                    clean = raw.strip()
                    if clean:
                        out.append([c.strip() for c in clean.split("&")])
                return out

            found[label] = {
                "file": rel,
                "caption": extract_caption(block),
                "header_rows": rows_of(body[top + len(r"\toprule") : mid]),
                "rows": rows_of(body[mid + len(r"\midrule") : bot]),
            }
    return found


def load_data(data_dir: Path) -> dict[str, Any]:
    data: dict[str, Any] = {}
    for name in DATA_FILES:
        p = data_dir / name
        if not p.is_file():
            raise FileNotFoundError(f"Missing required data file: {p}")
        data[name] = json.loads(p.read_text(encoding="utf-8"))
    return data


@lru_cache(maxsize=None)
def stirling2(m: int, b: int) -> int:
    if m == b:
        return 1
    if b <= 0 or b > m:
        return 0
    return b * stirling2(m - 1, b) + stirling2(m - 1, b - 1)


def vp_block(k: int, m: int, p: int) -> int:
    """Exact p-adic valuation of A(k, m) from its exponent vector (never forms A(k, m))."""
    total = 0
    for b in range(1, min(k, m) + 1):
        q, e = 2 * b + 1, 0
        while q % p == 0:
            q //= p
            e += 1
        total += e * stirling2(m, b) * 2 ** (m - b)
    return total


def a_mod(k: int, m: int, mod: int) -> int:
    """A(k, m) modulo a small modulus via modular exponentiation of the factors 2b+1."""
    acc = 1
    for b in range(1, min(k, m) + 1):
        acc = acc * pow(2 * b + 1, stirling2(m, b) * 2 ** (m - b), mod) % mod
    return acc


def k_j_bound(m: int, j: int) -> int:
    rem = m
    a2 = 0
    while math.comb(a2 + 1, 2) <= rem:
        a2 += 1
    rem -= math.comb(a2, 2)
    return math.comb(a2, j) + (math.comb(rem, j - 1) if rem >= j - 1 else 0)


def kk_shadow(m: int, r: int) -> int:
    """Exact Kruskal-Katona lower shadow of m r-sets."""
    if m == 0:
        return 0
    rem, res, k = m, 0, r
    while rem > 0 and k > 0:
        a = k
        while math.comb(a + 1, k) <= rem:
            a += 1
        rem -= math.comb(a, k)
        res += math.comb(a, k - 1)
        k -= 1
    return res


def one_match(pattern: str, src: str, ident: str, errors: list[str]) -> re.Match[str] | None:
    ms = list(re.finditer(pattern, src, re.S))
    if len(ms) != 1:
        errors.append(f"{ident}: expected exactly one match, found {len(ms)}")
        return None
    return ms[0]


# ---------------------------------------------------------------------------
# Derived checks against data/*.json and independent recomputation
# ---------------------------------------------------------------------------


def _cert_views(data: dict[str, Any]) -> dict[tuple[int, int], dict[str, Any]]:
    """Normalize the three certificate files into (n, k) -> {hi, lo, gate1a, margins} views."""
    views: dict[tuple[int, int], dict[str, Any]] = {}
    n11 = data["results_n11_k4.json"]
    g = n11["gate1a"]
    views[(11, 4)] = {
        "hi": n11["T2"], "lo": n11["T1"], "hi_exp": n11["t2_exponents"], "lo_exp": n11["t1_exponents"],
        "hi_bits": g["t2_bits_interval"], "lo_bits": g["t1_bits_interval"], "qmax": g["qmax_loose_ub"],
        "cd_bits": 18, "s_small": g["c3_s_small_ub"], "rust": n11["rust_source_sha256"], "rs": "n11_k4_ntt.rs",
        "consistency": n11["dual_modulus_channel_consistency"], "proved": n11["proved_D11_4_not_in_Z"],
    }
    n6 = data["results_n12_k6.json"]
    g = n6["gate1a"]
    views[(12, 6)] = {
        "hi": n6["T_star"], "lo": n6["T_prime"], "hi_exp": n6["t_star_exponents"], "lo_exp": n6["t_prime_exponents"],
        "hi_bits": g["t_star_bits_interval"], "lo_bits": g["t_prime_bits_interval"],
        "qmax": g["q_max_loose_upper_bits"], "cd_bits": 6, "s_small": g["s_small_upper_bits"],
        "rust": n6["rust_source_sha256"], "rs": "n12_k6_ntt.rs",
        "consistency": n6["dual_modulus_channel_consistency"], "proved": n6["proved_D12_6_not_in_Z"],
    }
    n7 = data["results_n12_k7_to_k10.json"]
    for k in (7, 8, 9, 10, 11):
        v = n7["verified_by_k"][str(k)]
        g = v["gate1a"]
        views[(12, k)] = {
            "hi": v["T_star"], "lo": v["T_prime"], "hi_exp": n7["t_star_exponents"], "lo_exp": n7["t_prime_exponents"],
            "hi_bits": g["t_star_bits_interval"], "lo_bits": g["t_prime_bits_interval"],
            "qmax": g["q_max_loose_upper_bits"], "cd_bits": 6, "s_small": g["s_small_upper_bits"],
            "rust": n7["rust_source_sha256"], "rs": "n12_k7_to_k10_ntt.rs",
            "consistency": v["dual_modulus_channel_consistency"], "proved": v["proved_D12_k_not_in_Z"],
        }
    return views


def _pow_string(exps: dict[str, int], dot: bool) -> str:
    joiner = r" \cdot " if dot else " "
    return joiner.join(f"{p}^{{{e}}}" for p, e in sorted(exps.items(), key=lambda kv: int(kv[0])))


def check_moduli(texts: dict[str, str], views: dict, errors: list[str]) -> None:
    src = texts.get(F_CLOS, "")
    specs = [
        ("T_2", views[(11, 4)]["hi_exp"], views[(11, 4)]["hi_bits"], True),
        ("T_1", views[(11, 4)]["lo_exp"], views[(11, 4)]["lo_bits"], True),
        ("T_*", views[(12, 7)]["hi_exp"], views[(12, 7)]["hi_bits"], True),
        ("T_*'", views[(12, 7)]["lo_exp"], views[(12, 7)]["lo_bits"], True),
        ("T_{*,6}", views[(12, 6)]["hi_exp"], views[(12, 6)]["hi_bits"], True),
        ("T_{*,6}'", views[(12, 6)]["lo_exp"], views[(12, 6)]["lo_bits"], True),
    ]
    for name, exps, bits, dot in specs:
        disp = f"{name} &= {_pow_string(exps, dot)},"
        disp_alt = f"{name}  &= {_pow_string(exps, dot)},"
        interval = f"$\\log_2 {name} \\in [{tex_int(bits[0])},\\; {tex_int(bits[1])}]$"
        if disp not in src and disp_alt not in src:
            errors.append(f"modulus {name}: exponent vector differs from the certificate")
        if interval not in src:
            errors.append(f"modulus {name}: log2 interval differs from the certificate")
        approx = sum(int(ee) * math.log2(int(pp)) for pp, ee in exps.items())
        if not (bits[0] <= approx + 1e-6 and approx <= bits[1] + 1):
            errors.append(f"modulus {name}: log2 {approx:.1f} outside certified interval {bits}")


def check_valuations(texts: dict[str, str], tables: dict, data: dict, views: dict, errors: list[str]) -> None:
    t = tables.get("tab:n11-valuations")
    if t is None:
        errors.append("tab:n11-valuations missing")
        return
    vp_json = data["results_parity_adjudication_repro.json"]["n11_k4"]["vp_table_k4"]
    vals: dict[int, dict[int, int]] = {}
    for row in t["rows"]:
        m = int(re.search(r"m = (\d+)", row[0]).group(1))
        vals[m] = {p: int(strip_num(c)) for p, c in zip((3, 5, 7), row[1:])}
        for p in (3, 5, 7):
            if vals[m][p] != vp_block(4, m, p):
                errors.append(f"tab:n11-valuations m={m} p={p}: {vals[m][p]} != exact {vp_block(4, m, p)}")
            if vals[m][p] != int(vp_json[str(m)][str(p)]):
                errors.append(f"tab:n11-valuations m={m} p={p}: differs from certificate valuation table")
    if set(vals) != {7, 8, 9, 10}:
        errors.append("tab:n11-valuations rows must be m = 7..10")
        return
    e2 = {int(p): int(e) for p, e in views[(11, 4)]["hi_exp"].items()}
    src = texts.get(F_CLOS, "")
    combos = {
        "r2=0": lambda p: 10 * vals[9][p] + 14 * vals[8][p],
        "r2=1": lambda p: 9 * vals[9][p] + 20 * vals[8][p],
        "K3": lambda p: vals[10][p] + 7 * vals[9][p] + 20 * vals[8][p],
    }
    for ident, fn in combos.items():
        sur = [fn(p) - e2[p] for p in (3, 5, 7)]
        lit = "$(" + ";\\, ".join(tex_int(s) for s in sur) + ")$"
        if any(s <= 0 for s in sur) or lit not in src:
            errors.append(f"surplus {ident}: printed surpluses differ from recomputed {sur}")
    b_exp = {p: vals[10][p] for p in (3, 5, 7)}
    lit_b = f"B = A(4,10) = 3^{{{b_exp[3]}}} \\cdot 5^{{{b_exp[5]}}} \\cdot 7^{{{b_exp[7]}}}"
    if lit_b not in src:
        errors.append("Theorem n11-k4: factorization of B differs from the exact valuations")
    degs = tuple(-(-e2[p] // b_exp[p]) for p in (3, 5, 7))
    if f"$(d_3, d_5, d_7) = ({degs[0]}, {degs[1]}, {degs[2]})$" not in src:
        errors.append(f"local degrees at (11,4) differ from recomputed {degs}")


def check_n12_sector_bounds(texts: dict[str, str], views: dict, errors: list[str]) -> None:
    """Recompute every vanishing-sector inequality of Theorem n12 for k = 6..11 and the printed minimum surplus."""
    primes = (3, 5, 7, 11, 13)
    surpluses_by_k: dict[int, tuple[int, int]] = {}
    degs_all = set()
    for k in range(6, 12):
        exps = {int(p): int(e) for p, e in views[(12, k)]["hi_exp"].items()}
        v = {m: {p: vp_block(k, m, p) for p in primes} for m in range(2, 12)}
        forms = [
            lambda p: 11 * v[10][p] + 8 * v[9][p],
            lambda p: 11 * v[10][p] + 3 * v[9][p] + 462 * v[6][p],
            lambda p: 11 * v[10][p] + 165 * v[4][p] + 330 * v[5][p] + 462 * v[6][p],
            lambda p: 8 * v[10][p] + 27 * v[9][p] + 48 * v[8][p] + 42 * v[7][p],
            lambda p: 10 * v[10][p] + 27 * v[9][p],
            lambda p: 9 * v[10][p] + 27 * v[9][p],
        ]
        surpluses_by_k[k] = min((fn(p) - exps[p], p) for fn in forms for p in primes)
        v_e = {p: v[11][p] - (1 if p == 3 else 0) for p in primes}
        degs_all.add(tuple(-(-exps[p] // v_e[p]) for p in primes))
    min_all = min(val for val, _ in surpluses_by_k.values())
    min_69 = {surpluses_by_k[k] for k in (6, 7, 8, 9)}
    min_1011 = {surpluses_by_k[k] for k in (10, 11)}
    src = texts.get(F_CLOS, "")
    if min_all <= 0:
        errors.append(f"n12 sector bound fails with surplus {min_all}")
    if min_69 != {(260, 7)} or min_1011 != {(271, 7)}:
        errors.append(f"n12 per-width minimum surpluses unexpected: 6..9={min_69}, 10..11={min_1011}")
    bits_lo = int(260 * math.log2(7))
    if (
        f"with smallest surplus ${min_all}$ valuation units, attained in the channel $p = 7$ "
        f"for $6 \\le k \\le 9$ (more than ${bits_lo}$ bits), rising to $271$ valuation units "
        f"for $k \\in \\{{10, 11\\}}$"
    ) not in src:
        errors.append("n12 smallest valuation-unit surplus wording differs from recomputed values")
    if degs_all != {(2, 2, 2, 1, 1)} or "$(d_3, d_5, d_7, d_{11}, d_{13}) = (2, 2, 2, 1, 1)$" not in src:
        errors.append(f"n12 local degrees differ: {degs_all}")


def check_margins(tables: dict, views: dict, data: dict, errors: list[str]) -> None:
    t = tables.get("tab:margins")
    if t is None or len(t["rows"]) != 7:
        errors.append("tab:margins missing or wrong row count")
        return
    par = data["results_parity_adjudication_repro.json"]
    order = [(11, 4), (12, 6), (12, 7), (12, 8), (12, 9), (12, 10), (12, 11)]
    for row, key in zip(t["rows"], order):
        v = views[key]
        if tuple(int(x) for x in re.findall(r"\d+", row[0])) != key:
            errors.append(f"tab:margins row label {row[0]} expected {key}")
            continue
        mu_q = v["qmax"] + v["cd_bits"]
        hi, lo = v["hi_bits"][0], v["lo_bits"][0]
        exp_cells = [
            f"${tex_int(v['qmax'])}$", f"${tex_int(mu_q)}$", f"${tex_int(v['s_small'])}$",
            f"${tex_int(hi - mu_q)}$ / ${tex_int(lo - mu_q)}$",
            f"${tex_int(hi - v['s_small'])}$ / ${tex_int(lo - v['s_small'])}$",
        ]
        if row[1:] != exp_cells:
            errors.append(f"tab:margins row {key}: {row[1:]} != recomputed {exp_cells}")
        if min(hi - mu_q, lo - mu_q, hi - v["s_small"], lo - v["s_small"]) < 1001:
            errors.append(f"tab:margins row {key}: margin below 1,001 bits")
        if key == (11, 4):
            tm = par["n11_k4"]["true_margins_bits"]
            ref = (tm["q_side_T2"], tm["q_side_T1"], tm["tail_T2"], tm["tail_T1"])
        else:
            tm = par["n12"][f"k{key[1]}"]["margins_bits"]
            ref = (tm["q_side_T_star"], tm["q_side_T_prime"], tm["tail_T_star"], tm["tail_T_prime"])
        if ref != (hi - mu_q, lo - mu_q, hi - v["s_small"], lo - v["s_small"]):
            errors.append(f"tab:margins row {key}: recomputed margins differ from the adjudication record {ref}")
        if not (v["proved"] is True and v["consistency"] is True):
            errors.append(f"certificate {key}: proof or dual-modulus consistency flag is not true")


def check_brackets(tables: dict, views: dict, data: dict, errors: list[str]) -> None:
    t = tables.get("tab:brackets")
    if t is None or len(t["rows"]) != 14:
        errors.append("tab:brackets missing or wrong row count")
        return
    scale = 1 << 1024
    dist_json = {b["label"]: b for b in data["results_parity_adjudication_repro.json"]["dyadic_distances"]["brackets"]}
    names = {"T_2": "hi", "T_1": "lo", "T_*": "hi", "T_*'": "lo", "T_{*,6}": "hi", "T_{*,6}'": "lo"}
    seen = set()
    for row in t["rows"]:
        pair = tuple(int(x) for x in re.findall(r"\d+", row[0]))
        mod_name = row[1].strip("$")
        side = names.get(mod_name)
        if side is None or pair not in views:
            errors.append(f"tab:brackets: unknown row {row[:2]}")
            continue
        if (pair == (12, 6)) != ("{*,6}" in mod_name) or (pair == (11, 4)) != (mod_name in ("T_2", "T_1")):
            errors.append(f"tab:brackets: modulus {mod_name} does not belong to pair {pair}")
        seen.add((pair, side))
        rec = views[pair][side]
        bm = re.fullmatch(r"\$\((0\.\d{4}), (0\.\d{4})\)\$", row[2])
        dm = re.fullmatch(r"\$> 2\^\{-(\d+)\}\$", row[3])
        if not bm or not dm:
            errors.append(f"tab:brackets {pair} {mod_name}: malformed bracket or distance cell")
            continue
        p_lo, p_hi = Fraction(bm.group(1)), Fraction(bm.group(2))
        exps = {int(p): int(e) for p, e in views[pair][side + "_exp"].items()}
        n_ch = len(exps)
        c_val, d_val = (22, 4) if pair == (11, 4) else (8, 2)
        c_pow = c_val**d_val
        lo_r_int = int(rec["frac_r_lo_hex"], 16)
        hi_r_int = int(rec["frac_r_hi_hex"], 16)
        lo_q_int = int(rec["frac_q0_lo_hex"], 16)
        hi_q_int = int(rec["frac_q0_hi_hex"], 16)
        if hi_r_int - lo_r_int != n_ch:
            errors.append(
                f"tab:brackets {pair} {mod_name}: frac_r grid width {hi_r_int - lo_r_int} != channel count {n_ch}"
            )
        if hi_q_int - lo_q_int != n_ch:
            errors.append(
                f"tab:brackets {pair} {mod_name}: frac_q0 grid width {hi_q_int - lo_q_int} != channel count {n_ch}"
            )
        if not (0 < lo_q_int < hi_q_int < scale):
            errors.append(f"tab:brackets {pair} {mod_name}: frac_q0 bracket out of range")
        lo = Fraction(lo_r_int, scale)
        hi = Fraction(hi_r_int, scale)
        if not (p_lo < lo < hi < p_hi):
            errors.append(f"tab:brackets {pair} {mod_name}: printed bracket does not contain the dyadic interval")
        kk = int(dm.group(1))
        dist = min(p_lo, 1 - p_hi)
        if not (dist > Fraction(1, 2**kk)) or dist > Fraction(1, 2 ** (kk - 1)):
            errors.append(f"tab:brackets {pair} {mod_name}: distance exponent {kk} is not the sharp printed bound")
        if not (lo > Fraction(1, 2**1000) and hi < 1 - Fraction(1, 2**1000)):
            errors.append(f"tab:brackets {pair} {mod_name}: interval meets the 2^-1000 neighborhood of Z")
        # Canonical checksum ranges (F07) for global and channel checksums
        kt_vals: list[int] = []
        ck_bad = False
        for m_ck, kf in zip(CK_MODS, CK_KEYS):
            rv = rec["r_" + kf]
            qv = rec["q0_trunc_" + kf]
            if (
                not isinstance(rv, int) or isinstance(rv, bool) or not (0 <= rv < m_ck)
                or not isinstance(qv, int) or isinstance(qv, bool) or not (0 <= qv < m_ck)
            ):
                errors.append(f"tab:brackets {pair} {mod_name}: non-canonical global checksum for {kf}")
                ck_bad = True
                continue
            t_ck = 1
            for p_c, e_c in exps.items():
                t_ck = (t_ck * pow(p_c, e_c, m_ck)) % m_ck
            kt_vals.append(((c_pow * qv - rv) * pow(t_ck, -1, m_ck)) % m_ck)
        if not ck_bad:
            if len(set(kt_vals)) != 1 or not (0 <= kt_vals[0] < c_pow):
                errors.append(f"tab:brackets {pair} {mod_name}: inconsistent global k_T={kt_vals}")
            else:
                k_t = kt_vals[0]
                if not (c_pow * lo_q_int < k_t * scale + hi_r_int and k_t * scale + lo_r_int < c_pow * hi_q_int):
                    errors.append(
                        f"tab:brackets {pair} {mod_name}: half-open dyadic intervals fail strict intersection"
                    )
        ch_keys = (
            ("s_big_ck", "b1_red_ck", "b2_red_ck", "b3_red_ck", "r_ck", "q0_trunc_ck")
            if pair == (11, 4)
            else ("s_big_ck", "e_s_red_ck", "r_ck", "q0_trunc_ck")
        )
        for ch in rec.get("channels", []):
            for ckf in ch_keys:
                arr = ch.get(ckf, [])
                if len(arr) != len(CK_MODS):
                    errors.append(f"tab:brackets {pair} {mod_name}: channel p={ch.get('p')} {ckf} wrong length")
                    continue
                for val, m_ck in zip(arr, CK_MODS):
                    if not isinstance(val, int) or isinstance(val, bool) or not (0 <= val < m_ck):
                        errors.append(
                            f"tab:brackets {pair} {mod_name}: non-canonical channel checksum p={ch.get('p')} {ckf}"
                        )
        if strip_num(row[4]) != str(rec["r_mod_1e9p7"]) or strip_num(row[5]) != str(rec["q0_trunc_mod_1e9p7"]):
            errors.append(f"tab:brackets {pair} {mod_name}: checksum differs from the certificate")
        label = f"({pair[0]},{pair[1]}) " + {"T_2": "T2", "T_1": "T1"}.get(
            mod_name, "T*" if side == "hi" else "T*'"
        )
        dj = dist_json.get(label)
        if dj is None or int(dj["distance_ge_2_pow_minus"]) != kk:
            errors.append(f"tab:brackets {label}: distance exponent differs from the adjudication record")
    if len(seen) != 14:
        errors.append("tab:brackets: rows do not cover all 14 (pair, modulus) combinations")


def check_frontier(tables: dict, errors: list[str]) -> None:
    t = tables.get("tab:frontier")
    if t is None:
        errors.append("tab:frontier missing")
        return
    open_after = {10: 2, 11: 3, 12: 4}
    closed_here = {10: 0, 11: 1, 12: 6}
    total_open = 0
    for row in t["rows"][:3]:
        n = int(strip_num(row[0]))
        got_open = row[3]
        nums = [int(x) for x in re.findall(r"\d+", got_open)]
        count = len(nums) if "\\{" in got_open else nums[-1] - nums[0] + 1
        if count != open_after[n]:
            errors.append(f"tab:frontier n={n}: open widths count {count} != {open_after[n]}")
        total_open += count
        here = re.sub(r"\((?:Theorem|Thm\.)~\\ref\{[^}]+\}\)", "", row[2])
        if "none" in here:
            cnt_h = 0
        else:
            cnt_h = 0
            for part in here.split(","):
                m_rng = re.search(r"(\d+)\s*\\le\s*k\s*\\le\s*(\d+)", part)
                m_eq = re.search(r"k\s*=\s*(\d+)", part)
                if m_rng:
                    cnt_h += int(m_rng.group(2)) - int(m_rng.group(1)) + 1
                elif m_eq:
                    cnt_h += 1
        if cnt_h != closed_here[n]:
            errors.append(f"tab:frontier n={n}: closed-here count {cnt_h} != {closed_here[n]}")
    last = [strip_num(c) for c in t["rows"][3]]
    if last != ["Openpairs", "16", "7closed", "9"] or total_open != 9:
        errors.append(f"tab:frontier totals row {last} inconsistent with 16 - 7 = 9")


def check_p17(texts: dict[str, str], tables: dict, data: dict, errors: list[str]) -> None:
    d = data["results_p17_exceptional_orbits.json"]
    t = tables.get("tab:p17")
    src = texts.get(F_P17, "")
    if t is None or len(t["rows"]) != 2:
        errors.append("tab:p17 missing or wrong row count")
        return
    claimed = d["claim"]["claimed_values"]
    for row in t["rows"]:
        k = int(strip_num(row[0]))
        a_vec = [a_mod(k, m, 17) for m in range(2, 6)]
        w5 = (a_mod(k, 5, 17) - 1) % 17
        slope = 48 * w5 % 17
        period = int(d["part3_alpha"][str(k)]["alpha_minimal_period"])
        alpha = d["part3_alpha"][str(k)]["alpha_one_period"]
        residue = (alpha[1 % period] + slope) % 17
        exp = [
            f"${k}$", "$(" + ", ".join(str(x) for x in a_vec) + ")$", f"${w5}$", f"${slope}$", f"${period}$",
            f"${alpha[1 % period]}$", f"${residue}$", f"${289 * period}$", "$16/289$",
        ]
        if row != exp:
            errors.append(f"tab:p17 k={k}: {row} != recomputed {exp}")
        if a_vec != d["part1_arithmetic"]["per_k"][str(k)]["A_mod17_m2_to_m12"][:4]:
            errors.append(f"tab:p17 k={k}: A(k, m) mod 17 differs from the certificate")
        if (
            slope != claimed["slope"][str(k)]
            or residue != claimed["residue_n25"][str(k)]
            or 289 * period != claimed["progression_modulus"][str(k)]
            or period != claimed["period"][str(k)]
        ):
            errors.append(f"tab:p17 k={k}: recomputed values differ from the certificate claims")
        region = re.search(r"\\alpha_" + str(k) + r" &= \((.*?)\)", src, re.S)
        printed = [int(x) for x in re.findall(r"\d+", region.group(1))] if region else []
        if printed != [int(x) for x in alpha]:
            errors.append(f"alpha_{k} vector in Theorem p17 differs from the certificate")
        if any(a_mod(k, m, 17) != 1 for m in range(6, 40)):
            errors.append(f"k={k}: A(k, m) is not 1 mod 17 for some 6 <= m < 40")
    cls = d["part2_orbits"]["classification"]
    if (cls["orbits"], cls["exceptional_orbits"], cls["cross_intersecting_distinct_exceptional_pairs"]) != (364, 48, 0):
        errors.append("p17 orbit classification in the certificate differs from 364 / 48 / 0")
    if any(int(v) != 0 for v in cls["compatible_j_subsets_B_with_B_minus_A_full_by_j"].values()):
        errors.append("p17 compatible subsets are not all zero in the certificate")
    if d["verdict"] != "VERIFIED" or not all(d["checks"].values()):
        errors.append("p17 certificate verdict or checks are not all true")
    if d["part3_P8"]["term_count"] != 224:
        errors.append("P_8 term count differs from 224")


def check_feasibility(tables: dict, data: dict, errors: list[str]) -> None:
    t = tables.get("tab:feasibility")
    rows = data["results_frontier_audit_and_theorems.json"]["feasibility_matrix"]
    if t is None or len(t["rows"]) != len(rows) or len(rows) != 19:
        errors.append("tab:feasibility missing or row count differs from 19")
        return
    for row, r in zip(t["rows"], rows):
        diff = r["top_minus_qmax_loose"]
        exp = [
            f"$({r['n']}, {r['k']})$", f"${r['gcd_ek_n']}$", f"${r['c_2n_div_g']}$",
            f"${tex_int(r['M_prime_bits_interval'][0])}$", f"${tex_int(r['q_max_loose_ub'])}$",
            f"${tex_int(r['a_nm2_pow_nm1_bits_lb'])}$", f"${'-' if diff < 0 else '+'}{tex_int(abs(diff))}$",
        ]
        if row[:7] != exp:
            errors.append(f"tab:feasibility ({r['n']},{r['k']}): {row[:7]} != certificate {exp}")
        if diff != r["a_nm2_pow_nm1_bits_lb"] - r["q_max_loose_ub"]:
            errors.append(f"tab:feasibility ({r['n']},{r['k']}): difference column inconsistent")
        positive = diff > 0
        closed = row[7].startswith("Thm.")
        if positive and not closed:
            errors.append(f"tab:feasibility ({r['n']},{r['k']}): positive difference on an open row")


def check_asymmetric_tail_regression(texts: dict[str, str], errors: list[str]) -> None:
    """Verify both Remark 2.1's signed-sum counterexample and Remark 2.4's scaled-interval regression."""
    # Remark 2.1: c=1, d=2, B=T=2^1002, q=3, S_small=-3, S_big=3B+6 => R_trunc=6 in (4, T-4)
    t_r21 = 1 << 1002
    s_big_r21 = 3 * t_r21 + 6
    s_r21 = s_big_r21 - 3
    if s_r21 != (1 + t_r21) * 3 or (s_big_r21 % t_r21) != 6 or not (4 < 6 < t_r21 - 4):
        errors.append("Remark 2.1 signed-sum counterexample failed live check")
    # Remark 2.4 regression: c=q=q_max=1, d=2, B=T=3^1000, S_big=B+1, sigma_-=sigma_+=0
    # Unscaled [1, 1] mod 1 = {0} misses R_trunc/T = 1/T; scaled [1/T, 1/T] mod 1 = {1/T} contains it.
    base, exp = 3, 1000
    t_reg = pow(base, exp)
    s_reg = t_reg + 1
    r_reg = s_reg % t_reg
    if r_reg != 1 or s_reg != (1 + t_reg) * 1 or not ((1 << 1000) < t_reg):
        errors.append("Remark 2.4 scaled-interval regression failed setup check")
    r_frac = Fraction(r_reg, t_reg)
    if r_frac == Fraction(0) or not (Fraction(1, t_reg) <= r_frac <= Fraction(1, t_reg)):
        errors.append("Remark 2.4 scaled-interval regression failed containment check")
    scaled_lit = r"[(c^d - c^{d-1}\sigma_+)/T,\; (c^d q_{\max} - c^{d-1}\sigma_-)/T]"
    if scaled_lit not in texts.get(F_CRIT, ""):
        errors.append("Remark 2.4 lacks the /T scaling on the asymmetric-tail interval")


def check_a_k9_floors(texts: dict[str, str], data: dict[str, Any], errors: list[str]) -> None:
    """Verify exact floors and D_LOG=100,000 brackets for A(4,9), A(6,9), and folded channel examples."""
    with localcontext() as ctx:
        ctx.prec = 100
        l2 = Decimal(2).ln()
        l_map = {p: Decimal(p).ln() / l2 for p in (3, 5, 7, 11, 13)}
        la49 = sum(Decimal(vp_block(4, 9, p)) * l_map[p] for p in (3, 5, 7))
        la69 = sum(Decimal(vp_block(6, 9, p)) * l_map[p] for p in (3, 5, 7, 11, 13))
        lc11 = Decimal(725764) * l_map[7]
        lc12 = Decimal(3154174) * l_map[3]
    for label, val, want in (
        ("A(4,9)", la49, 1_407_867),
        ("A(6,9)", la69, 1_870_942),
        ("7^725764", lc11, 2_037_477),
        ("3^3154174", lc12, 4_999_247),
    ):
        frac = val - int(val)
        if int(val) != want or frac < Decimal("1e-20") or frac > Decimal("1") - Decimal("1e-20"):
            errors.append(f"exact floor check failed for {label}: got {int(val)}, expected {want}")
    fc = data["results_parity_adjudication_repro.json"]["folded_channel_sizes"]
    if (
        fc["floor_log2_A_4_9"] != 1_407_865
        or fc["floor_log2_A_6_9"] != 1_870_939
        or fc["n11_k4_class_8_1_p7_bits_ub"] != 2_037_481
        or fc["n12_k6_class_3_20_p3_bits_ub"] != 4_999_272
    ):
        errors.append("folded_channel_sizes JSON values changed unexpectedly")
    for rel in (F_CRIT, F_CLOS):
        src = texts.get(rel, "")
        for bad in (r"\lfloor \log_2 A(4,9) \rfloor = 1{,}407{,}865", r"\lfloor \log_2 A(6,9) \rfloor = 1{,}870{,}939"):
            if bad in src:
                errors.append(f"false exact floor equality {bad!r} in {rel}")
    crit = texts.get(F_CRIT, "")
    for lit in (
        r"\log_2 7^{725764} \in [2{,}037{,}473,\; 2{,}037{,}481]",
        "(exact floor $2{,}037{,}477$)",
        r"\log_2 A(4,9) \in [1{,}407{,}865,\; 1{,}407{,}873]",
        "(exact floor $1{,}407{,}867$)",
        r"\log_2 3^{3154174} \in [4{,}999{,}239,\; 4{,}999{,}272]",
        "(exact floor $4{,}999{,}247$)",
        r"\log_2 A(6,9) \in [1{,}870{,}939,\; 1{,}870{,}949]",
        "(exact floor $1{,}870{,}942$)",
    ):
        if lit not in crit:
            errors.append(f"Section 2.2 missing verified bracket/floor literal {lit!r}")
    if r"\log_2 A(4,9) \in [1{,}407{,}865,\; 1{,}407{,}873]$ (exact floor $1{,}407{,}867$)" not in texts.get(F_CLOS, ""):
        errors.append("Theorem 2 proof missing verified A(4,9) bracket and exact floor")


def check_red_and_orbit_counts(
    texts: dict[str, str], data: dict[str, Any], views: dict[tuple[int, int], dict[str, Any]], errors: list[str]
) -> None:
    """Cross-check retained red-class sets, (H2) for excluded classes (F06), and orbit counts."""
    g11 = data["results_n11_k4.json"]["gate1a"]
    o11 = data["results_n11_k4.json"]["orbit_counts"]
    p11 = data["results_parity_adjudication_repro.json"]["n11_k4"]
    reds = [int(g11["red_b1_count"]), int(g11["red_b2_count"]), int(g11["red_b3_count"])]
    if reds != [52, 12, 1] or p11["red_counts_j1_j2_j3"] != reds:
        errors.append(f"n11 red counts mismatch: gate1a={reds}, parity={p11['red_counts_j1_j2_j3']}")
    # Recompute exact (11,4) red sets, (H2), and a4/a5-restored vanishing counts (F02)
    vp4 = {m: {p: vp_block(4, m, p) for p in (3, 5, 7)} for m in range(2, 11)}
    t2 = {int(p): int(e) for p, e in views[(11, 4)]["hi_exp"].items()}
    pe_b = vp4[10]
    exp_big11 = {(0, m) for m in range(10, 14)} | {(1, m) for m in range(16, 20)} | {(2, m) for m in range(21, 29)}
    got_big11 = [tuple(int(x) for x in pair) for pair in g11.get("big_classes", [])]
    if len(got_big11) != len(set(got_big11)) or set(got_big11) != exp_big11:
        errors.append("n11 big_classes set mismatch")
    red11: dict[int, set[tuple[int, int]]] = {1: set(), 2: set(), 3: set()}
    van11: dict[int, int] = {1: 0, 2: 0, 3: 0}
    for r in range(11):
        t = 10 - r
        mr = t * (t - 1) // 2
        m_hi = 13 if r == 0 else (19 if r == 1 else mr)
        for m in range(m_hi + 1):
            k3 = min(math.comb(t, 3), k_j_bound(m, 3))
            k4 = min(math.comb(t, 4), k_j_bound(m, 4))
            k7 = min(math.comb(t, 7), k_j_bound(m, 7)) if r in (2, 3) else 0
            e8_min = max(0, m - k7)
            mv_safe = {p: t * vp4[9][p] + e8_min * vp4[8][p] + (45 - mr) * vp4[3][p] for p in (3, 5, 7)}
            mv_full = {p: mv_safe[p] + (120 - k3) * vp4[4][p] + (210 - k4) * vp4[5][p] for p in (3, 5, 7)}
            for j in (1, 2, 3):
                if not all(j * pe_b[p] + mv_safe[p] >= t2[p] for p in (3, 5, 7)):
                    red11[j].add((r, m))
                    if all(j * pe_b[p] + mv_full[p] >= t2[p] for p in (3, 5, 7)):
                        van11[j] += 1
    if [len(red11[1]), len(red11[2]), len(red11[3])] != [52, 12, 1]:
        errors.append(f"n11 recomputed red counts mismatch: {[len(red11[j]) for j in (1, 2, 3)]}")
    if (van11[1], van11[2], van11[3]) != (11, 3, 0):
        errors.append(f"n11 vanishing-after-a4-a5 counts mismatch: {van11}")
    clos = texts.get(F_CLOS, "")
    for lit in (
        f"retains ${reds[0]}$ red classes at level $1$",
        f"retains ${reds[1]}$ red classes at level $2$",
        f"and ${reds[2]}$ red class at level $3$",
        f"(${van11[1]}$ at level $1$ and ${van11[2]}$ at level $2$), the product $B^j S_{{\\mathrm{{class}}}}$ vanishes modulo $T_2$",
        f"with ${o11['red_orbits']}$ orbits in total",
        f"${tex_int(o11['r0_orbits'])}$ orbits under $S_{{10}}$",
        f"${tex_int(o11['r1_orbits'])}$ orbits under $S_9$",
        f"${tex_int(o11['r2_orbits'])}$ orbits under $S_8$",
        f"a total of ${tex_int(o11['r0_orbits'] + o11['r1_orbits'] + o11['r2_orbits'])}$ orbits",
    ):
        if lit not in clos:
            errors.append(f"Section 3 missing n11 count literal {lit!r}")
    # Recompute exact 14-member red set at every k in {6..11} and enforce (H2) for excluded classes (F06)
    expected_red12 = (
        {(7, m) for m in range(6)}
        | {(8, m) for m in range(4)}
        | {(9, m) for m in range(2)}
        | {(10, 0), (11, 0)}
    )
    primes12 = (3, 5, 7, 11, 13)
    all_classes12 = [(r, m) for r in range(1, 12) for m in range((11 - r) * (10 - r) // 2 + 1)]
    for k in range(6, 12):
        vp_k = {m: {p: vp_block(k, m, p) for p in primes12} for m in range(2, 12)}
        pe_e = {p: vp_k[11][p] - (1 if p == 3 else 0) for p in primes12}
        t_star = {int(p): int(e) for p, e in views[(12, k)]["hi_exp"].items()}

        def min_vp_rm(r: int, m: int, p: int, _vp: dict[int, dict[int, int]] = vp_k) -> int:
            t = 11 - r
            mr = t * (t - 1) // 2
            k3 = min(math.comb(t, 3), k_j_bound(m, 3))
            k4 = min(math.comb(t, 4), k_j_bound(m, 4))
            k5 = min(math.comb(t, 5), k_j_bound(m, 5))
            return (
                t * _vp[10][p]
                + m * _vp[9][p]
                + (55 - mr) * _vp[3][p]
                + (165 - k3) * _vp[4][p]
                + (330 - k4) * _vp[5][p]
                + (462 - k5) * _vp[6][p]
            )

        recomp_red = {
            (r, m) for (r, m) in all_classes12 if not all(pe_e[p] + min_vp_rm(r, m, p) >= t_star[p] for p in primes12)
        }
        if recomp_red != expected_red12:
            errors.append(f"n12 k={k}: recomputed red set {sorted(recomp_red)} != exact 14-member set")
        for r, m in all_classes12:
            if (r, m) not in expected_red12 and not all(pe_e[p] + min_vp_rm(r, m, p) >= t_star[p] for p in primes12):
                errors.append(f"n12 k={k}: excluded class {(r, m)} violates (H2)")
        raw_red = (
            data["results_n12_k6.json"]["gate1a"].get("red_classes")
            if k == 6
            else data["results_n12_k7_to_k10.json"]["verified_by_k"][str(k)]["gate1a"].get("red_classes")
        )
        if k == 6 and raw_red is None:
            errors.append("n12 k=6: missing gate1a.red_classes")
        if raw_red is not None:
            stored = [tuple(int(x) for x in pair) for pair in raw_red]
            stored_set = set(stored)
            if len(stored) != 14 or len(stored_set) != 14 or stored_set != expected_red12:
                errors.append(f"n12 k={k}: stored red_classes {sorted(stored_set)} != exact 14-member set")
            for r, m in all_classes12:
                if (r, m) not in stored_set and not all(pe_e[p] + min_vp_rm(r, m, p) >= t_star[p] for p in primes12):
                    errors.append(f"n12 k={k}: class {(r, m)} omitted from stored red_classes violates (H2)")
    if (
        "retains the $14$ red classes $(7, 0..5)$, $(8, 0..3)$, $(9, 0..1)$, $(10, 0)$, and $(11, 0)$ at level $1$"
        not in clos
    ):
        errors.append("Section 3 missing exact 14-member n12 red-class listing")
    o6 = data["results_n12_k6.json"]["orbit_counts"]
    if f"${o6['r1_orbits']} + {tex_int(o6['r2_orbits'])} + {o6['r3_orbits']} = {tex_int(o6['total_orbits'])}$" not in clos:
        errors.append("Section 3 missing n12 k=6 orbit count literal")
    o7 = data["results_n12_k7_to_k10.json"]["gate2b_rust_orbits_check"]
    if (
        f"${o7['r1_orbits']} + {tex_int(o7['r2_orbits'])} + {o7['r3_orbits']} = {tex_int(o7['total_orbits'])}$" not in clos
        or f"${tex_int(o7['measured_nonzero_e87z'])}$ distinct class-indexed tuples" not in clos
        or f"corrected enumeration of ${tex_int(o7['k7_subcases'])}$ subcases" not in clos
    ):
        errors.append("Section 3 missing n12 k=7..11 orbit or tuple count literal")


def check_blueprint(texts: dict[str, str], data: dict[str, Any], errors: list[str]) -> None:
    """Cross-check every Remark 6.1 (12, 5) blueprint parameter against the frozen JSON."""
    bp = data["results_frontier_v2_sharpenings.json"]["n12_k5_blueprint"]
    feas = texts.get(F_FEAS, "")
    if bp["status"] != "VERIFIED BLUEPRINT, NOT A CERTIFICATE (no residues computed)":
        errors.append("n12_k5_blueprint status is not roadmap-only")
    q_ceil = int(bp["quotient_ceiling_exponent"])
    hi_lo = int(bp["higher_modulus_lower_log2"])
    lo_lo = int(bp["lower_modulus_lower_log2"])
    q_mar = int(bp["q_side_margin_lower_modulus_bits"])
    t_mar = int(bp["tail_margin_lower_modulus_bits"])
    s_ub = int(bp["s_small_upper_bits_deg4"])
    ms = bp["max_small_class"]
    if lo_lo - q_ceil - 12 != q_mar or lo_lo - s_ub != t_mar:
        errors.append("n12_k5_blueprint margins inconsistent with lower_modulus_lower_log2")
    by_r = bp["big_graph_orbits_by_r"]
    if sum(by_r.values()) != int(bp["big_graph_orbits"]):
        errors.append("n12_k5_blueprint orbit sum mismatch")
    reds = bp["red_counts_j1_j2_j3"]
    for lit in (
        f"${tex_int(q_ceil)}$ bits",
        f"${tex_int(hi_lo)}$ and ${tex_int(lo_lo)}$",
        f"margin of ${tex_int(q_mar)}$ bits",
        f"The ${bp['big_class_count']}$ big classes",
        f"comprise ${tex_int(bp['big_graph_orbits'])}$ orbits",
        f"${tex_int(by_r['r0'])}$, ${tex_int(by_r['r1'])}$, ${tex_int(by_r['r2'])}$, and ${by_r['r3']}$",
        f"There are ${reds[0]}$, ${reds[1]}$, and ${reds[2]}$ red classes",
        f"${tex_int(ms['class_ub'])}$ bits",
        f"2^{{{s_ub}}}",
        f"is ${tex_int(t_mar)}$ bits",
    ):
        if lit not in feas:
            errors.append(f"Remark 6.1 missing blueprint literal {lit!r}")


def check_n10_moduli(texts: dict[str, str], tables: dict, data: dict, errors: list[str]) -> None:
    t = tables.get("tab:n10-k2-moduli")
    k2 = data["results_frontier_v2_sharpenings.json"]["n10_k2"]
    # Recompute log2(q_max_tight(10, 2)) and log2(T) independently in 100-digit Decimal (never forms m >= 9 blocks)
    with localcontext() as ctx:
        ctx.prec = 100
        l2 = Decimal(2).ln()
        l3, l5 = Decimal(3).ln() / l2, Decimal(5).ln() / l2
        a5_2 = pow(3, 16) * pow(5, 120)
        t5_2 = 2 * a5_2 - 1
        vw3 = 9 * vp_block(2, 8, 3) + 36 * vp_block(2, 7, 3) + 84 * vp_block(2, 6, 3)
        vw5 = 9 * vp_block(2, 8, 5) + 36 * vp_block(2, 7, 5) + 84 * vp_block(2, 6, 5)
        log2_2w0 = Decimal(1) + Decimal(vw3) * l3 + Decimal(vw5) * l5 + Decimal(126) * (Decimal(t5_2).ln() / l2)
        log2_mp = Decimal(256) * l3 + Decimal(32639) * l5
        q_exact = log2_2w0 - log2_mp
    q_json = Decimal(k2["q_max_tight_10_2"]["log2_reporting"])
    if abs(q_json - q_exact) > Decimal("1e-5"):
        errors.append(f"q_max_tight(10,2) log2_reporting {q_json} differs from Decimal {q_exact:.6f}")
    if t is None or len(t["rows"]) != 4:
        errors.append("tab:n10-k2-moduli missing or wrong row count")
        return
    keys = ["R21_5pow175324", "waveE_3pow5472_5pow171590", "seatA_new_3pow5712_5pow171426", None]
    exps_list = [(0, 175324), (5472, 171590), (5712, 171426), (6000, 171228)]
    v5_w0 = int(k2["base_valuations"]["v5_W0"])
    if v5_w0 != vw5:
        errors.append(f"v5_W0 {v5_w0} differs from recomputed {vw5}")
    sb_dir = data["results_r25_sharp_bounds.json"]["n10_k2_t_direct_and_f10"]
    for row, key, (e3, e5) in zip(t["rows"], keys, exps_list):
        with localcontext() as ctx:
            ctx.prec = 100
            exact = Decimal(e3) * l3 + Decimal(e5) * l5
            if key is not None:
                rec = k2["moduli_vs_common_exact_q_max"][key]
                rep = Decimal(rec["log2_reporting"])
                if abs(rep - exact) > Decimal("1e-4"):
                    errors.append(f"tab:n10-k2-moduli {key}: JSON log2_reporting {rep} differs from Decimal {exact:.5f}")
                if v5_w0 - e5 != rec["five_adic_cutoff"]:
                    errors.append(f"tab:n10-k2-moduli {key}: JSON cutoff mismatch")
                if not rec["exceeds_exact_q_max_tight"]:
                    errors.append(f"tab:n10-k2-moduli {key}: JSON exceeds_exact_q_max_tight false")
            else:
                rep = Decimal(sb_dir["log2_T_direct_50dec"])
                if abs(rep - exact) > Decimal("1e-40"):
                    errors.append(f"tab:n10-k2-moduli T_direct: JSON log2 differs from Decimal {exact:.50f}")
                if v5_w0 - e5 != int(sb_dir["five_adic_cutoff"]):
                    errors.append("tab:n10-k2-moduli T_direct: JSON cutoff mismatch")
            printed = Decimal(strip_num(row[1]))
            margin = Decimal(strip_num(row[2]))
            if not (printed <= exact < printed + Decimal("0.001")):
                errors.append(f"tab:n10-k2-moduli ({e3},{e5}): log2 not rounded down to 3 decimals")
            if not (margin <= exact - q_exact < margin + Decimal("0.01")):
                errors.append(f"tab:n10-k2-moduli ({e3},{e5}): margin not rounded down to 2 decimals")
        if int(strip_num(row[3])) != v5_w0 - e5:
            errors.append(f"tab:n10-k2-moduli ({e3},{e5}): cutoff differs from 187,392 - e5")
        if exact <= q_exact:
            errors.append(f"tab:n10-k2-moduli ({e3},{e5}): modulus does not exceed q_max_tight")
    src = texts.get(F_STRUCT, "")
    q_print = re.findall(r"q_\{\\max,\\mathrm\{tight\}\}\(10,2\) \\le 2\^\{(\d+\.\d+)\}", src)
    if not q_print or any(not (q_exact <= Decimal(x) < q_exact + Decimal("0.001")) for x in q_print):
        errors.append("q_max_tight(10,2) bound not rounded up to 3 decimals")
    c3 = k2["C3_new_modulus"]
    star = c3["star_ie_three_channel_survivors_Q_dQ_mult"]
    cases = [f"$({k.split('_')[0]}, {k.split('_')[1]}, {v})$" for k, v in star.items()]
    if len(cases) != 4 or any(src.count(c) != 1 for c in cases):
        errors.append("four weighted star cases differ from the certificate")
    if (c3["five_adic_cutoff"], c3["b3_0_eliminated_i_le"], c3["min_nonstar_v3_b3_0"]["value"]) != (15966, 58, 5712):
        errors.append("T_new cutoff, elimination bound, or non-star minimum differs from the certificate")
    dom = c3["family_level_dominance_all_r2_sectors"]
    w = dom["strictness_witness"]
    if (dom["tuples_scanned"], dom["new_only_survivors"], w["i"], w["one5"], w["loss5"], w["v3"]) != (
        3256, 0, 59, 112, 15824, 6048
    ):
        errors.append("dominance scan record differs from 3,256 / 0 / (59, 112, 15,824, 6,048)")
    if 496 * w["i"] - 120 * w["one5"] != w["loss5"] or 6144 - 32 * w["i"] + 16 * w["one5"] != w["v3"]:
        errors.append("dominance witness violates the loss or valuation formula")
    members = [frozenset(m) for m in w.get("members", [])]
    if len(members) != w["i"] or len(set(members)) != w["i"]:
        errors.append("dominance witness member list missing or contains duplicates")
    if any(len(a) != 4 or any(a.isdisjoint(b) for b in members) for a in members):
        errors.append("dominance witness member list is not an intersecting 4-graph")
    elif members:
        uni = frozenset().union(*members)
        shadow5 = {a | {x} for a in members for x in uni - a}
        if len(uni) != 10 or len(shadow5) != w["one5"]:
            errors.append(f"dominance witness shadow mismatch: |U|={len(uni)}, one5={len(shadow5)} vs {w['one5']}")


def check_n12_k2(texts: dict[str, str], tables: dict[str, Any], data: dict[str, Any], errors: list[str]) -> None:
    """Cross-check D_{12}(2) mod 11 closure against results_n12_k2_mod11.json and live arithmetic."""
    d = data["results_n12_k2_mod11.json"]
    if d.get("proved_D12_2_not_in_Z") is not True or d["conclusion"].get("methods_agree") is not True:
        errors.append("results_n12_k2_mod11.json proof or agreement flag false")
    if d["toy_sanity_checks"].get("all_exact_match") is not True:
        errors.append("results_n12_k2_mod11.json toy sanity check flag false")
    am = {m: a_mod(2, m, 11) for m in range(2, 12)}
    wm = {m: (am[m] - 1) % 11 for m in range(2, 12)}
    ar = d["arithmetic"]
    if {str(m): am[m] for m in range(2, 12)} != ar["a_m_mod_11"]:
        errors.append("D_{12}(2) a_m mod 11 mismatch")
    if {str(m): wm[m] for m in range(2, 12)} != ar["w_m_mod_11"]:
        errors.append("D_{12}(2) w_m mod 11 mismatch")
    a11_121 = a_mod(2, 11, 121)
    d_act = 1
    for m in range(2, 11):
        d_act = d_act * pow(am[m], math.comb(11, m - 1), 11) % 11
    if (a11_121, (a11_121 + 24) % 121, d_act) != (9, 33, 4) or ar["d_act_mod_11"] != 4 or ar["v11_m_prime"] != 1:
        errors.append("D_{12}(2) mod 121 or d_act arithmetic mismatch")
    ma = d["method_a_independence_polynomial"]
    mb = d["method_b_centered_orbit_cancellation"]
    if (
        ma["inf_only_lower_configs"],
        ma["inf_only_nonzero_poly_evals"],
        ma["inf_only_sum_mod_11"],
        ma["one_avoiding_inf_lower_configs"],
        ma["one_avoiding_inf_nonzero_poly_evals"],
        ma["one_avoiding_inf_sum_mod_11"],
        ma["total_lower_configs"],
        ma["total_nonzero_poly_evals"],
        ma["d_inact_mod_11"],
    ) != (1_048_576, 955_908, 6, 10, 10, 8, 1_048_586, 955_918, 3):
        errors.append("D_{12}(2) Method A counts or sums mismatch")
    exp_sub = [3, 0, 8, 4, 3, 5, 2, 10, 8, 7, 7, 5, 7]
    got_sub = [int(mb["residue_mod_11_by_avoiding_inf_size"][str(r)]) for r in range(13)]
    if got_sub != exp_sub or sum(got_sub) % 11 != 3 or mb["d_inact_mod_11"] != 3:
        errors.append(f"D_{12}(2) Method B subtotals mismatch: {got_sub}")
    if d["conclusion"]["delta_mod_11"] != 10 or (3 - d_act) % 11 != 10:
        errors.append("D_{12}(2) Delta mod 11 mismatch")
    t = tables.get("tab:n12-k2-orbits")
    if t is None or len(t["rows"]) != 3:
        errors.append("tab:n12-k2-orbits missing or wrong row count")
    else:
        for row, layer in zip(t["rows"], ("3", "4", "5")):
            oc = ma["orbit_counts"][layer]
            exp = [f"${layer}$", f"${oc['all']}$", f"${oc['self_intersecting']}$", f"${oc['through_inf']}$", f"${oc['avoiding_inf']}$"]
            if row != exp:
                errors.append(f"tab:n12-k2-orbits layer {layer}: {row} != {exp}")
    clos = texts.get(F_CLOS, "")
    for lit in (
        "$(a_2, \\dots, a_{11}) \\equiv (1, 9, 9, 3, 1, 9, 9, 3, 1, 9) \\pmod{11}$",
        "$a_{11} + 24 \\equiv 33 \\pmod{121}$",
        "$v_{11}(M'(12,2)) = 1$",
        "$d_{\\mathrm{act}}(12,2) = \\prod_{m=2}^{10} a_m^{\\binom{11}{m-1}} \\equiv 4 \\pmod{11}$",
        "$2^{20} = 1{,}048{,}576$",
        "$955{,}908$ nonzero evaluations summing to $6 \\pmod{11}$",
        "$955{,}918$ nonzero evaluations",
        "$(3, 0, 8, 4, 3, 5, 2, 10, 8, 7, 7, 5, 7) \\pmod{11}$",
        "$\\Delta(12,2) \\equiv 10 \\pmod{11}$",
    ):
        if lit not in clos:
            errors.append(f"Section 3 D_{{12}}(2) missing literal {lit!r}")


def check_sharp_bounds(texts: dict[str, str], data: dict[str, Any], errors: list[str]) -> None:
    """Cross-check results_r25_sharp_bounds.json (deg-indep, (10,1) 8/10, T_direct, F01/F04/F10/F12, p=5)."""
    sb = data["results_r25_sharp_bounds.json"]
    # 1. Degree-independent criterion + strict improvement example
    di = sb["degree_independent_criterion"]
    ex = di["strict_improvement_example"]
    if di.get("all_passed") is not True or int(di["total_randomized_cases"]) != 3600:
        errors.append("degree_independent_criterion randomized checks failed")
    c_e, b_e, t_e, s_e = 8, 9, 81, 35
    mp_e = c_e + b_e
    l_e = t_e // math.gcd(b_e, t_e)
    r_e = (s_e - b_e * pow(mp_e, -1, l_e) * (s_e % l_e)) % t_e
    rt_e = (c_e * s_e - b_e * (s_e % l_e)) % t_e
    if (l_e, r_e, rt_e) != (9, 26, 46) or (ex["L"], ex["R"], ex["R_trunc_deg2"]) != (9, 26, 46):
        errors.append("degree-independent strict example mismatch")
    if r_e in range(8, 25) or 127 % t_e != rt_e or not (64 <= 127 <= 192):
        errors.append("degree-independent example containment failure")
    # 2. Sharp (10,1) obstruction (8 and 10)
    sh = sb["sharp_n10_k1_obstruction"]
    if (
        sh["Q_bit_length"],
        sh["kappa_6_8"],
        sh["kappa_6_10"],
        sh["J_8_26_bit_length"],
        sh["Q_floordiv_F_10_33"],
        sh["F_9_54_floordiv_Q"],
        sh["sharp_two_channel_threshold"],
        sh["sharp_arbitrary_modulus_threshold"],
    ) != (12655, 26, 33, 12628, 399, 336, 8, 10):
        errors.append("sharp_n10_k1_obstruction values mismatch")
    if kk_shadow(8, 6) != 26 or kk_shadow(10, 6) != 33:
        errors.append("Kruskal-Katona kappa_6(8)/kappa_6(10) mismatch")
    if not (sh["J_8_26_lt_Q"] and sh["Q_lt_J_7_42"] and sh["gcd_F_M_prime_eq_1"] and sh["gcd_w4_3t5_eq_1"]):
        errors.append("sharp_n10_k1_obstruction boolean flags false")
    # 3. T_direct + F10
    td = sb["n10_k2_t_direct_and_f10"]
    if td["grouped_identity_coeffs_r_u_f"] != [1536, 256, 32] or td["five_adic_cutoff"] != 16164:
        errors.append("T_direct identity coefficients or cutoff mismatch")
    if td["kk_max_V"] != 120 or td["required_V_min_for_new_only_survivor"] != 152:
        errors.append("T_direct KK max V mismatch")
    mx_v = 0
    for r in range(10):
        f_min = kk_shadow(r, 7)
        for u in range(f_min, 58 - 6 * r):
            mx_v = max(mx_v, 64 * r + 32 * u - 8 * f_min - 16 * kk_shadow(u, 6))
    if mx_v != 120 or not (mx_v < 152):
        errors.append(f"recomputed T_direct KK max V {mx_v} != 120")
    sw = td["strictness_witness"]
    mem = [frozenset(m) for m in sw["members"]]
    if (sw["i"], sw["h"], sw["v3"], sw["L5"]) != (63, 126, 6144, 16128) or len(mem) != 63 or len(set(mem)) != 63:
        errors.append("T_direct witness parameters or count mismatch")
    elif any(len(a) != 4 or any(a.isdisjoint(b) for b in mem) for a in mem):
        errors.append("T_direct witness is not an intersecting 4-graph")
    else:
        uni = frozenset().union(*mem)
        sh5 = {a | {x} for a in mem for x in uni - a}
        if len(uni) != 10 or len(sh5) != 126:
            errors.append(f"T_direct witness shadow mismatch: {len(sh5)}")
    # 3-channel star bound for T_direct
    feas3 = [q for q in range(127) if 32 * kk_shadow(q, 4) - 16 * q < 6000 - 5472]
    qm3 = max(feas3)
    if (qm3, (6000 - 5472 - 1 + 16 * qm3) // 32) != (16, 24):
        errors.append("T_direct 3-channel star bound differs from (16, 24)")
    f10 = td["M_prime_10_2_F10"]
    if f10["outward_3dec_upper_bound"] != "76191.192" or f10["log2_N0_DLOG_1e6_bracket"] != ["76191.158264", "76191.191159"]:
        errors.append("F10 M'(10,2) bracket mismatch")
    # 4. F01 Vandermonde order + 16 | binom(64, j)
    vf = sb["vandermonde_order_f01"]
    if vf["a4_h5_order"] != 64 or vf["a4_h5_diff_step16_e5_mod16"] != [12, 0, 8, 0, 0] or vf["a4_h5_diff_step32_e5_mod16"] != [8, 0, 0, 0, 0]:
        errors.append("F01 Vandermonde order check mismatch")
    if any(math.comb(64, j) % 16 != 0 for j in range(1, 5)) or not vf["binom_64_1_to_4_divisible_by_16"]:
        errors.append("F01 binom(64, j) mod 16 check failed")
    # 5. F04 6-triple grouped vs individual loss + F12 K_8 min
    if 2016 * 6 + 468 * 27 - 120 * 56 != 18012 or 2016 * 6 + 496 * 27 - 120 * 56 != 18768:
        errors.append("F04 6-triple loss mismatch")
    k8_min = min(56 - (math.comb(8 - s, 3 - s) if s <= 3 else 0) - s for s in range(1, 9))
    if k8_min != 34:
        errors.append(f"F12 K_8 min e_8 {k8_min} != 34")
    # 6. Independent p=5 red-sum regression (18/18 checksums matched)
    p5 = sb["p5_red_sum_regression"]
    if p5["slice_count"] != 6 or p5["checksum_comparisons_total"] != 18 or p5["checksum_comparisons_matched"] != 18:
        errors.append("p=5 red-sum regression counts mismatch")
    for sl in p5["slices"]:
        if not sl["matches_frozen"]:
            errors.append(f"p=5 slice mismatch: {sl['pair']} {sl['modulus']} j={sl['level_j']}")
            continue
        pair = tuple(sl["pair"])
        if pair == (11, 4):
            rec = data["results_n11_k4.json"][sl["modulus"]]
            field = f"b{sl['level_j']}_red_ck"
        else:
            rec = data["results_n12_k6.json"][sl["modulus"]]
            field = "e_s_red_ck"
        ch5 = next(ch for ch in rec["channels"] if ch["p"] == 5)
        if ch5[field] != sl["checksums"]:
            errors.append(f"p=5 slice {pair} {sl['modulus']} j={sl['level_j']} differs from frozen channel checksum")


def check_digests(texts: dict[str, str], data: dict, data_dir: Path, views: dict, errors: list[str]) -> None:
    man = data["data_manifest_sha256.json"]
    app = texts.get(F_APP, "")
    man_path = data_dir / "data_manifest_sha256.json"
    man_sha = hashlib.sha256(man_path.read_bytes()).hexdigest()
    flat_app = app.replace("\\allowbreak ", "")
    if man_sha not in flat_app or tex_int(man_path.stat().st_size) not in app:
        errors.append("Appendix: manifest digest or size differs from data_manifest_sha256.json")
    t = parse_tables(texts).get("tab:artifact-sha256")
    if t is None or len(t["rows"]) != 13:
        errors.append("tab:artifact-sha256 missing or wrong row count")
        return
    entries = {}
    for sec in ("data_files", "rust_sources"):
        for v in man.get(sec, {}).values():
            entries[v["file"]] = v
    total = int(man.get("counts", {}).get("total_entries", -1))
    if f"records ${total}$ entries" not in app:
        errors.append("Appendix: manifest entry count differs")
    for row in t["rows"]:
        fm = re.fullmatch(r"\\nolinkurl\{([^}]+)\}", row[0])
        dm = re.fullmatch(r"\\texttt\{([0-9a-f]{32})\}\\newline\\texttt\{([0-9a-f]{32})\}", row[2])
        if not fm or not dm:
            errors.append(f"tab:artifact-sha256 malformed row {row}")
            continue
        name = fm.group(1)
        rel = ("data/" if name.endswith(".json") else "src/" if name.endswith(".rs") else "?/") + name
        digest = dm.group(1) + dm.group(2)
        ent = entries.get(rel)
        if ent is None:
            errors.append(f"tab:artifact-sha256: {rel} not in manifest")
            continue
        path = REPO_DIR / rel if data_dir == DATA_DIR else data_dir.parent / rel
        if int(strip_num(row[1])) != int(ent["bytes"]) or digest != ent["sha256"]:
            errors.append(f"tab:artifact-sha256: {rel} size or digest differs from the manifest")
        if path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest() != ent["sha256"]:
            errors.append(f"tab:artifact-sha256: {rel} on disk differs from the manifest")
    for key in ((11, 4), (12, 6), (12, 7)):
        v = views[key]
        rs = SRC_DIR / v["rs"]
        if not rs.is_file() or hashlib.sha256(rs.read_bytes()).hexdigest() != v["rust"]:
            errors.append(f"Rust source {v['rs']} digest differs from rust_source_sha256 in its certificate")
        if v["rust"] not in flat_app.replace("}\\newline\\texttt{", ""):
            errors.append(f"Appendix lacks rust_source_sha256 of {v['rs']}")


def check_firewall(texts: dict[str, str], errors: list[str]) -> None:
    vendor = _vendor_regex()
    hosts = _host_fragments()
    drive_re = _drive_path_regex()
    for rel, src in sorted(texts.items()):
        if "\r" in src:
            errors.append(f"CR byte detected in {rel}")
        low = src.lower()
        mv = vendor.search(src)
        if mv:
            errors.append(f"Forbidden vendor or model token in {rel}: {mv.group(0)!r}")
        for h in hosts:
            if h in low:
                errors.append(f"Host path fragment in {rel}")
        if drive_re.search(src):
            errors.append(f"Absolute drive path fragment in {rel}")
        if not rel.endswith(".tex"):
            continue
        if re.search(r"(?<![A-Za-z\\])D_(?:[nk]|\d+|\{(?:[nk]|\d+(?:\s*\+\s*\d+[a-z]?)?|n\s*-\s*1)\})(?!\s*\()", src):
            errors.append(f"Bare ratio without an explicit width argument in {rel}")
        if "20+41t" in src or "20 + 41t" in src:
            errors.append(f"Priority-guard regression (p=41 already proved in R20) in {rel}")
        if re.search(r"O_\{n,\s*k\}|O_\{\d+,\s*k\}", src):
            errors.append(f"Reversed clone index O_{{n,k}} in {rel}")
        if re.search(r"labell(?:ed|ing)|unlabell", src, re.I):
            errors.append(f"British spelling in {rel}")
        if rel not in (F_APP,) and rel.startswith(SEC):
            for word in ("repository", "ledger", "verification script", ".json", ".py", ".rs", "\\texttt{src"):
                if word in low:
                    errors.append(f"Artifact term {word!r} in mathematical section {rel}")


def verify_all(
    texts: dict[str, str],
    manifest: dict[str, Any],
    data_dir: Path = DATA_DIR,
    data_override: dict[str, Any] | None = None,
) -> list[str]:
    errors: list[str] = []
    for req in manifest["required_files"]:
        if req not in texts:
            errors.append(f"Missing required file {req}")
    # 1. Positional token sequences per file
    for rel, seq in manifest["token_sequences"].items():
        got = token_sequence(texts.get(rel, ""))
        if got != seq:
            sm = difflib.SequenceMatcher(a=seq, b=got)
            op = next((o for o in sm.get_opcodes() if o[0] != "equal"), None)
            errors.append(f"token sequence of {rel} changed near position {op[1] if op else '?'}: {op}")
    # 2. Literal bindings (quantifiers, hypotheses, DOIs)
    for item in manifest["literal_bindings"]:
        src = texts.get(item["file"], "")
        cnt = src.count(item["literal"])
        if cnt != item.get("count", 1):
            errors.append(f"{item['id']}: literal occurs {cnt} times in {item['file']}, expected {item.get('count', 1)}")
    # 3. Verbatim inequalities and forbidden flips
    for ineq in manifest["critical_inequalities"]:
        src = texts.get(ineq["file"], "")
        if ineq["literal"] not in src:
            errors.append(f"{ineq['id']}: missing inequality {ineq['literal']!r}")
        for bad in ineq["forbidden"]:
            if bad in src:
                errors.append(f"{ineq['id']}: forbidden form {bad!r} present")
    # 4. Tables: registry, captions, headers, cells
    try:
        tables = parse_tables(texts)
    except AssertionError as exc:
        errors.append(str(exc))
        tables = {}
    declared = {t["id"] for t in manifest["tables"]}
    if set(tables) != declared:
        errors.append(f"Table registry mismatch: parsed {sorted(tables)} vs manifest {sorted(declared)}")
    for spec in manifest["tables"]:
        pt = tables.get(spec["id"])
        if pt is None:
            continue
        if pt["file"] != spec["file"]:
            errors.append(f"{spec['id']}: moved to {pt['file']}")
        for frag in spec["caption_contains"]:
            if frag not in pt["caption"]:
                errors.append(f"{spec['id']}: caption lacks {frag!r}")
        if pt["header_rows"] != spec["header_rows"]:
            errors.append(f"{spec['id']}: header changed {pt['header_rows']!r}")
        if pt["rows"] != spec["rows"]:
            errors.append(f"{spec['id']}: rows or cells changed")
    # 5. Firewall and hygiene
    check_firewall(texts, errors)
    # 6. Derived checks against certificates and independent recomputation
    try:
        data = data_override if data_override is not None else load_data(data_dir)
    except (FileNotFoundError, json.JSONDecodeError) as exc:
        errors.append(f"Data load failure: {exc}")
        return errors
    try:
        views = _cert_views(data)
        check_moduli(texts, views, errors)
        check_valuations(texts, tables, data, views, errors)
        check_n12_sector_bounds(texts, views, errors)
        check_asymmetric_tail_regression(texts, errors)
        check_a_k9_floors(texts, data, errors)
        check_red_and_orbit_counts(texts, data, views, errors)
        check_blueprint(texts, data, errors)
        check_margins(tables, views, data, errors)
        check_brackets(tables, views, data, errors)
        check_frontier(tables, errors)
        check_n12_k2(texts, tables, data, errors)
        check_p17(texts, tables, data, errors)
        check_feasibility(tables, data, errors)
        check_n10_moduli(texts, tables, data, errors)
        check_sharp_bounds(texts, data, errors)
        check_digests(texts, data, data_dir, views, errors)
    except (KeyError, IndexError, TypeError, ValueError, AttributeError) as exc:
        errors.append(f"Derived check aborted: {type(exc).__name__}: {exc}")
    # 7. Bibliography digest and appendix mutation count
    bib_sha = hashlib.sha256(texts.get(F_BIB, "").encode("utf-8")).hexdigest()
    if bib_sha != manifest.get("bib_sha256"):
        errors.append(f"references.bib SHA-256 changed: {bib_sha}")
    m = re.search(r"the \$(\d+)\$-mutation positional and certificate gate", texts.get(F_APP, ""))
    if not m or int(m.group(1)) != manifest["mutation_count"]:
        errors.append("Appendix mutation count differs from the manifest")
    return errors


def load_texts() -> dict[str, str]:
    texts: dict[str, str] = {}
    for p in sorted(PAPER_DIR.rglob("*.tex")):
        texts[p.relative_to(PAPER_DIR).as_posix()] = p.read_bytes().decode("utf-8")
    texts[F_BIB] = (PAPER_DIR / F_BIB).read_bytes().decode("utf-8")
    for name in ("build_paper.py", "verify_paper_numbers.py"):
        texts[name] = (PAPER_DIR / name).read_bytes().decode("utf-8")
    return texts


# ---------------------------------------------------------------------------
# Mutation suite
# ---------------------------------------------------------------------------

TEXT_MUTATIONS: list[tuple[str, str, str, str]] = [
    ("margins-cell-swap", F_CLOS, "$81{,}670$ / $77{,}398$", "$77{,}398$ / $81{,}670$"),
    ("margins-row-swap", F_CLOS,
     "$(12, 8)$ & $176{,}119{,}050$", "$(12, 9)$ & $176{,}119{,}050$"),
    ("margins-header-swap", F_CLOS, "$q$-side margin (bits) & Tail margin (bits)",
     "Tail margin (bits) & $q$-side margin (bits)"),
    ("unit-change", F_CLOS, "$q_{\\max,\\mathrm{loose}}$ (bits) & $\\mu_q$", "$q_{\\max,\\mathrm{loose}}$ (digits) & $\\mu_q$"),
    ("bracket-shift", F_CLOS, "$(0.9373, 0.9374)$", "$(0.9374, 0.9375)$"),
    ("distance-weaken", F_CLOS, "$(0.0041, 0.0042)$ & $> 2^{-8}$", "$(0.0041, 0.0042)$ & $> 2^{-7}$"),
    ("checksum-swap", F_CLOS, "$355472420$ & $342914800$", "$342914800$ & $355472420$"),
    ("bracket-modulus-swap", F_CLOS, "$(11, 4)$ & $T_2$ & $(0.5080", "$(11, 4)$ & $T_1$ & $(0.5080"),
    ("signed-sum-flip", F_CRIT, "c^d q_{\\max} + c^{d-1} |S_{\\mathrm{small}}| < 2^{-1000}\\,T.",
     "c^d q_{\\max} + c^{d-1} |S_{\\mathrm{small}}| > 2^{-1000}\\,T."),
    ("signed-sum-to-separate", F_INTRO, "$c^d q_{\\max} + c^{d-1}|S_{\\mathrm{small}}| < 2^{-1000}\\,T$",
     "$c^d q_{\\max} < 2^{-1000}\\,T$"),
    ("threshold-1001-to-1000", F_CRIT, "\\lambda - \\mu_q \\ge 1{,}001$", "\\lambda - \\mu_q \\ge 1{,}000$"),
    ("degree-hypothesis", F_CRIT, "Let $T$ be a positive integer with $T \\mid B^d$.",
     "Let $T$ be a positive integer with $T \\mid B^{d+1}$."),
    ("n11-quantifier-widen", F_CLOS, "Consequently $D_{11}(k) \\notin \\mathbb{Z}$ for every $k \\ge 4$.",
     "Consequently $D_{11}(k) \\notin \\mathbb{Z}$ for every $k \\ge 3$."),
    ("n12-quantifier-widen", F_CLOS, "Consequently $D_{12}(k) \\notin \\mathbb{Z}$ for every $k \\ge 6$.",
     "Consequently $D_{12}(k) \\notin \\mathbb{Z}$ for every $k \\ge 5$."),
    ("n12-width-set", F_CLOS, "For every $k \\in \\{6, 7, 8, 9, 10\\}$", "For every $k \\in \\{5, 6, 7, 8, 9, 10\\}$"),
    ("p17-width-set", F_P17, "Let $k \\in \\{2, 3\\}$ and $t \\ge 1$", "Let $k \\in \\{2, 3, 4\\}$ and $t \\ge 1$"),
    ("p17-vanishing", F_P17, "$w_m \\equiv 0 \\pmod{17}$ for every $m \\ge 6$", "$w_m \\equiv 0 \\pmod{17}$ for every $m \\ge 5$"),
    ("p17-density", F_ABS, "density $16/289$", "density $17/289$"),
    ("p17-alpha-entry", F_P17, "\\alpha_2 &= (2, 4, 6, 14)", "\\alpha_2 &= (2, 4, 6, 13)"),
    ("p17-table-slope", F_P17, "$15$ & $6$ & $4$ & $4$ & $10$", "$15$ & $7$ & $4$ & $4$ & $10$"),
    ("p17-progression", F_P17, "$D_{25 + 1156j}(2) \\notin \\mathbb{Z}$", "$D_{25 + 1157j}(2) \\notin \\mathbb{Z}$"),
    ("orbit-count", F_P17, "Exactly $48$ orbits", "Exactly $47$ orbits"),
    ("valuation-cell", F_CLOS, "$54{,}560$ & $8{,}128$", "$54{,}561$ & $8{,}128$"),
    ("surplus-swap", F_CLOS, "$(61{,}124;\\, 31{,}820;\\, 40)$", "$(61{,}124;\\, 40;\\, 31{,}820)$"),
    ("local-degree", F_CLOS, "$(d_3, d_5, d_7) = (2, 4, 2)$", "$(d_3, d_5, d_7) = (2, 3, 2)$"),
    ("modulus-exponent", F_CLOS, "11^{13450000}", "11^{13450001}"),
    ("sector-surplus", F_CLOS, "with smallest surplus $260$ valuation units", "with smallest surplus $206$ valuation units"),
    ("n12-surplus-unit-revert", F_CLOS, "with smallest surplus $260$ valuation units", "with smallest surplus $260$ bits"),
    ("n12-surplus-271-corrupt", F_CLOS, "rising to $271$ valuation units", "rising to $260$ valuation units"),
    ("red-class-count", F_CLOS, "retains $52$ red classes at level $1$", "retains $46$ red classes at level $1$"),
    ("subcase-revert", F_CLOS, "corrected enumeration of $1{,}254$ subcases", "corrected enumeration of $1{,}059$ subcases"),
    ("frontier-count", F_INTRO, "Open pairs & $16$ & $7$ closed & $9$", "Open pairs & $16$ & $7$ closed & $10$"),
    ("feasibility-cell", F_FEAS, "$-2{,}182{,}148$ & Thm.", "$-2{,}182{,}149$ & Thm."),
    ("feasibility-status", F_FEAS, "$+5{,}089{,}449$ & Thm.~\\ref{thm:n12-k6-k10}", "$+5{,}089{,}449$ & open"),
    ("d12-k2-feas-open", F_FEAS, "$-8{,}256{,}085$ & Thm.~\\ref{thm:n12-k2}", "$-8{,}256{,}085$ & open"),
    ("n10-margin-roundup", F_STRUCT, "$407{,}092.151$ & $4.71$", "$407{,}092.151$ & $4.72$"),
    ("n10-cutoff", F_STRUCT, "$4.71$ & $15{,}966$", "$4.71$ & $15{,}967$"),
    ("t-direct-margin-roundup", F_STRUCT, "$407{,}088.878$ & $1.44$", "$407{,}088.878$ & $1.45$"),
    ("t-direct-cutoff", F_STRUCT, "$1.44$ & $16{,}164$", "$1.44$ & $16{,}165$"),
    ("t-direct-kk-max", F_STRUCT, "= 120 < 152", "= 152 < 152"),
    ("n10-qmax-rounddown", F_STRUCT, "q_{\\max,\\mathrm{tight}}(10,2) \\le 2^{407087.435}$. The modulus",
     "q_{\\max,\\mathrm{tight}}(10,2) \\le 2^{407087.434}$. The modulus"),
    ("obstruction-8", F_STRUCT, "if and only if $i \\ge 8$.", "if and only if $i \\ge 7$."),
    ("obstruction-10", F_STRUCT, "if and only if $i \\ge 10$.", "if and only if $i \\ge 9$."),
    ("f01-vandermonde-order", F_STRUCT, "$N = 2^{a + \\lfloor \\log_2(h - 1) \\rfloor}$", "$N = 2^a$"),
    ("f01-a4-h5-order", F_STRUCT, "the order is $N = 64$", "the order is $N = 16$"),
    ("f01-p17-binom64", F_P17, "$16 \\mid \\binom{64}{j}$", "$16 \\mid \\binom{16}{j}$"),
    ("f02-bj-sclass", F_CLOS, "the product $B^j S_{\\mathrm{class}}$ vanishes modulo $T_2$", "they vanish modulo $T_2$"),
    ("f03-n11-m20", F_CLOS, "one-sided with $m \\ge 20$", "one-sided with $m \\ge 21$"),
    ("f04-grouped-vs-indiv", F_STRUCT, "has $5$-adic loss $18{,}768$", "has $5$-adic loss $18{,}012$"),
    ("f04-grouped-id", F_STRUCT, "L_5 - \\frac{15}{2}\\,V = 1536\\,r + 256\\,u + 32\\,f.",
     "L_5 - \\frac{15}{2}\\,V = 1536\\,r + 256\\,u - 32\\,f."),
    ("f09-p5-undef", F_P17, "recorded as undefined", "recorded as valid"),
    ("f10-mprime-inward", F_STRUCT, "\\in [76{,}191.158,\\; 76{,}191.192]", "\\in [76{,}191.158,\\; 76{,}191.191]"),
    ("f12-k8-min-34", F_FEAS, "e_8 \\ge N_3 - s \\ge 34 > 33", "e_8 \\ge N_3 \\ge 35 > 33"),
    ("f12-cap-2logB", F_FEAS, "the bit capacity $2 \\log_2 B$", "the bit capacity $2 \\log_2 M'(n,k)$"),
    ("deg-indep-R", F_CRIT, "R \\equiv S_{\\mathrm{big}} - B\\,(M')^{-1} Z \\pmod{T},",
     "R \\equiv S_{\\mathrm{big}} + B\\,(M')^{-1} Z \\pmod{T},"),
    ("deg-indep-ex", F_CRIT, "$R \\equiv 35 - 9 \\cdot 8 \\cdot 8 \\equiv 26 \\pmod{81}$",
     "$R \\equiv 35 - 9 \\cdot 8 \\cdot 8 \\equiv 24 \\pmod{81}$"),
    ("d12-k2-delta", F_CLOS, "$\\Delta(12,2) \\equiv 10 \\pmod{11}$", "$\\Delta(12,2) \\equiv 0 \\pmod{11}$"),
    ("d12-k2-subtotals", F_CLOS, "$(3, 0, 8, 4, 3, 5, 2, 10, 8, 7, 7, 5, 7) \\pmod{11}$",
     "$(3, 1, 8, 4, 3, 5, 2, 10, 8, 7, 7, 5, 7) \\pmod{11}$"),
    ("star-case", F_STRUCT, "(2, 8, 6615)", "(2, 8, 6614)"),
    ("doi-r21", F_APP, "10.5281/zenodo.25284190", "10.5281/zenodo.25284191"),
    ("doi-bib", F_BIB, "doi          = {10.5281/zenodo.25284190}", "doi          = {10.5281/zenodo.25221840}"),
    ("sha-data", F_APP, "894e92d7501c20fed74918fbc12ca509", "894e92d7501c20fed74918fbc12ca508"),
    ("sha-rust", F_APP, "db8951f1eab19a0344e078ab7ce3b940", "db8951f1eab19a0344e078ab7ce3b941"),
    ("clone-index-reversal", F_INTRO, "corresponds to the clone $O_{k,n}$", "corresponds to the clone $O_{n,k}$"),
    ("british-spelling", F_INTRO, "Five counting quantities", "Five labelled counting quantities"),
    ("artifact-leak", F_CLOS, "The $127$ classes partition", "The $127$ classes of results_n11_k4.json partition"),
    ("artifact-term-caps", F_CLOS, "The $127$ classes partition", "The Repository $127$ classes partition"),
    (
        "asymmetric-tail-unscaled",
        F_CRIT,
        "[(c^d - c^{d-1}\\sigma_+)/T,\\; (c^d q_{\\max} - c^{d-1}\\sigma_-)/T]",
        "[c^d - c^{d-1}\\sigma_+,\\; c^d q_{\\max} - c^{d-1}\\sigma_-]",
    ),
    ("rtrunc-sum-sign-flip", F_CRIT, "c^{d-1} S_{\\mathrm{big}} + \\sum_{j=1}^{d-1}", "c^{d-1} S_{\\mathrm{big}} - \\sum_{j=1}^{d-1}"),
    ("rtrunc-tail-sign-flip", F_CRIT, "c^d q - c^{d-1} S_{\\mathrm{small}} \\pmod{T}", "c^d q + c^{d-1} S_{\\mathrm{small}} \\pmod{T}"),
    ("v3-model-sign-flip", F_STRUCT, "6144 - 32\\,i + 16\\,\\mathrm{one}_5", "6144 + 32\\,i - 16\\,\\mathrm{one}_5"),
    ("p17-decomp-sign-flip", F_P17, "\\alpha_k(t) + 48\\,t\\,w_5", "\\alpha_k(t) - 48\\,t\\,w_5"),
    ("n12-sided-sign-flip", F_CLOS, "$(8 - E)\\,S = (64 - E^2)\\,q$", "$(8 + E)\\,S = (64 + E^2)\\,q$"),
    ("gcd-cb-rel-flip", F_CRIT, "$\\gcd(c, B) = 1$", "$\\gcd(c, B) \\ne 1$"),
    (
        "doi-role-swap",
        F_APP,
        "version DOI \\nolinkurl{10.5281/zenodo.25284190}, concept DOI \\mbox{\\nolinkurl{10.5281/zenodo.25221839}}",
        "concept DOI \\nolinkurl{10.5281/zenodo.25284190}, version DOI \\mbox{\\nolinkurl{10.5281/zenodo.25221839}}",
    ),
    ("blueprint-status-flip", F_FEAS, "so the blueprint is not a certificate.", "so the blueprint is a certificate."),
    ("blueprint-residues-flip", F_FEAS, "No residues have been computed", "All residues have been computed"),
    ("thm4c-nonstar-flip", F_STRUCT, "Every non-star family in the sector", "Every star family in the sector"),
    ("thm4c-nonzero-flip", F_STRUCT, "Every generator family whose grouped contribution is nonzero modulo $T_{\\mathrm{new}}$",
     "Every generator family whose grouped contribution is zero modulo $T_{\\mathrm{new}}$"),
    ("abs-subset-flip", F_ABS, "form successive proper subsets of those", "form successive proper supersets of those"),
    ("abs-thm4b-scope-drop", F_ABS, "$T = 3^{e_3} t_5^{e_t} > Q$", "$T = 3^{e_3} t_5^{e_t}$"),
    ("tab4-diagnostic-flip", F_CLOS, "diagnostic residue $q_{0,\\mathrm{trunc}}$", "exact residue $q_0$"),
    ("bib-title-word-flip", F_BIB, "intersecting uniform family", "disjoint uniform family"),
    ("paper-tex-linespread", F_ROOT, "\\linespread{1.05}", "\\linespread{0.85}"),
    ("a49-false-exact-floor", F_CRIT, "(exact floor $1{,}407{,}867$)", "(exact floor $1{,}407{,}865$)"),
    ("a69-false-exact-floor", F_CRIT, "(exact floor $1{,}870{,}942$)", "(exact floor $1{,}870{,}939$)"),
    ("thm5-inv-flip", F_STRUCT, "$S(W) \\subseteq W$", "$S(W) \\not\\subseteq W$"),
    ("manifest-sha-corrupt", F_APP, "b85d1a42b2a56574", "b85d1a42b2a56575"),
    ("f08-rust-attribution", F_APP, "lines $3580$--$3589$", "lines $3580$--$3588$"),
]


def _dynamic_mutations() -> list[tuple[str, str, str, str]]:
    """Construct hygiene mutations from split literals so no restricted token appears verbatim here."""
    bs = "\\"
    return [
        ("vendor-token", F_FEAS, "Large language models", "Large language models such as " + "c" + "laude"),
        ("vendor-concat", F_FEAS, "Large language models", "Large language models (" + "my" + "cla" + "ude)"),
        ("vendor-ver-q", F_FEAS, "Large language models", "Large language models (" + "Q" + "wen" + "3)"),
        ("vendor-ver-g", F_FEAS, "Large language models", "Large language models (" + "g" + "pt" + "6)"),
        ("host-fwd-slash", F_FEAS, "Large language models", "See " + "d" + ":" + "/etc/notes"),
        ("host-other-drive", F_FEAS, "Large language models", "See " + "Z" + ":" + bs + "scratch"),
        ("bare-dn-unbraced", F_INTRO, "and the ratio $D_n(k)$. Five", "and the ratio $D_" + "n$. Five"),
        ("bare-dn-braced", F_CLOS, "$D_{11}(4) \\notin \\mathbb{Z}$", "$D_" + "{11} \\notin \\mathbb{Z}$"),
        ("priority-p41-guard", F_INTRO, "and the ratio $D_n(k)$. Five", "and $D_{20" + "+41t}(1)$. Five"),
        ("crlf-byte", F_INTRO, "\n", "\r\n"),
    ]


def _mutate_f07_touch_only(d: dict[str, Any]) -> None:
    rec = d["results_n12_k6.json"]["T_star"]
    exps = {int(p): int(e) for p, e in d["results_n12_k6.json"]["t_star_exponents"].items()}
    m_ck = CK_MODS[0]
    t_ck = 1
    for p_c, e_c in exps.items():
        t_ck = (t_ck * pow(p_c, e_c, m_ck)) % m_ck
    k_t = ((64 * rec["q0_trunc_mod_1e9p7"] - rec["r_mod_1e9p7"]) * pow(t_ck, -1, m_ck)) % m_ck
    scale = 1 << 1024
    hi_q = int(rec["frac_q0_hi_hex"], 16)
    lo_r_new = 64 * hi_q - k_t * scale
    rec["frac_r_lo_hex"] = format(lo_r_new, "x")
    rec["frac_r_hi_hex"] = format(lo_r_new + 5, "x")


def _mutate_f06_sub(d: dict[str, Any]) -> None:
    rc = d["results_n12_k6.json"]["gate1a"]["red_classes"]
    rc[rc.index([11, 0])] = [7, 6]


def _build_data_mutations() -> list[tuple[str, Any]]:
    return [
        ("json-margin", lambda d: d["results_n12_k6.json"]["gate1a"].__setitem__("s_small_upper_bits", 177180256)),
        ("json-bracket", lambda d: d["results_n11_k4.json"]["T1"].__setitem__(
            "frac_r_lo_hex", format(int(d["results_n11_k4.json"]["T1"]["frac_r_lo_hex"], 16) + (1 << 1010), "x"))),
        ("json-rust-digest", lambda d: d["results_n12_k7_to_k10.json"].__setitem__("rust_source_sha256", "0" * 64)),
        ("json-p17-alpha", lambda d: d["results_p17_exceptional_orbits.json"]["part3_alpha"]["3"]["alpha_one_period"]
         .__setitem__(5, 10)),
        ("json-feasibility", lambda d: d["results_frontier_audit_and_theorems.json"]["feasibility_matrix"][5]
         .__setitem__("q_max_loose_ub", 16260799)),
        ("json-blueprint-margin", lambda d: d["results_frontier_v2_sharpenings.json"]["n12_k5_blueprint"]
         .__setitem__("q_side_margin_lower_modulus_bits", 999999)),
        ("json-red-b1-count", lambda d: d["results_n11_k4.json"]["gate1a"].__setitem__("red_b1_count", 46)),
        ("json-n10-log2-reporting", lambda d: d["results_frontier_v2_sharpenings.json"]["n10_k2"]
         ["moduli_vs_common_exact_q_max"]["seatA_new_3pow5712_5pow171426"].__setitem__("log2_reporting", "407099.00000")),
        ("json-witness-empty", lambda d: d["results_frontier_v2_sharpenings.json"]["n10_k2"]["C3_new_modulus"]
         ["family_level_dominance_all_r2_sectors"]["strictness_witness"].__setitem__("members", [])),
        ("json-f06-red-sub", _mutate_f06_sub),
        ("json-f06-red-dup", lambda d: d["results_n12_k6.json"]["gate1a"]["red_classes"].__setitem__(-1, [7, 0])),
        ("json-f07-zero-width-r", lambda d: d["results_n12_k6.json"]["T_star"].__setitem__(
            "frac_r_hi_hex", d["results_n12_k6.json"]["T_star"]["frac_r_lo_hex"])),
        ("json-f07-zero-width-q0", lambda d: d["results_n12_k6.json"]["T_star"].__setitem__(
            "frac_q0_hi_hex", d["results_n12_k6.json"]["T_star"]["frac_q0_lo_hex"])),
        ("json-f07-wrong-width-r", lambda d: d["results_n12_k6.json"]["T_star"].__setitem__(
            "frac_r_hi_hex", format(int(d["results_n12_k6.json"]["T_star"]["frac_r_lo_hex"], 16) + 4, "x"))),
        ("json-f07-global-ck-plus-mod", lambda d: d["results_n12_k6.json"]["T_star"].__setitem__(
            "r_mod_2p61m1", d["results_n12_k6.json"]["T_star"]["r_mod_2p61m1"] + CK_MODS[1])),
        ("json-f07-chan-ck-plus-mod", lambda d: d["results_n12_k6.json"]["T_star"]["channels"][0]["r_ck"].__setitem__(
            2, d["results_n12_k6.json"]["T_star"]["channels"][0]["r_ck"][2] + CK_MODS[2])),
        ("json-f07-chan-ck-neg", lambda d: d["results_n12_k6.json"]["T_star"]["channels"][0]["r_ck"].__setitem__(
            2, d["results_n12_k6.json"]["T_star"]["channels"][0]["r_ck"][2] - CK_MODS[2])),
        ("json-f07-strict-intersect-touch", _mutate_f07_touch_only),
        ("json-d12-k2-delta", lambda d: d["results_n12_k2_mod11.json"]["conclusion"].__setitem__("delta_mod_11", 0)),
        ("json-d12-k2-method-b", lambda d: d["results_n12_k2_mod11.json"]["method_b_centered_orbit_cancellation"]
         ["residue_mod_11_by_avoiding_inf_size"].__setitem__("1", 1)),
        ("json-tdirect-witness-empty", lambda d: d["results_r25_sharp_bounds.json"]["n10_k2_t_direct_and_f10"]
         ["strictness_witness"].__setitem__("members", [])),
        ("json-p5-regression-mismatch", lambda d: d["results_r25_sharp_bounds.json"]["p5_red_sum_regression"]
         ["slices"][0]["checksums"].__setitem__(0, 0)),
    ]


def run_mutation_suite(texts: dict[str, str], manifest: dict[str, Any]) -> int:
    count = 0
    for kind, rel, old, new in TEXT_MUTATIONS + _dynamic_mutations():
        if texts[rel].count(old) < 1:
            raise RuntimeError(f"Mutation setup error ({kind}): target not found in {rel}")
        mutated = dict(texts)
        mutated[rel] = texts[rel].replace(old, new, 1)
        errs = verify_all(mutated, manifest)
        if not errs:
            raise AssertionError(f"Mutation {kind!r} was NOT rejected")
        print(f"  [MUTATION REJECTED] {kind}: {errs[0][:150]}")
        count += 1
    base = load_data(DATA_DIR)
    for kind, fn in _build_data_mutations():
        mutated_data = copy.deepcopy(base)
        fn(mutated_data)
        errs = verify_all(texts, manifest, data_override=mutated_data)
        if not errs:
            raise AssertionError(f"Data mutation {kind!r} was NOT rejected")
        print(f"  [MUTATION REJECTED] {kind}: {errs[0][:150]}")
        count += 1
    with tempfile.TemporaryDirectory(prefix="r25_empty_data_") as empty:
        if not verify_all(texts, manifest, data_dir=Path(empty)):
            raise AssertionError("missing-data-dir was NOT rejected")
        print("  [MUTATION REJECTED] missing-data-dir")
        count += 1
    with tempfile.TemporaryDirectory(prefix="r25_one_missing_") as tmp:
        tmp_data = Path(tmp) / "data"
        shutil.copytree(DATA_DIR, tmp_data)
        (tmp_data / "results_n12_k6.json").unlink()
        if not verify_all(texts, manifest, data_dir=tmp_data):
            raise AssertionError("missing-single-json was NOT rejected")
        print("  [MUTATION REJECTED] missing-single-json")
        count += 1
    return count


# ---------------------------------------------------------------------------
# Manifest maintenance and entry point
# ---------------------------------------------------------------------------


def _dump(obj: Any, indent: int = 0, key: str | None = None) -> str:
    pad, inner = "  " * indent, "  " * (indent + 1)
    if isinstance(obj, dict):
        items = [f"{inner}{json.dumps(k)}: {_dump(v, indent + 1, k)}" for k, v in obj.items()]
        return "{\n" + ",\n".join(items) + "\n" + pad + "}"
    if isinstance(obj, list):
        if all(not isinstance(x, (dict, list)) for x in obj) and key not in ("required_files",):
            return "[" + ", ".join(json.dumps(x) for x in obj) + "]"
        items = [inner + _dump(x, indent + 1, key) for x in obj]
        return "[\n" + ",\n".join(items) + "\n" + pad + "]"
    return json.dumps(obj)


def write_manifest(texts: dict[str, str]) -> int:
    old_txt = MANIFEST_PATH.read_text(encoding="utf-8")
    new = json.loads(old_txt)
    new["token_sequences"] = {rel: token_sequence(texts[rel]) for rel in sorted(new["token_sequences"])}
    tables = parse_tables(texts)
    for spec in new["tables"]:
        pt = tables[spec["id"]]
        spec["header_rows"], spec["rows"] = pt["header_rows"], pt["rows"]
    new["bib_sha256"] = hashlib.sha256(texts[F_BIB].encode("utf-8")).hexdigest()
    new["mutation_count"] = len(TEXT_MUTATIONS) + len(_dynamic_mutations()) + len(_build_data_mutations()) + 2
    new_txt = _dump(new) + "\n"
    diff = list(difflib.unified_diff(old_txt.splitlines(), new_txt.splitlines(), "old", "new", lineterm=""))
    print("\n".join(diff[:200]) if diff else "[INFO] number_manifest.json unchanged")
    tmp = MANIFEST_PATH.with_suffix(".json.part")
    tmp.write_bytes(new_txt.encode("utf-8"))
    tmp.replace(MANIFEST_PATH)
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify positional numbers, tables, and derived values.")
    parser.add_argument("--mutation-test", action="store_true", help="Run the in-memory mutation suite.")
    parser.add_argument("--write-manifest", action="store_true", help="Re-freeze token sequences and table cells.")
    args = parser.parse_args()
    texts = load_texts()
    if args.write_manifest:
        write_manifest(texts)
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    errs = verify_all(texts, manifest)
    if errs:
        for e in errs:
            print(f"[FAIL] {e}", file=sys.stderr)
        return 1
    n_tok = sum(len(v) for v in manifest["token_sequences"].values())
    print(
        f"[PASS] {n_tok} positional tokens in {len(manifest['token_sequences'])} files, "
        f"{len(manifest['literal_bindings'])} literal bindings, {len(manifest['critical_inequalities'])} inequalities, "
        f"{len(manifest['tables'])} tables, derived certificate checks."
    )
    if args.mutation_test:
        n_mut = run_mutation_suite(texts, manifest)
        if n_mut != manifest["mutation_count"]:
            print(f"[FAIL] ran {n_mut} mutations, manifest declares {manifest['mutation_count']}", file=sys.stderr)
            return 1
        print(f"[PASS] All {n_mut} adversarial mutations rejected.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
