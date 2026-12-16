#!/usr/bin/env python3
"""Standalone pure-stdlib verification gate for CAR-O03 Companion Release 25 (v1.0.0).

ZERO imports from src/. Pure Python stdlib only.
All mandatory invariants run through _require() so they remain enforced under python -O.

Enforces:
- Gate 0: Hygiene & Firewalls — zero caches/binaries, LF-only (0 CR), stdlib-only AST audit,
  unconditional 0 <= m <= 8 guards, zero 3**256 materialization, Rust zero-crate + m <= 8 check,
  zero-exemption AI vendor/model token scan (split-literal fragments, 0 exempted files),
  generic host-path guards, optional external --denylist-file scan, Homonym Firewall, and
  fail-closed pdftotext + pdfinfo metadata scan of paper/paper.pdf (mandatory when --require-pdf).
- Gate 1: SHA-256 manifest covering all 10 JSONs, 3 Rust sources, and 10 Python scripts, plus
  exact embedded rust_source_sha256 bindings inside the 3 frozen proof certificates.
- Gate 2: Independent Gate 1a (D_LOG = 100k & 150k), explicit-complement S_small tail
  (no (2, 11) drop), exact 14-member red set + (H2) annihilation on every excluded class at
  every k in {6..11}, exact {3, 5, 7, 11, 13} channels, canonical checksum ranges 0 <= ck < m,
  exact dyadic 1024-bit grid width h - l = s with strict interval intersection, endpoint bindings,
  64 * frac_q0 = k_T + frac_r consistency, and Theorem 1 signed-sum guards for D_{12}(6..10) plus
  cross-version consistency D_{12}(11) replay.
- Gate 3: Independent Gate 1a (D_LOG = 100k & 150k), explicit-complement S_small tail,
  exact {3, 5, 7} channels, canonical checksum ranges, exact dyadic 1024-bit grid width h - l = s
  with strict interval intersection, endpoint bindings, 22^4 * frac_q0 = k_T + frac_r consistency,
  and Theorem 1 signed-sum guards for D_{11}(4).
- Gate 4: Structural theorems, degree-4 identity, t_5 coprimality, 19-pair feasibility matrix,
  and brute-force n = 11 K_5 star check at r = 0, 5.
- Gate 5: Combinatorial cross-checks — unpruned literal [12] ground-set K_7 duality replay
  (s in {1..5}), labeled mass 2,350,602 + 1 vs 2,097,741 + 1, exact non-cancellation gaps,
  Rust self-test attribution for full unpruned K_7 shared-poly equality (n12_k6_ntt.rs:3580-3589),
  and Release 21 read-only audit artifact checks.
- Gate 6: C2 / C3 (3^5712 * 5^171426) / C4 ((12, 5) roadmap-only blueprint), Theorem 1
  signed-tail counterexample, Theorem 5' Subgroup Completeness + live ring checks, folded
  channel sizes (7^725764, 3^3154174), and dyadic distance bounds.
- Gate 7: Independent first-principles replay of Theorem 6 (p = 17 exceptional cyclic orbits,
  364 orbits, 48 self-intersecting, 0 cross-intersecting, 0 compatible j-subsets for j in 1..4,
  224-term P_8 over full periods 68 and 544, density 16/289 for k in {2, 3}).
- Gate 8: Root metadata (README.md, CITATION.cff, .zenodo.json, LICENSE, LICENSE-text,
  .gitignore) including exact (identifier, relation, resource_type, scheme) 4-tuple check
  on .zenodo.json related_identifiers.
- Gate 9: Live verification of results_n12_k2_mod11.json (D_{12}(2) not in Z) and
  results_r25_sharp_bounds.json (degree-independent criterion, sharp (10, 1) 8/10 thresholds,
  (10, 2) T_direct = 3^6000 * 5^171228 + witness, 18/18 p = 5 red-sum checksum bindings,
  Vandermonde orders F01, M'(10, 2) log2 F10), plus python -O rejection and samefile CLI guards
  across all 10 src/*.py scripts.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import itertools
import json
import math
import os
import random
import re
import shutil
import subprocess
import sys
import time
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = ROOT / "src"
DATA_DIR = ROOT / "data"
VERIF_DIR = ROOT / "verification"
PAPER_DIR = ROOT / "paper"

MOD_1E9P7 = 1_000_000_007
CK_MODS = (1_000_000_007, (1 << 61) - 1, 998_244_353)
CK_KEYS = ("mod_1e9p7", "mod_2p61m1", "mod_998")
SCALE_1024 = 1 << 1024
GUARD_1024 = 1 << 24
MAX_BRACKET_WIDTH = 16

EXPECTED_RUST_SHAS = {
    "n11_k4_ntt.rs": "e814ad5621a5c83615c1e49b713155b7a4067553460a7d89a2fefee9a60363c1",
    "n12_k6_ntt.rs": "5c7a0104f8a70ab220529516d6fe5112bb04456c03f544551e548fae77a0746a",
    "n12_k7_to_k10_ntt.rs": "b75a11ab863481e0f1bd59b95fc2a6e9db8951f1eab19a0344e078ab7ce3b940",
}

EXPECTED_RUST_FILES = tuple(sorted(EXPECTED_RUST_SHAS))

EXPECTED_PY_FILES = (
    "audit_frontier_and_theorems.py",
    "prove_n11_k4.py",
    "prove_n12_k6.py",
    "prove_n12_k7_to_k10.py",
    "verify_combinatorial_crosschecks.py",
    "verify_frontier_v2_sharpenings.py",
    "verify_n12_k2_mod11.py",
    "verify_p17_exceptional_orbits.py",
    "verify_parity_adjudication.py",
    "verify_r25_sharp_bounds.py",
)

EXPECTED_SRC_FILES = tuple(sorted(EXPECTED_RUST_FILES + EXPECTED_PY_FILES))

EXPECTED_DATA_FILES = (
    "results_combinatorial_crosschecks.json",
    "results_frontier_audit_and_theorems.json",
    "results_frontier_v2_sharpenings.json",
    "results_n11_k4.json",
    "results_n12_k2_mod11.json",
    "results_n12_k6.json",
    "results_n12_k7_to_k10.json",
    "results_p17_exceptional_orbits.json",
    "results_parity_adjudication_repro.json",
    "results_r25_sharp_bounds.json",
)

EXPECTED_N12_RED_CLASSES: tuple[tuple[int, int], ...] = tuple(
    [(7, m) for m in range(6)]
    + [(8, m) for m in range(4)]
    + [(9, 0), (9, 1), (10, 0), (11, 0)]
)

EXPECTED_ROOT_FILES = (
    ".gitattributes",
    ".gitignore",
    ".zenodo.json",
    "CITATION.cff",
    "LICENSE",
    "LICENSE-text",
    "README.md",
)

EXPECTED_ZENODO_RELATED_IDENTIFIERS: frozenset[tuple[str, str, str, str]] = frozenset(
    {
        ("10.5281/zenodo.25284190", "continues", "software", "doi"),
        ("10.5281/zenodo.25221839", "references", "software", "doi"),
        ("10.5281/zenodo.25221840", "references", "software", "doi"),
        ("https://github.com/ycmath/odd-carrier-all-strata-assembly/tree/0bea9a9", "references", "software", "url"),
        ("10.5281/zenodo.25179277", "references", "software", "doi"),
        ("10.5281/zenodo.25179276", "references", "software", "doi"),
        ("10.5281/zenodo.21887403", "references", "software", "doi"),
        ("10.5281/zenodo.22069704", "references", "software", "doi"),
    }
)

# Split-literal guards so this verifier contains zero restricted tokens verbatim
# and can scan every file in the repository (including itself) with zero exemptions.
FORBIDDEN_VENDOR_SUBSTRS = tuple(
    "".join(parts)
    for parts in (
        ("open", "ai"),
        ("anthro", "pic"),
        ("cla", "ude"),
        ("gem", "ini"),
        ("deep", "mind"),
        ("deep", "seek"),
        ("anti", "gravity"),
        ("cod", "ex"),
        ("chat", "g", "pt"),
        ("g", "pt-"),
        ("g", "pt_"),
        ("g", "pt3"),
        ("g", "pt4"),
        ("g", "pt5"),
        ("g", "pt6"),
        ("g", "pt7"),
        ("q", "wen"),
        ("gr", "ok"),
        ("mis", "tral"),
        ("lla", "ma"),
        ("copi", "lot"),
        ("son", "net"),
        ("hai", "ku"),
        ("op", "us-"),
        ("op", "us4"),
        ("op", "us5"),
        ("perpl", "exity"),
        ("wind", "surf"),
        ("as", "tra"),
    )
)

FORBIDDEN_VENDOR_WORD_RE = re.compile(
    r"\b(?:"
    + "|".join(
        "".join(parts)
        for parts in (
            ("op", "us"),
            ("son", "net"),
            ("hai", "ku"),
            ("g", "pt"),
            ("ll", "m"),
            ("q", "wen"),
            ("gr", "ok"),
            ("mis", "tral"),
            ("lla", "ma"),
            ("copi", "lot"),
        )
    )
    + r")\b",
    re.IGNORECASE,
)

FORBIDDEN_HOST_PATH_TOKENS = tuple(
    "".join(parts).lower()
    for parts in (
        ("d:", "\\etc"),
        ("d:", "/etc"),
        ("c:", "\\users"),
        ("c:", "/users"),
        (".", "gem", "ini"),
        ("/us", "ers/"),
        ("/ho", "me/"),
    )
)

FORBIDDEN_DRIVE_PATH_RE = re.compile(r"(?<![A-Za-z0-9_])[A-Za-z]:[/\\]")

BANNED_DIR_NAMES = frozenset({"__pycache__", ".pytest_cache", ".ruff_cache", "target", ".lake"})
BANNED_SUFFIXES = frozenset(
    {
        ".pyc",
        ".pyo",
        ".exe",
        ".dll",
        ".pdb",
        ".o",
        ".obj",
        ".so",
        ".dylib",
        ".png",
        ".jpg",
        ".jpeg",
        ".zip",
        ".log",
        ".out",
    }
)

BARE_DN_STRICT_RE = re.compile(r"\bD_(?:\{(?:[4-9]|1[0-9]|n|25\+\d+j)\}|(?:n|[4-9]|1[0-9])\b)(?!\s*\()")
BARE_DN_HIGH_RE = re.compile(r"(?:D_\{(9|10|11|12|13)\}|D_(9|10|11|12|13))([^\(\w]|$)")


def _require(cond: object, msg: str = "Verification check failed") -> None:
    """Enforce an invariant unconditionally (never stripped under python -O)."""
    if not cond:
        raise AssertionError(msg)


def strict_json_loads(path: Path) -> Any:
    """Parse JSON while rejecting NaN/Infinity constants."""

    def _reject_const(tok: str) -> Any:
        raise AssertionError(f"Disallowed JSON constant {tok!r} in {path}")

    return json.loads(path.read_text(encoding="utf-8"), parse_constant=_reject_const)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_denylist_file(path: Path | None) -> tuple[str, ...]:
    """Load optional newline-separated lowercase substrings from an external file (ignoring blank/# lines)."""
    if path is None:
        return ()
    _require(path.is_file(), f"Missing --denylist-file: {path}")
    tokens: list[str] = []
    for raw_line in path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        tokens.append(line.lower())
    return tuple(dict.fromkeys(tokens))


def _scan_text_tokens(label: str, text: str, *, extra_tokens: tuple[str, ...] = ()) -> None:
    low = text.lower()
    low_norm = low.replace("/", "\\")
    for tok in FORBIDDEN_VENDOR_SUBSTRS:
        _require(tok not in low, f"Disallowed vendor/model substring {tok!r} in {label}")
    m_word = FORBIDDEN_VENDOR_WORD_RE.search(text)
    _require(m_word is None, f"Disallowed vendor/model token {m_word.group(0)!r} in {label}" if m_word else "")
    for tok in FORBIDDEN_HOST_PATH_TOKENS:
        _require(tok not in low, f"Disallowed host-path leak {tok!r} in {label}")
    m_drv = FORBIDDEN_DRIVE_PATH_RE.search(text)
    _require(m_drv is None, f"Disallowed Windows drive path {m_drv.group(0)!r} in {label}" if m_drv else "")
    for tok in extra_tokens:
        _require(tok not in low and tok.replace("/", "\\") not in low_norm, f"Denylist token {tok!r} in {label}")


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
    bl = (base**d_log).bit_length()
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


def check_python_ast_and_non_mat(py_path: Path, *, forbid_src_imports: bool = False) -> None:
    """Verify stdlib-only imports, zero src/ imports, unconditional m <= 8 guards, and zero 3**256."""
    rel = py_path.relative_to(ROOT).as_posix()
    text = py_path.read_text(encoding="utf-8")
    tree = ast.parse(text, filename=rel)
    stdlib_mods = set(sys.stdlib_module_names)

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if forbid_src_imports:
                    _require(top != "src", f"Forbidden src import in {rel}")
                    if py_path.name == "test_release25_gate.py" and top == "verify_release25_gate":
                        continue
                _require(top in stdlib_mods, f"Non-stdlib import {top!r} in {rel}")
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            top = node.module.split(".")[0]
            if forbid_src_imports:
                _require(top != "src", f"Forbidden src from-import in {rel}")
                if py_path.name == "test_release25_gate.py" and top == "verify_release25_gate":
                    continue
            _require(top in stdlib_mods, f"Non-stdlib from-import {top!r} in {rel}")

        if isinstance(node, ast.FunctionDef) and node.name in ("a_block_small", "block_small", "a_exact"):
            seg = ast.get_source_segment(text, node) or ""
            _require(
                "0 <= m <= 8" in seg and "raise ValueError" in seg,
                f"{node.name} in {rel} must enforce unconditional 0 <= m <= 8 via raise ValueError",
            )
            _require(
                "assert" not in seg,
                f"{node.name} in {rel} must not rely on assert for m <= 8 guard",
            )

        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if (
                isinstance(node.left, ast.Constant)
                and isinstance(node.left.value, int)
                and node.left.value >= 3
                and isinstance(node.right, ast.Constant)
                and isinstance(node.right.value, int)
            ):
                _require(
                    node.right.value < 256,
                    f"Unreduced {node.left.value}**{node.right.value} in {rel}:{node.lineno}",
                )
        elif (
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id == "pow"
            and len(node.args) == 2
            and not any(kw.arg == "mod" for kw in node.keywords)
        ):
            b_arg, e_arg = node.args
            if (
                isinstance(b_arg, ast.Constant)
                and isinstance(b_arg.value, int)
                and b_arg.value >= 3
                and isinstance(e_arg, ast.Constant)
                and isinstance(e_arg.value, int)
            ):
                _require(
                    e_arg.value < 256,
                    f"Unreduced pow({b_arg.value}, {e_arg.value}) in {rel}:{node.lineno}",
                )


def check_paper_pdf_hygiene(
    *, require_pdf: bool, extra_tokens: tuple[str, ...] = ()
) -> dict[str, object]:
    """Fail-closed pdftotext text-layer and pdfinfo metadata hygiene scan of paper/paper.pdf."""
    paper_pdf = PAPER_DIR / "paper.pdf"
    if not paper_pdf.is_file():
        if require_pdf:
            raise AssertionError(f"Missing required release PDF: {paper_pdf.relative_to(ROOT).as_posix()}")
        return {"checked": False, "status": "absent_not_required"}

    pdftotext_bin = shutil.which("pdftotext")
    _require(pdftotext_bin is not None, "pdftotext executable is required for fail-closed paper/paper.pdf scan")
    assert pdftotext_bin is not None
    proc = subprocess.run(
        [pdftotext_bin, str(paper_pdf), "-"],
        capture_output=True,
        check=False,
    )
    _require(proc.returncode == 0, f"pdftotext failed on paper/paper.pdf with exit code {proc.returncode}")
    pdf_txt = proc.stdout.decode("utf-8", errors="replace")
    _require(len(pdf_txt.strip()) > 0, "pdftotext extracted empty text layer from paper/paper.pdf")
    _scan_text_tokens("paper/paper.pdf", pdf_txt, extra_tokens=extra_tokens)

    pdfinfo_bin = shutil.which("pdfinfo")
    pdfinfo_checked = False
    if pdfinfo_bin is None:
        if require_pdf:
            raise AssertionError("pdfinfo executable is required for fail-closed paper/paper.pdf metadata scan")
    else:
        iproc = subprocess.run([pdfinfo_bin, str(paper_pdf)], capture_output=True, check=False)
        _require(iproc.returncode == 0, f"pdfinfo failed on paper/paper.pdf with exit code {iproc.returncode}")
        info_txt = iproc.stdout.decode("utf-8", errors="replace")
        _require(len(info_txt.strip()) > 0, "pdfinfo returned empty metadata for paper/paper.pdf")
        _scan_text_tokens("paper/paper.pdf [pdfinfo]", info_txt, extra_tokens=extra_tokens)
        pdfinfo_checked = True

    return {
        "checked": True,
        "pdfinfo_checked": pdfinfo_checked,
        "pdf_bytes": paper_pdf.stat().st_size,
        "pdf_sha256": sha256_file(paper_pdf),
        "extracted_chars": len(pdf_txt),
    }


def check_hygiene_and_firewalls(
    *, require_pdf: bool = False, denylist_file: Path | None = None
) -> dict[str, object]:
    """Gate 0: Zero caches/binaries, LF-only, stdlib-only, zero-exemption token scan, Homonym Firewall."""
    extra_tokens = load_denylist_file(denylist_file)
    bad_dirs: list[str] = []
    files: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(ROOT):
        for d in dirnames:
            if d in BANNED_DIR_NAMES:
                bad_dirs.append((Path(dirpath) / d).relative_to(ROOT).as_posix())
        dirnames[:] = sorted(d for d in dirnames if d != ".git")
        dp = Path(dirpath)
        for fn in sorted(filenames):
            files.append(dp / fn)

    _require(bad_dirs == [], f"Forbidden cache/build directories present: {bad_dirs}")

    src_names = tuple(sorted(p.name for p in SRC_DIR.iterdir() if p.is_file()))
    _require(src_names == EXPECTED_SRC_FILES, f"Unexpected src/ files: {src_names} != {EXPECTED_SRC_FILES}")
    data_names = tuple(sorted(p.name for p in DATA_DIR.iterdir() if p.is_file()))
    expected_all_data = tuple(sorted(("data_manifest_sha256.json",) + EXPECTED_DATA_FILES))
    _require(data_names == expected_all_data, f"Unexpected data/ files: {data_names} != {expected_all_data}")
    root_names = tuple(sorted(p.name for p in ROOT.iterdir() if p.is_file()))
    _require(root_names == EXPECTED_ROOT_FILES, f"Unexpected root files: {root_names} != {EXPECTED_ROOT_FILES}")

    text_scanned = 0
    py_audited = 0
    rs_audited = 0
    for fp in files:
        rel = fp.relative_to(ROOT).as_posix()
        _require(fp.suffix.lower() not in BANNED_SUFFIXES, f"Forbidden binary/cache artifact: {rel}")
        if fp.suffix.lower() == ".pdf":
            _require(rel == "paper/paper.pdf", f"Unexpected PDF outside paper/paper.pdf: {rel}")
            continue

        raw = fp.read_bytes()
        _require(b"\r" not in raw, f"CR byte(s) found in {rel}")
        text = raw.decode("utf-8")
        # Zero-exemption scan: every text file (including this verifier) is scanned.
        _scan_text_tokens(rel, text, extra_tokens=extra_tokens)
        text_scanned += 1

        if rel in ("README.md", "CITATION.cff", ".zenodo.json") or (fp.suffix == ".tex" and PAPER_DIR in fp.parents):
            bare = BARE_DN_STRICT_RE.findall(text)
            _require(bare == [], f"Homonym Firewall violation in {rel}: {bare}")
        elif fp.suffix == ".json" and fp.parent == DATA_DIR:
            for m in BARE_DN_HIGH_RE.finditer(text):
                if m.group(3) != "_":
                    ctx = text[max(0, m.start() - 12) : min(len(text), m.end() + 12)]
                    raise AssertionError(f"Homonym Firewall violation in {rel}: {ctx!r}")

        if fp.suffix == ".py" and fp.parent in (SRC_DIR, VERIF_DIR, PAPER_DIR):
            check_python_ast_and_non_mat(fp, forbid_src_imports=(fp.parent in (VERIF_DIR, PAPER_DIR)))
            if fp.parent == SRC_DIR and fp.name.startswith("prove_"):
                _require(
                    "tempfile.TemporaryDirectory" in text and "if not exe_path.exists():" not in text,
                    f"{rel} must compile into a private per-run TemporaryDirectory without filename-only reuse",
                )
            py_audited += 1

        if fp.suffix == ".rs" and fp.parent == SRC_DIR:
            _require("extern crate" not in text, f"External crate found in {rel}")
            _require("assert!(m <= 8" in text, f"Missing m <= 8 guard in {rel}")
            rs_audited += 1

    pdf_res = check_paper_pdf_hygiene(require_pdf=require_pdf, extra_tokens=extra_tokens)
    return {
        "text_files_scanned_zero_exemptions": text_scanned,
        "python_scripts_audited": py_audited,
        "rust_engines_audited": rs_audited,
        "external_denylist_tokens": len(extra_tokens),
        "cr_bytes": 0,
        "caches_and_binaries": 0,
        "paper_pdf_scan": pdf_res,
    }


def check_manifest() -> dict[str, object]:
    """Gate 1: Verify SHA-256 manifest covering all 10 JSONs, 3 Rust sources, and 10 Python scripts."""
    man_path = DATA_DIR / "data_manifest_sha256.json"
    _require(man_path.is_file(), f"Missing {man_path}")
    manifest = strict_json_loads(man_path)
    _require(manifest.get("version") == "1.0.0", "Manifest version must be 1.0.0")
    _require(manifest.get("release") == "odd-carrier-cover-ratios-ext", "Unexpected manifest release slug")
    _require(
        manifest.get("counts") == {"data_files": 10, "rust_sources": 3, "python_scripts": 10, "total_entries": 23},
        f"Unexpected manifest counts: {manifest.get('counts')}",
    )

    files_rec = manifest["data_files"]
    _require(tuple(sorted(files_rec)) == EXPECTED_DATA_FILES, "Manifest data_files key mismatch")
    for fname, meta in files_rec.items():
        fp = DATA_DIR / fname
        _require(fp.is_file(), f"Missing data file {fname}")
        raw = fp.read_bytes()
        _require(b"\r" not in raw and meta["lf_only"] is True, f"LF-only mismatch for {fname}")
        _require(len(raw) == meta["bytes"], f"Size mismatch for {fname}")
        _require(hashlib.sha256(raw).hexdigest() == meta["sha256"], f"SHA-256 mismatch for {fname}")

    rust_rec = manifest["rust_sources"]
    expected_rust_rels = tuple(f"src/{fn}" for fn in EXPECTED_RUST_FILES)
    _require(tuple(sorted(rust_rec)) == expected_rust_rels, "Manifest rust_sources key mismatch")
    for rel, meta in rust_rec.items():
        fp = ROOT / rel
        raw = fp.read_bytes()
        got = hashlib.sha256(raw).hexdigest()
        _require(len(raw) == meta["bytes"] and got == meta["sha256"], f"Rust manifest mismatch for {rel}")
        _require(got == EXPECTED_RUST_SHAS[fp.name], f"Rust provenance SHA mismatch for {rel}")

    py_rec = manifest["python_scripts"]
    expected_py_rels = tuple(f"src/{fn}" for fn in EXPECTED_PY_FILES)
    _require(tuple(sorted(py_rec)) == expected_py_rels, "Manifest python_scripts key mismatch")
    for rel, meta in py_rec.items():
        fp = ROOT / rel
        raw = fp.read_bytes()
        _require(len(raw) == meta["bytes"] and hashlib.sha256(raw).hexdigest() == meta["sha256"], f"Py mismatch {rel}")

    for jname, rname in (
        ("results_n11_k4.json", "n11_k4_ntt.rs"),
        ("results_n12_k6.json", "n12_k6_ntt.rs"),
        ("results_n12_k7_to_k10.json", "n12_k7_to_k10_ntt.rs"),
    ):
        jdata = strict_json_loads(DATA_DIR / jname)
        _require(jdata["rust_source_sha256"] == sha256_file(SRC_DIR / rname), f"Embedded Rust SHA mismatch in {jname}")

    return {
        "data_files_verified": len(files_rec),
        "rust_sources_verified": len(rust_rec),
        "python_scripts_verified": len(py_rec),
        "total_manifest_entries": len(files_rec) + len(rust_rec) + len(py_rec),
    }


def _require_canonical_ck(val: object, mod: int, desc: str) -> int:
    _require(
        isinstance(val, int) and not isinstance(val, bool) and 0 <= val < mod,
        f"{desc}: non-canonical checksum {val!r} for mod {mod}",
    )
    return int(val)


def verify_gate3_summary(
    label: str,
    outcome: dict[str, Any],
    exp_dict: dict[int, int],
    *,
    c: int,
    d: int,
    t_bits_lo: int,
    q_max_bits: int,
    c_q_shift: int,
    s_small_upper_bits: int,
    is_n11: bool,
    margin_key: str,
) -> dict[str, int]:
    """Strictly verify one dual-modulus CRT summary: channels, widths, k_T binding, Theorem 1 guard."""
    c_pow = c**d
    expected_primes = [3, 5, 7] if is_n11 else [3, 5, 7, 11, 13]
    _require(sorted(exp_dict) == expected_primes, f"{label}: unexpected modulus prime set {sorted(exp_dict)}")
    channels = outcome["channels"]
    got_primes = [ch["p"] for ch in channels]
    _require(got_primes == expected_primes, f"{label}: expected channels {expected_primes}, got {got_primes}")

    ck_fields = (
        ("s_big_ck", "b1_red_ck", "b2_red_ck", "b3_red_ck", "r_ck", "q0_trunc_ck")
        if is_n11
        else ("s_big_ck", "e_s_red_ck", "r_ck", "q0_trunc_ck")
    )
    for ch in channels:
        p_c = int(ch["p"])
        e_c = int(ch["e"])
        _require(e_c == exp_dict[p_c], f"{label}: exponent mismatch at p={p_c}")
        for fld in ck_fields:
            arr = ch.get(fld)
            _require(isinstance(arr, list) and len(arr) == len(CK_MODS), f"{label}: bad {fld} at p={p_c}")
            for idx_m, m_ck in enumerate(CK_MODS):
                _require_canonical_ck(arr[idx_m], m_ck, f"{label} p={p_c} {fld}[{idx_m}]")
        if is_n11:
            if p_c == 5:
                _require(ch["s_big_ck"] == [0, 0, 0], f"{label}: expected s_big_ck == 0 at p=5")
            else:
                _require(ch["b2_red_ck"] == [0, 0, 0] and ch["b3_red_ck"] == [0, 0, 0], f"{label}: b2/b3 nonzero p={p_c}")
        elif p_c in (11, 13):
            _require(ch["e_s_red_ck"] == [0, 0, 0], f"{label}: expected e_s_red_ck == 0 at p={p_c}")

        wraps: list[int] = []
        ks: list[int] = []
        for idx_m, m_ck in enumerate(CK_MODS):
            inv_pe = pow(pow(p_c, e_c, m_ck), -1, m_ck)
            if is_n11:
                num = (
                    (c**3) * ch["s_big_ck"][idx_m]
                    - (c**2) * ch["b1_red_ck"][idx_m]
                    + c * ch["b2_red_ck"][idx_m]
                    - ch["b3_red_ck"][idx_m]
                    - ch["r_ck"][idx_m]
                )
            else:
                num = ch["s_big_ck"][idx_m] - ch["e_s_red_ck"][idx_m] - ch["r_ck"][idx_m]
            dr = (num * inv_pe) % m_ck
            if dr > m_ck // 2:
                dr -= m_ck
            dq = ((c_pow * ch["q0_trunc_ck"][idx_m] - ch["r_ck"][idx_m]) * inv_pe) % m_ck
            wraps.append(dr)
            ks.append(dq)
        _require(len(set(wraps)) == 1, f"{label}: channel p={p_c} inconsistent wrap {wraps}")
        if is_n11:
            _require(-486 <= wraps[0] <= 10_670, f"{label}: channel p={p_c} wrap out of range: {wraps[0]}")
        else:
            _require(wraps[0] in (0, -1), f"{label}: channel p={p_c} wrap not in (0, -1): {wraps[0]}")
        _require(len(set(ks)) == 1 and 0 <= ks[0] < c_pow, f"{label}: channel p={p_c} bad k_ch={ks}")

    kt_list: list[int] = []
    for m_ck, kf in zip(CK_MODS, CK_KEYS):
        q0_ck = _require_canonical_ck(outcome.get("q0_trunc_" + kf), m_ck, f"{label} q0_trunc_{kf}")
        r_ck_top = _require_canonical_ck(outcome.get("r_" + kf), m_ck, f"{label} r_{kf}")
        t_ck = 1
        for p_c, e_c in exp_dict.items():
            t_ck = (t_ck * pow(p_c, e_c, m_ck)) % m_ck
        kt_list.append(((c_pow * q0_ck - r_ck_top) * pow(t_ck, -1, m_ck)) % m_ck)
    _require(len(set(kt_list)) == 1 and 0 <= kt_list[0] < c_pow, f"{label}: inconsistent global k_T={kt_list}")
    k_t = kt_list[0]

    lo_r = int(str(outcome["frac_r_lo_hex"]), 16)
    hi_r = int(str(outcome["frac_r_hi_hex"]), 16)
    lo_q = int(str(outcome["frac_q0_lo_hex"]), 16)
    hi_q = int(str(outcome["frac_q0_hi_hex"]), 16)
    _require(GUARD_1024 < lo_r < hi_r < SCALE_1024 - GUARD_1024, f"{label}: frac_r inside 2^-1000 guard or degenerate")
    _require(0 < lo_q < hi_q < SCALE_1024, f"{label}: frac_q0 bracket malformed or degenerate")

    s_width = len(expected_primes)
    _require(s_width <= MAX_BRACKET_WIDTH, f"{label}: unexpected prime count {s_width}")
    _require(hi_r - lo_r == s_width, f"{label}: frac_r width {hi_r - lo_r} != exact CRT grid width {s_width}")
    _require(hi_q - lo_q == s_width, f"{label}: frac_q0 width {hi_q - lo_q} != exact CRT grid width {s_width}")

    # Strict 1024-bit interval intersection with c^d * frac(q0_trunc / T) = k_T + frac(R_trunc / T)
    # (strict because T is odd and 0 < R_trunc, q0_trunc < T, so neither fraction is dyadic).
    _require(
        c_pow * lo_q < k_t * SCALE_1024 + hi_r and k_t * SCALE_1024 + lo_r < c_pow * hi_q,
        f"{label}: 1024-bit strict endpoint mismatch with c^d * frac_q0 = k_T + frac_r",
    )

    excl = outcome["exclusion"]
    _require(excl["r_outside_2_neg1000_nbhd_mod_1"] is True, f"{label}: exclusion flag false")
    _require(excl["frac_r_lo_top64_hex"] == f"{lo_r >> (1024 - 64):016x}", f"{label}: frac_r_lo_top64_hex mismatch")
    _require(excl["frac_q0_lo_top64_hex"] == f"{lo_q >> (1024 - 64):016x}", f"{label}: frac_q0_lo_top64_hex mismatch")
    _require(
        excl["frac_r_lo_bits_above_neg1000"] == lo_r.bit_length() - 1 - 24,
        f"{label}: frac_r_lo_bits_above_neg1000 mismatch",
    )
    _require(
        excl["frac_r_hi_bits_below_one_minus_neg1000"] == (SCALE_1024 - 1 - hi_r).bit_length() - 1 - 24,
        f"{label}: frac_r_hi_bits_below_one_minus_neg1000 mismatch",
    )

    # Theorem 1 signed-sum guard: c^d * q_max + c^{d-1} * |S_small| < 2^{-1000} * T.
    # For odd T > 2^{t_bits_lo}, integer margins >= 1,001 bits on each term strictly guarantee the sum guard.
    _require(all(p % 2 == 1 for p in exp_dict), f"{label}: T must be odd")
    q_exp = q_max_bits + c_q_shift
    tq_margin = t_bits_lo - q_exp
    tt_margin = t_bits_lo - s_small_upper_bits
    _require(tq_margin >= 1_001, f"{label}: q-side margin {tq_margin} < 1001")
    _require(tt_margin >= 1_001, f"{label}: tail margin {tt_margin} < 1001")
    _require(max(q_exp, s_small_upper_bits) + 1 <= t_bits_lo - 1_000, f"{label}: signed-sum guard failed")

    q0_bits_lo = t_bits_lo - 1024 + (lo_q.bit_length() - 1)
    _require(q0_bits_lo > q_max_bits, f"{label}: q0_bits_lo <= q_max_bits")
    diag_margin = q0_bits_lo - q_max_bits
    return {
        "q0_bits_lo": q0_bits_lo,
        "diag_margin": diag_margin,
        "tq_margin": tq_margin,
        "tt_margin": tt_margin,
        "k_t": k_t,
        "recorded_q0_bits_lo": int(excl["q0_trunc_bits_lower"]),
        "recorded_diag_margin": int(excl[margin_key]),
    }


def validate_k10_k11_s_big_parity(r10: dict[str, Any], r11: dict[str, Any]) -> None:
    """Verify k = 10 and k = 11 share identical s_big_ck across all 5 channels on both T_star and T_prime."""
    for mod_key in ("T_star", "T_prime"):
        ch10 = r10[mod_key]["channels"]
        ch11 = r11[mod_key]["channels"]
        _require(len(ch10) == 5 and len(ch11) == 5, f"Expected 5 channels in {mod_key}")
        for c11, c10 in zip(ch11, ch10):
            _require(c11["p"] == c10["p"], f"{mod_key} prime ordering mismatch between k=10 and k=11")
            _require(c11["s_big_ck"] == c10["s_big_ck"], f"k=10 vs k=11 s_big_ck mismatch on {mod_key} p={c11['p']}")


def validate_n12_red_classes(
    k: int,
    vp: dict[int, dict[int, int]],
    pe_e: dict[int, int],
    t_star: dict[int, int],
    recorded_red: list[Any] | None = None,
) -> tuple[tuple[int, int], ...]:
    """Recompute the exact 14-member n = 12 red set at width k and verify (H2) for every excluded class."""
    primes = (3, 5, 7, 11, 13)
    computed: list[tuple[int, int]] = []
    h2_status: dict[tuple[int, int], bool] = {}
    for r in range(1, 12):
        t = 11 - r
        mr = t * (t - 1) // 2
        for m in range(mr + 1):
            k3 = min(math.comb(t, 3), k_j_bound(m, 3))
            k4 = min(math.comb(t, 4), k_j_bound(m, 4))
            k5 = min(math.comb(t, 5), k_j_bound(m, 5))
            h2_ok = all(
                pe_e.get(p, 0)
                + t * vp[10].get(p, 0)
                + m * vp[9].get(p, 0)
                + (55 - mr) * vp[3].get(p, 0)
                + (165 - k3) * vp[4].get(p, 0)
                + (330 - k4) * vp[5].get(p, 0)
                + (462 - k5) * vp[6].get(p, 0)
                >= t_star[p]
                for p in primes
            )
            h2_status[(r, m)] = h2_ok
            if not h2_ok:
                computed.append((r, m))
    computed_t = tuple(computed)
    _require(
        computed_t == EXPECTED_N12_RED_CLASSES,
        f"(12,{k}) computed red set {computed_t} != expected {EXPECTED_N12_RED_CLASSES}",
    )
    if recorded_red is not None:
        _require(isinstance(recorded_red, list), f"(12,{k}) recorded red_classes must be a list")
        rec_tuples: list[tuple[int, int]] = []
        for entry in recorded_red:
            _require(
                isinstance(entry, (list, tuple))
                and len(entry) == 2
                and all(isinstance(x, int) and not isinstance(x, bool) for x in entry),
                f"(12,{k}) malformed recorded red class {entry!r}",
            )
            pair = (int(entry[0]), int(entry[1]))
            _require(pair in h2_status, f"(12,{k}) out-of-range recorded red class {pair}")
            rec_tuples.append(pair)
        rec_set = set(rec_tuples)
        _require(len(rec_set) == len(rec_tuples), f"(12,{k}) duplicate recorded red class")
        _require(
            rec_set == set(computed_t),
            f"(12,{k}) recorded red set mismatch: missing={sorted(set(computed_t) - rec_set)}, "
            f"extra={sorted(rec_set - set(computed_t))}",
        )
        for cls_pair, h2_ok in h2_status.items():
            if cls_pair not in rec_set:
                _require(h2_ok, f"(12,{k}) excluded class {cls_pair} fails (H2) E-annihilation")
    return computed_t


def check_n12_closures() -> dict[str, Any]:
    """Gate 2: Independent Gate 1a (D_LOG=100k & 150k) + strict Gate 3 check for D_{12}(6..11)."""
    d710 = strict_json_loads(DATA_DIR / "results_n12_k7_to_k10.json")
    d6 = strict_json_loads(DATA_DIR / "results_n12_k6.json")

    big_k7 = {(1, m) for m in range(4, 7)} | {(2, m) for m in range(12, 15)} | {(3, m) for m in range(19, 23)}
    big_k6 = {(1, m) for m in range(5, 9)} | {(2, m) for m in range(13, 18)} | {(3, m) for m in range(20, 27)}

    _require(d710["gate2b_rust_orbits_check"]["k7_subcases"] == 1_254, "Expected 1,254 K_7 subcases")
    _require(d710["gate2b_rust_orbits_check"]["total_orbits"] == 32_627, "Expected 32,627 k=7..11 orbits")
    _require(d6["orbit_counts"]["total_orbits"] == 109_177, "Expected 109,177 k=6 orbits")
    _require(d710["k11_release21_k7_erratum_recertification"]["corrected_k7_subcases_exact"] == 1_254, "Erratum subcases")
    _require(d710["k11_release21_k7_erratum_recertification"]["k11_still_proved_not_in_Z"] is True, "k=11 flag")

    r11 = d710["verified_by_k"]["11"]
    r10 = d710["verified_by_k"]["10"]
    _require(r11["T_star"]["q0_trunc_mod_1e9p7"] == 342_914_800, "k=11 T_* checksum mismatch vs R21 v1.0.1")
    _require(r11["T_prime"]["q0_trunc_mod_1e9p7"] == 960_231_448, "k=11 T_*' checksum mismatch vs R21 v1.0.1")
    validate_k10_k11_s_big_parity(r10, r11)

    expected_tq_tt = {
        11: (619_803, 607_355, 22_969, 10_521),
        10: (619_798, 607_350, 22_969, 10_521),
        9: (619_363, 606_915, 23_009, 10_561),
        8: (604_177, 591_729, 26_496, 14_048),
        7: (367_452, 355_004, 140_136, 127_688),
        6: (14_129, 8_206, 733_415, 727_492),
    }

    summary: dict[str, Any] = {}
    for k in (11, 10, 9, 8, 7, 6):
        vp = {m: a_block_prime_powers(k, m) for m in range(2, 12)}
        pe_e = dict(vp[11])
        pe_e[3] -= 1
        if k >= 7:
            t_star = {3: 47_000_000, 5: 2_229_000, 7: 13_504_000, 11: 13_450_000, 13: 3_409_000}
            t_prime = {3: 46_998_000, 5: 2_228_500, 7: 13_503_000, 11: 13_449_000, 13: 3_408_500}
            big_set = big_k7
            rec = d710["verified_by_k"][str(k)]
            _require(rec["proved_D12_k_not_in_Z"] is True, f"(12,{k}) not proved")
            exp_full, exp_small, exp_max_cls = 67, 99, (2, 11)
        else:
            t_star = {3: 48_300_000, 5: 1_047_000, 7: 13_504_000, 11: 13_902_000, 13: 3_493_000}
            t_prime = {3: 48_299_000, 5: 1_046_800, 7: 13_503_500, 11: 13_901_500, 13: 3_492_800}
            big_set = big_k6
            rec = d6
            _require(rec["proved_D12_6_not_in_Z"] is True, "(12,6) not proved")
            exp_full, exp_small, exp_max_cls = 58, 102, (3, 19)
        _require(rec["dual_modulus_channel_consistency"] is True, f"(12,{k}) dual consistency false")

        min_val_surplus = None
        for p in (3, 5, 7, 11, 13):
            v10, v9, v8, v7, v6, v5, v4 = (vp[m].get(p, 0) for m in (10, 9, 8, 7, 6, 5, 4))
            _require(t_prime[p] <= t_star[p] <= 2 * pe_e[p], f"(12,{k}) T divisibility p={p}")
            bounds = (
                ("r2=0 size<=4", 11 * v10 + 8 * v9),
                ("r2=0 mixed", 11 * v10 + 3 * v9 + 462 * v6),
                ("r2=0 empty", 11 * v10 + 165 * v4 + 330 * v5 + 462 * v6),
                ("r=1 non-centered triple", 10 * v10 + 27 * v9),
                ("r=2 non-centered triple", 9 * v10 + 27 * v9),
                ("r=3 K_3", 8 * v10 + 27 * v9 + 48 * v8 + 42 * v7),
            )
            for blbl, bval in bounds:
                surplus = bval - t_star[p]
                _require(surplus >= 0, f"(12,{k}) {blbl} vanishing failed p={p}: {surplus}")
                if min_val_surplus is None or surplus < min_val_surplus:
                    min_val_surplus = surplus
        expected_min_surplus = 260 if k <= 9 else 271
        _require(min_val_surplus == expected_min_surplus, f"(12,{k}) min valuation surplus {min_val_surplus}")

        rec_red = rec["gate1a"].get("red_classes")
        if k == 6:
            _require(rec_red is not None, "(12,6) missing gate1a.red_classes")
        red_set = set(validate_n12_red_classes(k, vp, pe_e, t_star, rec_red))
        _require(len(red_set) == 14 and big_set.isdisjoint(red_set), f"(12,{k}) BIG/RED overlap")

        for d_log in (100_000, 150_000):
            e_lo, _ = pe_dlog_interval(pe_e, d_log)
            pe_w0: dict[int, int] = {}
            for mm, cnt in ((10, 11), (9, 55), (8, 165), (7, 330), (6, 462)):
                pe_add(pe_w0, vp[mm], cnt)
            _, w0_hi = pe_dlog_interval(pe_w0, d_log)
            qmax_loose = (w0_hi - e_lo + d_log - 1) // d_log + 2048
            ts_lo = pe_dlog_interval(t_star, d_log)[0] // d_log
            tp_lo = pe_dlog_interval(t_prime, d_log)[0] // d_log

            # Explicit-complement S_small tail (never drops (2, 11)!)
            max_sm = 0
            max_cls: tuple[int, int] | None = None
            n_full = n_small = n_big = 0
            for r in range(1, 12):
                t = 11 - r
                mr = t * (t - 1) // 2
                for m in range(mr + 1):
                    k3 = min(math.comb(t, 3), k_j_bound(m, 3))
                    k4 = min(math.comb(t, 4), k_j_bound(m, 4))
                    k5 = min(math.comb(t, 5), k_j_bound(m, 5))
                    if all(
                        t * vp[10].get(p, 0)
                        + m * vp[9].get(p, 0)
                        + (55 - mr) * vp[3].get(p, 0)
                        + (165 - k3) * vp[4].get(p, 0)
                        + (330 - k4) * vp[5].get(p, 0)
                        + (462 - k5) * vp[6].get(p, 0)
                        >= t_star[p]
                        for p in (3, 5, 7, 11, 13)
                    ):
                        _require((r, m) not in big_set, f"(12,{k}) BIG class {(r, m)} fully divisible")
                        n_full += 1
                        continue
                    if (r, m) in big_set:
                        _require((r, m) not in red_set, f"(12,{k}) BIG class {(r, m)} fails E-annihilation (H2)")
                        n_big += 1
                        continue
                    n_small += 1
                    pe_c: dict[int, int] = {}
                    for mm, cnt in (
                        (10, t),
                        (9, m),
                        (2, r),
                        (3, 55 - m),
                        (8, k3),
                        (4, 165 - k3),
                        (7, k4),
                        (5, 330 - k4),
                        (6, 462),
                    ):
                        pe_add(pe_c, vp[mm], cnt)
                    _, hi_c = pe_dlog_interval(pe_c, d_log)
                    c_b = 12 * math.comb(11, r) * math.comb(mr, m)
                    ub_c = (hi_c + d_log - 1) // d_log + c_b.bit_length() + k3 + k4 + k5 + math.comb(t, 6) + 2
                    if ub_c > max_sm:
                        max_sm = ub_c
                        max_cls = (r, m)

            _require(n_big == len(big_set), f"(12,{k}) BIG count mismatch")
            _require(n_full == exp_full and n_small == exp_small, f"(12,{k}) partition mismatch {(n_full, n_small)}")
            _require(max_cls == exp_max_cls, f"(12,{k}) max small class {max_cls} != {exp_max_cls}")
            s_small_ub = max_sm + 11
            ex_s = verify_gate3_summary(
                f"(12,{k}) T* d={d_log}",
                rec["T_star"],
                t_star,
                c=8,
                d=2,
                t_bits_lo=ts_lo,
                q_max_bits=qmax_loose,
                c_q_shift=6,
                s_small_upper_bits=s_small_ub,
                is_n11=False,
                margin_key="q0_trunc_margin_over_q_max_loose_bits",
            )
            ex_p = verify_gate3_summary(
                f"(12,{k}) T*' d={d_log}",
                rec["T_prime"],
                t_prime,
                c=8,
                d=2,
                t_bits_lo=tp_lo,
                q_max_bits=qmax_loose,
                c_q_shift=6,
                s_small_upper_bits=s_small_ub,
                is_n11=False,
                margin_key="q0_trunc_margin_over_q_max_loose_bits",
            )
            if d_log == 100_000:
                g1 = rec["gate1a"]
                _require(s_small_ub == int(g1["s_small_upper_bits"]), f"(12,{k}) s_small_ub mismatch")
                _require(qmax_loose == int(g1["q_max_loose_upper_bits"]), f"(12,{k}) qmax_loose mismatch")
                _require(ex_s["q0_bits_lo"] == ex_s["recorded_q0_bits_lo"], f"(12,{k}) T* q0_bits_lo mismatch")
                _require(ex_p["q0_bits_lo"] == ex_p["recorded_q0_bits_lo"], f"(12,{k}) T*' q0_bits_lo mismatch")
                _require(ex_s["diag_margin"] == ex_s["recorded_diag_margin"], f"(12,{k}) T* diag margin mismatch")
                _require(ex_p["diag_margin"] == ex_p["recorded_diag_margin"], f"(12,{k}) T*' diag margin mismatch")
                etqs, etqp, etts, ettp = expected_tq_tt[k]
                _require(
                    (ex_s["tq_margin"], ex_p["tq_margin"], ex_s["tt_margin"], ex_p["tt_margin"])
                    == (etqs, etqp, etts, ettp),
                    f"(12,{k}) headline margins mismatch",
                )
                summary[f"(12,{k})"] = {
                    "q0_Tstar_1e9p7": rec["T_star"]["q0_trunc_mod_1e9p7"],
                    "q0_Tprime_1e9p7": rec["T_prime"]["q0_trunc_mod_1e9p7"],
                    "tq_margins": [ex_s["tq_margin"], ex_p["tq_margin"]],
                    "tt_margins": [ex_s["tt_margin"], ex_p["tt_margin"]],
                    "k_T": [ex_s["k_t"], ex_p["k_t"]],
                }
    return summary


def check_n11_k4_closure() -> dict[str, Any]:
    """Gate 3: Independent Gate 1a (D_LOG=100k & 150k) + strict Gate 3 check for D_{11}(4)."""
    d4 = strict_json_loads(DATA_DIR / "results_n11_k4.json")
    _require(d4["proved_D11_4_not_in_Z"] is True, "(11,4) not proved")
    _require(d4["dual_modulus_channel_consistency"] is True, "(11,4) dual consistency false")
    _require(d4["orbit_counts"]["r0_orbits"] == 59_963, "(11,4) r0 orbit count")
    _require(d4["orbit_counts"]["r1_orbits"] == 126_833, "(11,4) r1 orbit count")
    _require(d4["orbit_counts"]["r2_orbits"] == 215, "(11,4) r2 orbit count")
    _require(d4["orbit_counts"]["red_orbits"] == 457, "(11,4) red orbit count")

    vp = {m: a_block_prime_powers(4, m) for m in range(2, 11)}
    pe_b = dict(vp[10])
    t2 = {3: 5_507_900, 5: 424_500, 7: 2_360_600}
    t1 = {3: 5_507_000, 5: 424_000, 7: 2_360_000}
    big_set = {(0, m) for m in range(10, 14)} | {(1, m) for m in range(16, 20)} | {(2, m) for m in range(21, 29)}

    _require(t2[3] <= 2 * pe_b[3] and t2[7] <= 2 * pe_b[7] and t2[5] <= 4 * pe_b[5], "(11,4) T2 | B^4 failed")
    for p in (3, 5, 7):
        _require(t1[p] <= t2[p], f"(11,4) T1 | T2 failed p={p}")
        _require(9 * vp[9][p] + 20 * vp[8][p] >= t2[p], f"(11,4) r2=1 vanishing p={p}")
        _require(10 * vp[9][p] + 14 * vp[8][p] >= t2[p], f"(11,4) r2=0 vanishing p={p}")
        _require(pe_b[p] + 9 * vp[9][p] >= t2[p], f"(11,4) B*r2<=1 vanishing p={p}")
        _require(pe_b[p] + 7 * vp[9][p] + 20 * vp[8][p] >= t2[p], f"(11,4) B*K_3 vanishing p={p}")

    out: dict[str, Any] = {}
    for d_log in (100_000, 150_000):
        b_lo, _ = pe_dlog_interval(pe_b, d_log)
        pe_w0: dict[int, int] = {}
        for mm, cnt in ((9, 10), (8, 45), (7, 120), (6, 210)):
            pe_add(pe_w0, vp[mm], cnt)
        _, w0_hi = pe_dlog_interval(pe_w0, d_log)
        qmax_loose = (w0_hi - b_lo + d_log - 1) // d_log + 1012
        t2_lo = pe_dlog_interval(t2, d_log)[0] // d_log
        t1_lo = pe_dlog_interval(t1, d_log)[0] // d_log

        # Independent explicit-complement S_small & RED class count recomputation
        max_sm = 0
        max_cls: tuple[int, int] | None = None
        n_full = n_small = n_big = 0
        red_cnt = [0, 0, 0]
        for r in range(0, 11):
            t = 10 - r
            mr = t * (t - 1) // 2
            m_hi = 13 if r == 0 else (19 if r == 1 else mr)
            for m in range(0, m_hi + 1):
                k3 = min(math.comb(t, 3), k_j_bound(m, 3))
                k4 = min(math.comb(t, 4), k_j_bound(m, 4))
                k5 = min(math.comb(t, 5), k_j_bound(m, 5)) if r <= 5 else 0
                k6 = min(math.comb(t, 6), k_j_bound(m, 6)) if r <= 4 else 0
                k7 = min(math.comb(t, 7), k_j_bound(m, 7)) if r in (2, 3) else 0
                e8_min = max(0, m - k7)
                mv = {p: t * vp[9].get(p, 0) + e8_min * vp[8].get(p, 0) + (45 - mr) * vp[3].get(p, 0) for p in (3, 5, 7)}
                for j in (1, 2, 3):
                    if not all(j * pe_b[p] + mv[p] >= t2[p] for p in (3, 5, 7)):
                        red_cnt[j - 1] += 1
                if all(mv[p] >= t2[p] for p in (3, 5, 7)):
                    _require((r, m) not in big_set, f"(11,4) BIG class {(r, m)} omitted")
                    n_full += 1
                    continue
                if (r, m) in big_set:
                    n_big += 1
                    _require(all(pe_b[p] + mv[p] >= t2[p] for p in (3, 5, 7)), f"(11,4) BIG B-annihilation {(r, m)}")
                    continue
                n_small += 1
                pe_c: dict[int, int] = {}
                for mm, cnt in ((9, t), (8, m), (7, k3), (6, k4), (5, 210), (4, 120), (3, 45 - m), (2, r)):
                    pe_add(pe_c, vp[mm], cnt)
                _, hi_c = pe_dlog_interval(pe_c, d_log)
                c_b = 11 * math.comb(10, r) * math.comb(mr, m)
                ub_c = (hi_c + d_log - 1) // d_log + c_b.bit_length() + k3 + k4 + k5 + k6 + k7 + 4
                if ub_c > max_sm:
                    max_sm = ub_c
                    max_cls = (r, m)

        _require((n_full, n_big, n_small) == (0, 16, 111), f"(11,4) partition mismatch {(n_full, n_big, n_small)}")
        _require(red_cnt == [52, 12, 1], f"(11,4) RED counts {red_cnt}")
        _require(max_cls == (1, 15), f"(11,4) max small class {max_cls}")
        c3_sm = max_sm + 22  # 22^3 < 2^14 (+14) and <= 256 small classes (+8)

        ex2 = verify_gate3_summary(
            f"(11,4) T2 d={d_log}",
            d4["T2"],
            t2,
            c=22,
            d=4,
            t_bits_lo=t2_lo,
            q_max_bits=qmax_loose,
            c_q_shift=18,
            s_small_upper_bits=c3_sm,
            is_n11=True,
            margin_key="q0_trunc_margin_over_qmax_loose_bits",
        )
        ex1 = verify_gate3_summary(
            f"(11,4) T1 d={d_log}",
            d4["T1"],
            t1,
            c=22,
            d=4,
            t_bits_lo=t1_lo,
            q_max_bits=qmax_loose,
            c_q_shift=18,
            s_small_upper_bits=c3_sm,
            is_n11=True,
            margin_key="q0_trunc_margin_over_qmax_loose_bits",
        )
        if d_log == 100_000:
            g1 = d4["gate1a"]
            _require(c3_sm == int(g1["c3_s_small_ub"]), "(11,4) c3_s_small_ub mismatch")
            _require(qmax_loose == int(g1["qmax_loose_ub"]), "(11,4) qmax_loose_ub mismatch")
            _require((ex2["tq_margin"], ex1["tq_margin"]) == (81_670, 77_398), "(11,4) true q-side margins mismatch")
            _require((ex2["tt_margin"], ex1["tt_margin"]) == (34_741, 30_469), "(11,4) true tail margins mismatch")
            _require(ex2["diag_margin"] == 81_687 and ex1["diag_margin"] == 77_414, "(11,4) diag margins mismatch")
            _require(ex2["q0_bits_lo"] == ex2["recorded_q0_bits_lo"], "(11,4) T2 q0_bits_lo mismatch")
            _require(ex1["q0_bits_lo"] == ex1["recorded_q0_bits_lo"], "(11,4) T1 q0_bits_lo mismatch")
            out = {
                "q0_T2_1e9p7": d4["T2"]["q0_trunc_mod_1e9p7"],
                "q0_T1_1e9p7": d4["T1"]["q0_trunc_mod_1e9p7"],
                "tq_margins": [ex2["tq_margin"], ex1["tq_margin"]],
                "tt_margins": [ex2["tt_margin"], ex1["tt_margin"]],
                "k_T": [ex2["k_t"], ex1["k_t"]],
            }
    return out


def check_structural_theorems_and_formulas() -> dict[str, object]:
    """Gate 4: Degree-4 identity, t_5 coprimality, 19-pair feasibility matrix, and n=11 K_5 brute-force."""
    fa = strict_json_loads(DATA_DIR / "results_frontier_audit_and_theorems.json")
    _require(all(c["exact_match"] for c in fa["shadow_duality_ie"]["identity_exact_checks"]), "Shadow duality check")
    _require(all(t["identity_exact"] for t in fa["degree_d_shifted_fraction"]["degree_d_identity_trials"]), "deg-d")
    _require(fa["vandermonde_power_of_2_completeness"]["lemma_power_of_2_completeness_trials_passed"] == 1500, "vm")
    _require(fa["n10_k1_k2_obstructions"]["n10_k1"]["gcd_M_t5"] == 1, "gcd(M, t5)")
    _require(fa["n10_k1_k2_obstructions"]["n10_k2"]["r2_0_b3_0_p3_channel_identically_zero"] is True, "(10,2) p=3")
    _require(len(fa["feasibility_matrix"]) == 19, "Expected 19-pair feasibility matrix")

    rng = random.Random(314159)
    for _ in range(50):
        c = rng.randrange(2, 50)
        b = rng.randrange(3, 500)
        q = rng.randrange(1, 1000)
        s = (c + b) * q
        _require((c**3 - (c**2) * b + c * (b**2) - b**3) * s == (c**4 - b**4) * q, "Degree-4 identity")

    # Strict non-materialization: A(1, 9) = 3^256 is NEVER formed; modular exponentiation only.
    t5 = 2 * (3**16) - 1
    _require(t5 == (7**2) * 191 * 9199, "t5 factorization")
    _require(math.gcd((pow(3, 256, t5) + 20) % t5, t5) == 1, "gcd(M'(10,1), t5)")
    for p in (47, 109, 163, 409):
        _require((pow(3, 256, p) + 20) % p == 0 and (pow(3, 256, p * p) + 20) % (p * p) != 0, f"simple p={p}")

    # Independent brute-force check of n=11 star clique-shadow formula at (0, K_5) and (5, K_5)
    a = [1, 1, 5, 7, 11, 13, 17, 19, 23, 29]
    w = [x - 1 for x in a]
    g11 = (a[9] ** 45) * (a[8] ** 120) * (a[7] ** 210) * (a[6] ** 252)
    for r in (0, 5):
        t = 10 - r
        mr = t * (t - 1) // 2
        h_set = set(itertools.combinations(range(5), 2))
        f2 = [(1 << 0) | (1 << i) for i in range(1, r + 1)]
        f3_in = [
            (1 << 0) | (1 << (r + 1 + u)) | (1 << (r + 1 + v))
            for u in range(t)
            for v in range(u + 1, t)
            if (u, v) not in h_set
        ]
        fixed = f2 + f3_in
        opt = []
        sh_fac = 1
        for s_sz in (3, 4, 5):
            for comb in itertools.combinations(range(11), s_sz):
                m_b = sum(1 << x for x in comb)
                if m_b in fixed or not all((m_b & fx) != 0 for fx in fixed):
                    continue
                if any((m_b & fx) == fx for fx in fixed):
                    sh_fac *= a[s_sz]
                elif s_sz != 3:
                    opt.append((s_sz, m_b))
        up = {
            s_sz: [
                sum(1 << x for x in comb)
                for comb in itertools.combinations(range(11), s_sz)
                if all((sum(1 << x for x in comb) & fx) != 0 for fx in fixed)
            ]
            for s_sz in (6, 7, 8, 9)
        }
        n_opt = len(opt)
        kill = {
            s_sz: [
                sum(1 << idx_u for idx_u, um in enumerate(up[s_sz]) if (um & opt[i][1]) == 0)
                for i in range(n_opt)
            ]
            for s_sz in (6, 7, 8, 9)
        }
        a_pows = {s_sz: [a[s_sz] ** cnt for cnt in range(len(up[s_sz]) + 1)] for s_sz in (6, 7, 8, 9)}
        w_opt = [w[s_sz] for s_sz, _ in opt]
        disj_mask = [sum(1 << j for j in range(n_opt) if (opt[i][1] & opt[j][1]) == 0) for i in range(n_opt)]
        sh_base = (w[2] ** len(f2)) * (w[3] ** len(f3_in)) * sh_fac
        bf = 0
        for sub in range(1 << n_opt):
            tmp = sub
            ok = True
            while tmp:
                lsb = tmp & -tmp
                idx = lsb.bit_length() - 1
                if sub & disj_mask[idx]:
                    ok = False
                    break
                tmp ^= lsb
            if not ok:
                continue
            wp = sh_base
            k6 = k7 = k8 = k9 = 0
            tmp = sub
            while tmp:
                lsb = tmp & -tmp
                idx = lsb.bit_length() - 1
                wp *= w_opt[idx]
                k6 |= kill[6][idx]
                k7 |= kill[7][idx]
                k8 |= kill[8][idx]
                k9 |= kill[9][idx]
                tmp ^= lsb
            wp *= (
                a_pows[6][len(up[6]) - k6.bit_count()]
                * a_pows[7][len(up[7]) - k7.bit_count()]
                * a_pows[8][len(up[8]) - k8.bit_count()]
                * a_pows[9][len(up[9]) - k9.bit_count()]
            )
            bf += wp
        _require(bf % g11 == 0, f"n=11 K_5 divisibility r={r}")
        bf //= g11
        term_y1 = (
            (w[2] ** r)
            * (w[3] ** (mr - 10))
            * (a[3] ** (45 - mr))
            * (a[4] ** 110)
            * (a[5] ** 205)
            * w[5]
            * (a[9] ** t)
            * (a[8] ** 10)
            * (a[7] ** 10)
            * (a[6] ** 4)
        )
        k3s = [sum(1 << x for x in comb) for comb in itertools.combinations(range(5), 3)]
        k4s = [sum(1 << x for x in comb) for comb in itertools.combinations(range(5), 4)]
        in0 = 0
        for um in range(1 << 10):
            ch3 = [k3s[i] for i in range(10) if (um >> i) & 1]
            uc = len(ch3)
            f4 = sum(1 for c4 in k4s if not any((c3 & c4) == c3 for c3 in ch3))
            in0 += (w[4] ** uc) * (a[7] ** (10 - uc)) * (a[5] ** (5 - f4)) * ((a[6] + w[5]) ** f4)
        term_y0 = (
            (w[2] ** r)
            * (w[3] ** (mr - 10))
            * (a[3] ** (45 - mr))
            * (a[4] ** 110)
            * (a[5] ** 205)
            * (a[9] ** t)
            * (a[8] ** 10)
            * in0
        )
        _require(bf == term_y0 + term_y1, f"n=11 K_5 formula mismatch at r={r}")

    return {"degree4_trials": 50, "feasibility_rows": 19, "n11_k5_bruteforce_r0_r5": "EXACT_MATCH"}


def check_combinatorial_crosschecks() -> dict[str, object]:
    """Gate 5: Unpruned literal [12] ground-set K_7 duality replay (s in 1..5) + crosscheck artifact."""
    cc = strict_json_loads(DATA_DIR / "results_combinatorial_crosschecks.json")
    p1 = cc["part1_k7_duality_and_labelled_mass"]
    _require(p1["total_subcases_correct"] == 1254 and p1["total_subcases_R21"] == 1059, "K_7 subcase counts")
    _require(p1["labelled_mass_correct"] == [2_350_602, 1], "Correct labeled mass")
    _require(p1["labelled_mass_R21"] == [2_097_741, 1], "Inverted labeled mass")
    _require(p1["affected_s_range"] == [1, 2, 3, 4, 5], "Affected s range")
    _require(p1["s6_coincides_F9_confirmed"] is True, "s=6 coincidence")

    lm_ok = sum(math.comb(7, s) * (1 << math.comb(7 - s, 2)) for s in range(8))
    lm_bad = sum(math.comb(7, s) * (1 << math.comb(7 - s, 5)) for s in range(8))
    _require(lm_ok == 2_350_602 and lm_bad == 2_097_741, "Labeled mass formula")

    # Live unpruned literal [12] ground-set check for K_7 duality across ALL 2^7 subsets A of W = {4..10}
    # Outer 5-set S_5(a) = {1, 2, 3, 11, a}; inner 4-set {0} U C_3; inner 5-set {0} U C_4; outer 6-set {1,2,3,11} U (W\C_5).
    w_verts = list(range(4, 11))
    outer_prefix = (1 << 1) | (1 << 2) | (1 << 3) | (1 << 11)
    w_mask = sum(1 << x for x in w_verts)
    c3_list = [(comb, sum(1 << x for x in comb)) for comb in itertools.combinations(w_verts, 3)]
    c4_list = [(comb, sum(1 << x for x in comb)) for comb in itertools.combinations(w_verts, 4)]
    c5_list = [(comb, sum(1 << x for x in comb)) for comb in itertools.combinations(w_verts, 5)]
    affected_s: set[int] = set()
    for s in range(8):
        v = 7 - s
        for a_comb in itertools.combinations(w_verts, s):
            y6 = [outer_prefix | (1 << a_v) for a_v in a_comb]
            a_mask = sum(1 << a_v for a_v in a_comb)
            v_mask = w_mask ^ a_mask
            # Literal [12] disjointness test
            d3_lit = sum(1 for _, cm in c3_list if any(((1 << 0) | cm) & s5 == 0 for s5 in y6))
            d4_lit = sum(1 for _, cm in c4_list if any(((1 << 0) | cm) & s5 == 0 for s5 in y6))
            rem5_lit = sum(1 for _, cm in c5_list if all(((outer_prefix | (w_mask ^ cm)) & s5) != s5 for s5 in y6))
            # Correct mask equivalence: A not subset C_3, A not subset C_4, A subset C_5
            d3_ok = sum(1 for _, cm in c3_list if (cm & a_mask) != a_mask)
            d4_ok = sum(1 for _, cm in c4_list if (cm & a_mask) != a_mask)
            rem5_ok = sum(1 for _, cm in c5_list if (cm & a_mask) == a_mask)
            _require((d3_lit, d4_lit, rem5_lit) == (d3_ok, d4_ok, rem5_ok), f"Literal [12] mismatch at s={s}")
            _require(d3_lit == 35 - math.comb(v, 4), f"|N_3| formula mismatch s={s}")
            _require(d4_lit == 35 - math.comb(v, 3), f"|N_4| formula mismatch s={s}")
            _require(rem5_lit == math.comb(v, 2), f"|rem_K5| formula mismatch s={s}")
            # Compare against superseded R21 v1.0.0 inverted test (c & v_mask) != c
            d3_inv = sum(1 for _, cm in c3_list if (cm & v_mask) != cm)
            d4_inv = sum(1 for _, cm in c4_list if (cm & v_mask) != cm)
            rem5_inv = sum(1 for _, cm in c5_list if (cm & v_mask) == cm)
            if (d3_inv, d4_inv, rem5_inv) != (d3_lit, d4_lit, rem5_lit):
                affected_s.add(s)
    _require(sorted(affected_s) == [1, 2, 3, 4, 5], f"Literal [12] affected s mismatch: {sorted(affected_s)}")

    p2 = cc["part2_ground_set_crosschecks"]
    # Scope note (F08): This legacy frozen JSON flag reflects the Python cap=15 full check plus
    # unpruned Y_7 + s in {1..7} (210-subcase) build; full unpruned equality across all 1,254
    # subcases (max_e8 = None) is performed by Rust self-test src/n12_k6_ntt.rs:3580-3589 and
    # verified below via data/results_n12_k6.json:gate2_verify_small.k7_d0_d1_exact_match.
    _require(p2["n12_k7_shared_poly_equals_d0_d1_unpruned"] is True, "k7 shared poly d0/d1")
    d6_gs = strict_json_loads(DATA_DIR / "results_n12_k6.json")["gate2_verify_small"]
    _require(d6_gs.get("k7_d0_d1_exact_match") is True and d6_gs.get("dfs_k6_exact_match") is True, "Rust k7 self-test")
    _require(len(p2["n12_r3_k7_plus_d_ground_set_checks"]) == 6, "n12 K_7+d count")
    _require(all(r["exact_match"] for r in p2["n12_r3_k7_plus_d_ground_set_checks"]), "n12 K_7+d match")
    _require(len(p2["n12_s7_averaging_unpruned_checks_d0_to_d4"]) == 5, "S_7 avg count")
    _require(all(r["exact_match"] for r in p2["n12_s7_averaging_unpruned_checks_d0_to_d4"]), "S_7 avg match")
    _require(all(p2["d3_7cnt_35_shortcut_audit"].values()), "d3_7cnt==35 audit")
    _require(p2["n11_r2_k8_actual_caps_exact_match"]["exact_match"] is True, "n11 K_8 match")
    _require(p2["n11_r2_k8_minus_e_actual_caps_exact_match"]["exact_match"] is True, "n11 K_8-e match")
    _require(len(p2["n11_r2_k7_plus_d_ground_set_checks"]) == 6, "n11 K_7+d count")
    _require(all(r["exact_match"] for r in p2["n11_r2_k7_plus_d_ground_set_checks"]), "n11 K_7+d match")

    p3 = cc["part3_theorem3a_noncancellation"]
    _require(p3["affected_primes_proved_noncancelling"] == [3, 11, 13], "Affected primes")
    _require(p3["unaffected_primes_proved_zero"] == [5, 7], "Unaffected primes")
    vp11 = {m: a_block_prime_powers(11, m) for m in (5, 6, 7, 8)}
    for p, exp_gap in ((3, 17171), (11, 5135), (13, 839)):
        got = vp11[8].get(p, 0) - 5 * vp11[7].get(p, 0) - 15 * vp11[6].get(p, 0) - 15 * vp11[5].get(p, 0)
        _require(got == exp_gap, f"Non-cancellation gap p={p}: {got} != {exp_gap}")

    p4 = cc["part4_r21_readonly_audit"]
    _require(p4["r21_directory_readonly"] == "external-release21-v1.0.0", "Expected portable R21 label")
    _require(p4["inverted_containment_files"] == ["src/n12_k11_ntt.rs"], "Inverted containment isolation")
    _require(p4["r21_results_n12_k11_k7_subcases"] == 1059, "R21 v1.0.0 subcase count")
    _require(p4["r21_n11_k8_audit"]["r21_D11_k_ge_5_affected"] is False, "R21 D_11(k>=5) clearance")

    return {"literal_12_k7_subsets_checked": 128, "affected_s": [1, 2, 3, 4, 5], "labeled_mass": "2350602+1"}


def exact_log2_floor(pe: dict[int, int], *, tol: Decimal = Decimal("1e-40")) -> int:
    """Certify exact floor(log2 prod p^e) via 80-digit Decimal, requiring matching upper/lower floors."""
    with localcontext() as ctx:
        ctx.prec = 80
        ln2 = Decimal(2).ln()
        val = sum((Decimal(e) * Decimal(p).ln() for p, e in pe.items() if e), Decimal(0)) / ln2
        lo_i = int((val - tol).to_integral_value(rounding="ROUND_FLOOR"))
        hi_i = int((val + tol).to_integral_value(rounding="ROUND_FLOOR"))
    _require(lo_i == hi_i, f"Exact-floor check failed: lower floor {lo_i} != upper floor {hi_i}")
    return lo_i


def validate_c3_dominance(dom: dict[str, Any]) -> None:
    """Verify Theorem 4(C) family-level dominance scan and strictness witness directly from its members."""
    _require(dom.get("tuples_scanned") == 3_256, f"Expected 3,256 tuples_scanned, got {dom.get('tuples_scanned')}")
    _require(dom.get("new_only_survivors") == 0, f"Expected 0 new_only_survivors, got {dom.get('new_only_survivors')}")
    sw = dom.get("strictness_witness")
    _require(isinstance(sw, dict), "Missing strictness_witness dict")
    assert isinstance(sw, dict)
    members = sw.get("members")
    _require(isinstance(members, list) and len(members) == 59, "strictness_witness must have 59 members")
    assert isinstance(members, list)
    _require(sw.get("i") == len(members), "strictness_witness.i != len(members)")

    masks: list[int] = []
    for mem in members:
        _require(
            isinstance(mem, list) and len(mem) == 4 and all(isinstance(x, int) and 0 <= x < 10 for x in mem),
            f"Malformed 4-subset witness member: {mem!r}",
        )
        _require(len(set(mem)) == 4, f"Duplicate vertex in witness member: {mem!r}")
        masks.append(sum(1 << x for x in mem))
    _require(len(set(masks)) == len(masks), "Duplicate 4-subsets in strictness_witness.members")
    for idx_a in range(len(masks)):
        for idx_b in range(idx_a + 1, len(masks)):
            _require((masks[idx_a] & masks[idx_b]) != 0, "strictness_witness family is not intersecting")

    # Compute upper 5-shadow |partial^+ F_4| directly on [10]
    shadow5: set[int] = set()
    for mk in masks:
        for v_add in range(10):
            if not ((mk >> v_add) & 1):
                shadow5.add(mk | (1 << v_add))
    one5 = len(shadow5)
    _require(one5 == 112 and sw.get("one5") == one5, f"strictness_witness one5 mismatch: {one5}")
    loss5 = 496 * len(masks) - 120 * one5
    v3 = 6144 - 32 * len(masks) + 16 * one5
    _require(loss5 == 15_824 and sw.get("loss5") == loss5, f"strictness_witness loss5 mismatch: {loss5}")
    _require(v3 == 6_048 and sw.get("v3") == v3, f"strictness_witness v3 mismatch: {v3}")
    # Killed by T_new = 3^5712 * 5^171426 (cutoff 15,966), survives T_mix = 3^5472 * 5^171590 (cutoff 15,802)
    _require(v3 >= 5_712 and loss5 <= 15_966 and loss5 > 15_802, "strictness_witness does not separate T_new vs T_mix")


def check_sharpenings_and_parity() -> dict[str, object]:
    """Gate 6: C2/C3/C4, Theorem 1 counterexamples, Theorem 5 (+ live ring/CE tests), folded channels."""
    fs = strict_json_loads(DATA_DIR / "results_frontier_v2_sharpenings.json")
    pa = strict_json_loads(DATA_DIR / "results_parity_adjudication_repro.json")
    v = fs["verdicts"]
    _require(v["C2_10_1_every_split"] == "CONFIRMED", "C2 verdict")
    _require(v["B6_4B_bit_length_13060"] == "CONFIRMED", "B6 13060 verdict")
    _require(v["F11_sunflower_15_and_min4_18"] == "CONFIRMED", "F11 shadow minima verdict")
    _require(v["C3_10_2_new_modulus"].startswith("CONFIRMED"), "C3 verdict")
    _require(v["C3_M_prime_10_2_bit_length_76192"] == "CONFIRMED", "C3 M'(10,2) 76192-bit verdict")
    _require(v["C3_old_residual_counterexamples"] == "CONFIRMED", "C3 retired residual claim verdict")
    _require(v["C4_12_5_blueprint"].startswith("CONFIRMED"), "C4 verdict")
    _require(v["R6"] == "CONFIRMED" and v["P2"] == "CONFIRMED" and v["P4"] == "CONFIRMED", "R6/P2/P4 verdicts")

    # Independent replay of C3: T_new = 3^5712 * 5^171426
    t_new_lo, _ = pe_dlog_interval({3: 5712, 5: 171426}, 100_000)
    _require(t_new_lo == 40_709_074_944, f"T_new lower log2 mismatch: {t_new_lo}")
    _require(187_392 - 171_426 == 15_966, "C3 cutoff 15,966")
    _require(187_392 - 171_424 == 15_968, "C3 sharpened cutoff 15,968")
    _require(6144 - 32 * 63 + 16 * 126 == 6144, "C2 i=63 threshold")
    validate_c3_dominance(fs["n10_k2"]["C3_new_modulus"]["family_level_dominance_all_r2_sectors"])

    # C4 (12, 5) blueprint checks (explicitly roadmap only)
    bp = fs["n12_k5_blueprint"]
    _require("NOT A CERTIFICATE" in bp["status"], "C4 blueprint must be marked NOT A CERTIFICATE")
    _require(bp["big_class_count"] == 21 and bp["big_graph_orbits"] == 1_003_175, "C4 BIG counts")
    _require(bp["red_counts_j1_j2_j3"] == [66, 19, 2], "C4 RED counts")
    _require(bp["max_small_class"]["class_ub"] == 179_077_972, "C4 max small class ub")
    _require(bp["q_side_margin_lower_modulus_bits"] == 6_774, "C4 q-side margin")
    _require(bp["tail_margin_lower_modulus_bits"] == 204_505, "C4 tail margin")

    # Live recomputation of Theorem 1 counterexamples (Remark 2.1 + asymmetric-tail scaling regression)
    ce = pa["theorem1_tail_clause"]["counterexample"]
    _require(ce["R_trunc"] == 6, "Theorem 1 counterexample R_trunc")
    c_ce, d_ce, q_ce, qmax_ce = 1, 2, 3, 3
    b_ce = 1 << 1002
    t_ce = b_ce
    s_small_ce = -3
    s_big_ce = 3 * b_ce + 6
    s_ce = s_big_ce + s_small_ce
    eps_t_ce = t_ce >> 1000
    _require(s_ce == (c_ce + b_ce) * q_ce and eps_t_ce == 4, "Remark 2.1 S = (c+B)q")
    _require(c_ce**d_ce * qmax_ce < eps_t_ce and c_ce ** (d_ce - 1) * abs(s_small_ce) < eps_t_ce, "Remark 2.1 each<epsT")
    _require(c_ce**d_ce * qmax_ce + c_ce ** (d_ce - 1) * abs(s_small_ce) >= eps_t_ce, "Remark 2.1 sum>=epsT")
    r_trunc_ce = (c_ce * s_big_ce) % t_ce
    _require(r_trunc_ce == 6 and eps_t_ce < r_trunc_ce < t_ce - eps_t_ce, "Remark 2.1 R_trunc=6")

    # Asymmetric-tail scaling regression: c=q=q_max=1, d=2, B=T=3^1000, S_big=B+1, S_small=sigma_-=sigma_+=0.
    # Unscaled [c^d - c^{d-1}*sigma_+, c^d*q_max - c^{d-1}*sigma_-] = [1, 1] -> {0} mod 1, wrongly excluding 1/T;
    # scaled [1/T, 1/T] mod 1 properly contains R_trunc/T = 1/T. (Non-materialized for 3^1000 via log2 bracket.)
    t3_1000_lb = (1000 * int_log2_bounds(3, 100_000)[0]) // 100_000
    _require(t3_1000_lb == 1584 and t3_1000_lb > 1000 and math.gcd(1, 3) == 1, "3^1000 > 2^1000 guard")
    for t_asym in (3**20, (1 << 1001) + 1):
        s_asym = t_asym + 1
        _require(s_asym == (1 + t_asym) * 1, "Asymmetric CE S = (c+B)q")
        r_asym = s_asym % t_asym
        _require(r_asym == 1, "Asymmetric CE R_trunc = 1")
        unscaled_mod1 = 1 % 1
        _require(Fraction(r_asym, t_asym) != Fraction(unscaled_mod1), "Unscaled [1,1] mod 1 misses 1/T")
        scaled_lo = Fraction(1, t_asym)
        scaled_hi = Fraction(1, t_asym)
        _require(scaled_lo <= Fraction(r_asym, t_asym) <= scaled_hi, "Scaled [1/T, 1/T] catches 1/T")

    # Live recomputation of Theorem 5's two counterexamples
    _require(pa["theorem5_prime"]["seatA_F5_rotation_counterexample"] is True, "Theorem 5 CE 1 flag")
    _require(pa["theorem5_prime"]["seatB_N3_shift_counterexample"] is True, "Theorem 5 CE 2 flag")
    # CE 1: non-S-invariant W = F_5 * e_1, S = 90-deg rotation over F_5 (order 4), L = (2, 2)
    def _rot_f5(v_xy: tuple[int, int], steps: int) -> tuple[int, int]:
        x, y = v_xy
        for _ in range(steps % 4):
            x, y = (-y) % 5, x % 5
        return x, y

    l_f5 = (2, 2)
    _require(_rot_f5((1, 0), 1)[1] != 0, "CE 1 W must fail S-invariance")
    _require(_rot_f5(l_f5, 4) == l_f5, "CE 1 S^4 = I")
    d1 = ((_rot_f5(l_f5, 1)[0] - l_f5[0]) % 5, (_rot_f5(l_f5, 1)[1] - l_f5[1]) % 5)
    d3 = ((_rot_f5(l_f5, 3)[0] - l_f5[0]) % 5, (_rot_f5(l_f5, 3)[1] - l_f5[1]) % 5)
    _require(d1[1] == 0 and d3[1] != 0 and math.gcd(1, 4) == math.gcd(3, 4) == 1, "CE 1 F_5 rotation failed")

    # CE 2: order-3 cyclic shift on F_5^3, S-invariant W = F_5*(1,1,1), L = (1,0,0)
    def _cyc3(v_xyz: tuple[int, int, int], steps: int) -> tuple[int, int, int]:
        sh = steps % 3
        return v_xyz[-sh:] + v_xyz[:-sh] if sh else v_xyz

    l_c3 = (1, 0, 0)
    _require(len({(_cyc3(l_c3, 3)[i] - l_c3[i]) % 5 for i in range(3)}) == 1, "CE 2 S^3 - I in W")
    _require(len({(_cyc3(l_c3, 1)[i] - l_c3[i]) % 5 for i in range(3)}) > 1, "CE 2 S - I not in W")
    _require(len({(_cyc3(l_c3, 2)[i] - l_c3[i]) % 5 for i in range(3)}) > 1, "CE 2 S^2 - I not in W")

    _require(pa["dyadic_distances"]["max_bits_all_distances_ge_2_pow_minus"] <= 8, "Dyadic distance")
    fc = pa["folded_channel_sizes"]
    _require(fc["n11_k4_class_8_1_p7_local_exponent"] == 725_764, "7^725764 folded channel")
    _require(fc["n12_k6_class_3_20_p3_local_exponent"] == 3_154_174, "3^3154174 folded channel")
    # Exact matching upper/lower floors + rigorous D_LOG=100k lower-vs-upper comparisons
    vp4_9 = a_block_prime_powers(4, 9)
    vp6_9 = a_block_prime_powers(6, 9)
    _require(exact_log2_floor(vp4_9) == 1_407_867, "Exact floor log2 A(4,9)")
    _require(exact_log2_floor(vp6_9) == 1_870_942, "Exact floor log2 A(6,9)")
    _require(exact_log2_floor({7: 725_764}) == 2_037_477, "Exact floor log2 7^725764")
    _require(exact_log2_floor({3: 3_154_174}) == 4_999_247, "Exact floor log2 3^3154174")
    ch4_lo = pe_dlog_interval({7: 725_764}, 100_000)[0] // 100_000
    a49_lo = pe_dlog_interval(vp4_9, 100_000)[0] // 100_000
    a49_ub = (pe_dlog_interval(vp4_9, 100_000)[1] + 99_999) // 100_000
    _require(a49_lo == 1_407_865 == fc["floor_log2_A_4_9"] and ch4_lo == 2_037_473 > a49_ub == 1_407_873, "k=4 ch>A9")
    ch6_lo = pe_dlog_interval({3: 3_154_174}, 100_000)[0] // 100_000
    a69_lo = pe_dlog_interval(vp6_9, 100_000)[0] // 100_000
    a69_ub = (pe_dlog_interval(vp6_9, 100_000)[1] + 99_999) // 100_000
    _require(a69_lo == 1_870_939 == fc["floor_log2_A_6_9"] and ch6_lo == 4_999_239 > a69_ub == 1_870_949, "k=6 ch>A9")

    # Live check of Theorem 5' (subgroup completeness) over commutative ring Z/12Z on Z_3-shift with S-invariant W
    mod_r = 12
    # S = cyclic shift of length 4 on (Z/12Z)^4; W = multiples of 4 (S-invariant submodule)
    for vec in itertools.product(range(0, mod_r, 2), repeat=4):
        def _in_w(t_pow: int, v0: tuple[int, ...] = vec) -> bool:
            sh = v0[t_pow % 4 :] + v0[: t_pow % 4]
            return all((sh[i] - v0[i]) % 4 == 0 for i in range(4))

        stab = [t for t in range(4) if _in_w(t)]
        # Stabilizer G_L must be a subgroup of Z/4Z
        for a in stab:
            for b in stab:
                _require((a + b) % 4 in stab, "Theorem 5' closure violated")
            _require((-a) % 4 in stab, "Theorem 5' inverse violated")
        for t in range(1, 13):
            _require(_in_w(t) == _in_w(math.gcd(t, 4)), "Theorem 5' gcd invariance violated")

    return {"C2_all_split": True, "C3_Tnew_log2_lb": "407090.74944", "C4_roadmap_only": True, "Theorem5_prime": True}


def check_theorem6_p17_exceptional_orbits() -> dict[str, object]:
    """Gate 7: Independent first-principles replay of Theorem 6 (p = 17, density 16/289)."""
    p17 = strict_json_loads(DATA_DIR / "results_p17_exceptional_orbits.json")
    _require(p17["verdict"] == "VERIFIED", "p=17 verdict")
    _require(len(p17["checks"]) == 27 and all(p17["checks"].values()), "p=17 27/27 checks")

    p = 17
    for k, exp_w5, exp_slope in ((2, 15, 6), (3, 12, 15)):
        a_m = {}
        for m in range(2, 13):
            v = 1
            for b in range(1, min(k, m) + 1):
                exp = (stirling2(m, b) << (m - b)) % 16
                v = (v * pow(2 * b + 1, exp, p)) % p
            a_m[m] = v
        _require(a_m[5] != 1 and all(a_m[m] == 1 for m in range(6, 13)), f"h_min=5 failed k={k}")
        w5 = (a_m[5] - 1) % p
        _require(w5 == exp_w5 and (48 * w5) % p == exp_slope, f"w5/slope mismatch k={k}")

    full17 = (1 << 17) - 1

    def rot17(mask: int, sh: int) -> int:
        return ((mask << sh) | (mask >> (17 - sh))) & full17

    seen: set[int] = set()
    exc: list[int] = []
    orbits = 0
    for comb in itertools.combinations(range(17), 5):
        m = sum(1 << x for x in comb)
        if m in seen:
            continue
        orbits += 1
        rots = [rot17(m, sh) for sh in range(17)]
        seen.update(rots)
        if all((m & r) != 0 for r in rots):
            exc.append(m)
    _require(orbits == 364 and len(exc) == 48, f"Expected 364/48 orbits, got {orbits}/{len(exc)}")

    exc_rots = [[rot17(m, sh) for sh in range(17)] for m in exc]
    for i in range(48):
        for j in range(i + 1, 48):
            _require(not all((exc[i] & r) != 0 for r in exc_rots[j]), f"Cross-intersecting orbits {(i, j)}")

    # Verify 0 compatible j-subsets for ALL j in {1, 2, 3, 4} (up to rotation, fix 0 in B_j)
    for j_sz in (1, 2, 3, 4):
        for comb_j in itertools.combinations(range(1, 17), j_sz - 1):
            bj = (1 << 0) | sum(1 << x for x in comb_j)
            for rots in exc_rots:
                _require(not all((bj & r) != 0 for r in rots), f"Compatible {j_sz}-subset found")

    terms = p17["part3_P8"]["terms"]
    _require(len(terms) == 224, f"Expected 224 P_8 terms, got {len(terms)}")
    expected_alpha = {
        2: [2, 4, 6, 14],
        3: [2, 4, 14, 10, 4, 9, 12, 8, 10, 4, 16, 11, 8, 5, 9, 6, 13, 9, 1, 11, 1, 2, 14, 10, 0, 7, 0, 15, 3, 11, 1, 14],
    }
    for k, per, slope, exp_t1 in ((2, 4, 6, 10), (3, 32, 15, 2)):
        ahat = (
            [0, 1]
            + [
                math.prod(pow(2 * b + 1, (stirling2(m, b) << (m - b)) % 16, p) for b in range(1, min(k, m) + 1)) % p
                for m in range(2, 6)
            ]
            + [1, 1, 1]
        )
        alpha_seq: list[int] = []
        nz_total = 0
        for t in range(17 * per):
            n_mov = 17 * t
            cb = [math.comb(n_mov, j) % 16 for j in range(6)]
            av = [0] + [1] * 8
            for s in range(1, 6):
                val = 1
                for j in range(max(0, 2 - s), 6 - s):
                    if cb[j]:
                        val = (val * pow(ahat[s + j], cb[j], p)) % p
                av[s] = val
            w2, w3, t4 = (av[2] - 1) % p, (av[3] - 1) % p, (2 * av[4] - 1) % p
            z_mid = 0
            for r2, e3a, e3w, e5a, e4t, e4a, coeff in terms:
                z_mid = (
                    z_mid
                    + (coeff % p)
                    * pow(w2, r2, p)
                    * pow(av[6], 28 - r2, p)
                    * pow(av[3], e3a, p)
                    * pow(w3, e3w, p)
                    * pow(av[5], e5a, p)
                    * pow(t4, e4t, p)
                    * pow(av[4], e4a, p)
                ) % p
            p_prod = 1
            for s in range(2, 9):
                p_prod = (p_prod * pow(av[s], math.comb(7, s - 1), p)) % p
            at = (z_mid + (7 * av[1] - 8) * p_prod) % p
            if t < per:
                alpha_seq.append(at)
            else:
                _require(at == alpha_seq[t % per], f"Periodicity failed k={k} t={t}")
            delta_t = (at + slope * t) % p
            if t == 1:
                _require(delta_t == exp_t1, f"n=25 residue mismatch k={k}: {delta_t} != {exp_t1}")
            if delta_t != 0:
                nz_total += 1
        _require(alpha_seq == expected_alpha[k], f"alpha_{k} mismatch")
        _require(nz_total == 16 * per, f"Nonzero lift count mismatch k={k}: {nz_total} != {16 * per}")
    return {"orbits": 364, "exceptional": 48, "compat_j1_to_4": 0, "density": "16/289"}


def validate_related_identifiers(
    label: str,
    raw_items: Any,
    expected: frozenset[tuple[str, str, str, str]],
) -> int:
    """Validate .zenodo.json related_identifiers as exact (identifier, relation, resource_type, scheme) 4-tuples."""
    _require(isinstance(raw_items, list), f"{label} related_identifiers must be a list")
    req_keys = {"identifier", "relation", "resource_type", "scheme"}
    tuples_list: list[tuple[str, str, str, str]] = []
    for idx, item in enumerate(raw_items):
        _require(isinstance(item, dict) and set(item.keys()) == req_keys, f"{label}[{idx}] bad keys: {item}")
        tup = (str(item["identifier"]), str(item["relation"]), str(item["resource_type"]), str(item["scheme"]))
        tuples_list.append(tup)
    actual = frozenset(tuples_list)
    _require(len(actual) == len(tuples_list), f"Duplicate related_identifiers in {label}")
    _require(
        actual == expected,
        f"{label} related_identifiers mismatch: missing={sorted(expected - actual)}, extra={sorted(actual - expected)}",
    )
    return len(actual)


EXPECTED_CFF_REFERENCES: frozenset[tuple[str, str | None, str | None, str | None]] = frozenset(
    {
        (
            "1.0.1",
            "10.5281/zenodo.25284190",
            "0196f6bdf525d739e1af0f7735ed65afa6db91f4",
            "https://github.com/ycmath/odd-carrier-cover-ratios",
        ),
        ("1.0.0", "10.5281/zenodo.25221840", None, "https://github.com/ycmath/odd-carrier-cover-ratios"),
        (
            "1.0.0-expanded-doi-pending",
            None,
            "0bea9a993589979a2d8fcb80ef0ff3d8a49c5bbd",
            "https://github.com/ycmath/odd-carrier-all-strata-assembly",
        ),
        ("1.0.0", "10.5281/zenodo.25179277", None, "https://github.com/ycmath/odd-carrier-all-strata-assembly"),
        ("1.0", "10.5281/zenodo.21887403", None, None),
        ("1.0", "10.5281/zenodo.22069704", None, None),
    }
)


def validate_citation_cff_references(cff_text: str) -> int:
    """Bind each CITATION.cff reference entry's DOI directly to its own version, commit, and repo."""
    _require("\nreferences:\n" in cff_text, "CITATION.cff missing references: block")
    refs_block = cff_text.split("\nreferences:\n", 1)[1]
    chunks = re.split(r"(?m)^  - type:\s*\S+\s*$", "\n" + refs_block)[1:]
    parsed: list[tuple[str, str | None, str | None, str | None]] = []
    for idx, ch in enumerate(chunks):
        fields: dict[str, str] = {}
        for line in ch.splitlines():
            m = re.match(r"^    ([a-z-]+):\s*(.+?)\s*$", line)
            if m:
                val = m.group(2).strip().strip('"').strip("'")
                fields[m.group(1)] = val
        _require("version" in fields, f"CITATION.cff reference[{idx}] missing version")
        parsed.append((fields["version"], fields.get("doi"), fields.get("commit"), fields.get("repository-code")))
    actual = frozenset(parsed)
    _require(len(actual) == len(parsed), "Duplicate reference entry in CITATION.cff")
    if actual != EXPECTED_CFF_REFERENCES:
        missing = sorted((str(x) for x in EXPECTED_CFF_REFERENCES - actual))
        extra = sorted((str(x) for x in actual - EXPECTED_CFF_REFERENCES))
        raise AssertionError(f"CITATION.cff references mismatch: missing={missing}, extra={extra}")
    return len(actual)


def check_root_metadata() -> dict[str, object]:
    """Gate 8: Validate README.md, CITATION.cff, .zenodo.json, .gitattributes, LICENSE, and LICENSE-text."""
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    cff = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    zen = strict_json_loads(ROOT / ".zenodo.json")
    lic = (ROOT / "LICENSE").read_text(encoding="utf-8")
    lic_cc = (ROOT / "LICENSE-text").read_text(encoding="utf-8")
    gitattr = (ROOT / ".gitattributes").read_text(encoding="utf-8")

    _require("Apache License" in lic and "Version 2.0" in lic, "LICENSE must be Apache-2.0")
    _require("Attribution 4.0 International" in lic_cc, "LICENSE-text must be CC BY 4.0")
    for tok in ("* text=auto eol=lf", "*.py text eol=lf", "*.rs text eol=lf", "*.json text eol=lf", "*.pdf binary"):
        _require(tok in gitattr, f"Missing {tok!r} in .gitattributes")

    for tok in (
        "Won Chul Yang",
        "0009-0004-6447-2688",
        "wcy0969@gmail.com",
        "odd-carrier-cover-ratios-ext",
        "`1.0.0`",
        "2026-12-16",
        "10.5281/zenodo.25284190",
        "10.5281/zenodo.25221839",
        "10.5281/zenodo.25221840",
        "0bea9a9",
        "10.5281/zenodo.25179277",
        "10.5281/zenodo.25179276",
        "10.5281/zenodo.21887403",
        "10.5281/zenodo.22069704",
        "7^{725764}",
        "3^{3154174}",
        "1{,}407{,}867",
        "1{,}870{,}942",
        "2{,}037{,}473 > 1{,}407{,}873",
        "4{,}999{,}239 > 1{,}870{,}949",
        "1.402",
        "conservatively retained",
        "eval_monomap_small",
        "private per-run temporary directory",
        ".gitattributes",
        "usize::MAX",
        "Roadmap Only",
        "rust_source_sha256",
        "--require-pdf",
        "pdfinfo",
        "K_7 + 5",
        "cross-version consistency replay",
        "93.1%",
        "B^j S_{\\mathrm{class}}",
        "S_{\\mathrm{small}}",
        "seven newly resolved finite pairs",
        "D_{12}(2)",
        "3^{6000}",
        "171228",
        "16,164",
        "76,191.192",
        "18/18",
        "python -O",
        "os.path.samefile",
        "n12_k6_ntt.rs:3580-3589",
    ):
        _require(tok in readme, f"Missing required token {tok!r} in README.md")
    for sha in EXPECTED_RUST_SHAS.values():
        _require(sha in readme, f"Missing Rust SHA {sha} in README.md")

    for tok in (
        "version: 1.0.0",
        "date-released: 2026-12-16",
        "0009-0004-6447-2688",
        "odd-carrier-cover-ratios-ext",
        "Apache-2.0",
        "CC-BY-4.0",
        "10.5281/zenodo.25284190",
        "10.5281/zenodo.25221840",
        "0bea9a993589979a2d8fcb80ef0ff3d8a49c5bbd",
        "10.5281/zenodo.25179277",
        "10.5281/zenodo.21887403",
        "10.5281/zenodo.22069704",
    ):
        _require(tok in cff, f"Missing required token {tok!r} in CITATION.cff")

    cff_ref_cnt = validate_citation_cff_references(cff)
    _require(zen["upload_type"] == "software", ".zenodo.json upload_type")
    _require(zen["version"] == "1.0.0", ".zenodo.json version")
    _require(zen["publication_date"] == "2026-12-16", ".zenodo.json publication_date")
    _require(zen["license"] == "apache-2.0", ".zenodo.json license")
    _require(zen["creators"][0]["orcid"] == "0009-0004-6447-2688", ".zenodo.json ORCID")
    zdesc = str(zen.get("description", ""))
    for ztok in (
        "seven newly closed finite pairs",
        "from 16 to 9",
        "D_{12}(2) not in Z",
        "cross-version consistency replay",
        "93.1%",
        "3^{6000} * 5^{171228}",
        "16,164",
        "18/18",
        "(12, 1), (12, 3..5)",
    ):
        _require(ztok in zdesc, f"Missing required token {ztok!r} in .zenodo.json description")
    _require("independent cross-engine" not in zdesc, ".zenodo.json must not claim k=11 is independent cross-engine")
    rel_cnt = validate_related_identifiers(
        ".zenodo.json", zen["related_identifiers"], EXPECTED_ZENODO_RELATED_IDENTIFIERS
    )
    return {
        "related_identifiers_verified": rel_cnt,
        "cff_references_verified": cff_ref_cnt,
        "dual_license": "Apache-2.0 + CC-BY-4.0",
    }


def _kk_shadow(m: int, r: int) -> int:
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


def _pow_pe_safe(pe: dict[int, int]) -> int:
    """Multiply p**e while refusing any isolated A(1, m) = 3^{2^{m-1}} for m >= 9."""
    _require(pe != {3: 256}, "Refusing to form A(1, 9) = 3^256")
    res = 1
    for p, e in pe.items():
        if e:
            res *= pow(p, e)
    return res


def validate_t_direct_witness(sw: dict[str, Any]) -> None:
    """Validate the 63-member 4-set strictness witness separating T_direct from T_new at (10, 2)."""
    _require(isinstance(sw, dict), "T_direct strictness_witness must be a dict")
    members = sw.get("members")
    _require(isinstance(members, list) and len(members) == 63, "T_direct witness must have 63 members")
    _require(sw.get("i") == 63, "T_direct witness i != 63")
    masks: list[int] = []
    for mem in members:
        _require(
            isinstance(mem, list)
            and len(mem) == 4
            and all(isinstance(x, int) and not isinstance(x, bool) and 0 <= x < 10 for x in mem),
            f"Malformed T_direct witness member: {mem!r}",
        )
        _require(len(set(mem)) == 4, f"Duplicate vertex in T_direct witness member: {mem!r}")
        masks.append(sum(1 << x for x in mem))
    _require(len(set(masks)) == 63, "Duplicate 4-subset in T_direct witness")
    for i_a in range(63):
        for i_b in range(i_a + 1, 63):
            _require((masks[i_a] & masks[i_b]) != 0, "T_direct witness is not intersecting")
    shadow5 = {mk | (1 << v) for mk in masks for v in range(10) if not ((mk >> v) & 1)}
    h_wit = len(shadow5)
    v3_wit = 6144 - 32 * 63 + 16 * h_wit
    l5_wit = 496 * 63 - 120 * h_wit
    _require(h_wit == 126 and sw.get("h") == 126, f"T_direct witness h mismatch: {h_wit}")
    _require(v3_wit == 6144 and sw.get("v3") == 6144, f"T_direct witness v3 mismatch: {v3_wit}")
    _require(l5_wit == 16_128 and sw.get("L5") == 16_128, f"T_direct witness L5 mismatch: {l5_wit}")
    _require(v3_wit >= 6000 and 15_966 < l5_wit <= 16_164, "T_direct witness does not separate T_direct vs T_new")


def check_new_v1_artifacts_and_runtime_guards() -> dict[str, object]:
    """Gate 9: Live verification of D_{12}(2) mod 11, sharp bounds, 18 p=5 checksums, and python -O guards."""
    # 1. D_{12}(2) not in Z (results_n12_k2_mod11.json)
    d12_2 = strict_json_loads(DATA_DIR / "results_n12_k2_mod11.json")
    _require(d12_2.get("proved_D12_2_not_in_Z") is True and d12_2.get("pair") == [12, 2], "D_{12}(2) header")
    ar = d12_2["arithmetic"]
    for m in range(2, 12):
        pe_m = a_block_prime_powers(2, m)
        am = (pow(3, pe_m.get(3, 0) % 10, 11) * pow(5, pe_m.get(5, 0) % 10, 11)) % 11
        _require(ar["a_m_mod_11"][str(m)] == am, f"D_{{12}}(2) a_{m} mod 11 mismatch")
    pe11 = a_block_prime_powers(2, 11)
    a11_121 = (pow(3, pe11[3] % 110, 121) * pow(5, pe11[5] % 110, 121)) % 121
    _require((a11_121 + 24) % 121 == 33 and ar["a11_plus_24_mod_121"] == 33, "a_11 + 24 mod 121")
    _require(math.gcd(pow(3, pe11[3], 24) * pow(5, pe11[5], 24), 24) == 3 and ar["v11_m_prime"] == 1, "v_11(M')")
    d_act = 1
    for m in range(2, 11):
        d_act = (d_act * pow(ar["a_m_mod_11"][str(m)], math.comb(11, m - 1), 11)) % 11
    _require(d_act == 4 and ar["d_act_mod_11"] == 4, "d_act(12, 2) mod 11")

    # Live Z_11 union {inf} orbit counts and non-SI 5-orbit containment check
    cyc_mask = (1 << 11) - 1
    orbs_by_m: dict[int, list[tuple[int, tuple[int, ...], bool]]] = {}
    for m in (3, 4, 5):
        seen: set[int] = set()
        lst: list[tuple[int, tuple[int, ...], bool]] = []
        for comb in itertools.combinations(range(12), m):
            mk = sum(1 << x for x in comb)
            if mk in seen:
                continue
            rots = tuple(
                (mk & ~cyc_mask) | ((((mk & cyc_mask) << sh) | ((mk & cyc_mask) >> (11 - sh))) & cyc_mask)
                for sh in range(11)
            )
            _require(len(set(rots)) == 11, f"Orbit size != 11 at layer {m}")
            seen.update(rots)
            rep = min(rots)
            lst.append((rep, rots, all((rep & r) != 0 for r in rots)))
        orbs_by_m[m] = lst
    _require(
        [(len(orbs_by_m[m]), sum(1 for o in orbs_by_m[m] if o[2])) for m in (3, 4, 5)]
        == [(20, 5), (45, 25), (72, 67)],
        "D_{12}(2) orbit counts mismatch",
    )
    si_low = [o for m in (3, 4) for o in orbs_by_m[m] if o[2]]
    for rep5, _, is_si in orbs_by_m[5]:
        if not is_si:
            for _, rots_l, _ in si_low:
                _require(not any((rep5 & r) == r for r in rots_l), "Non-SI 5-orbit contained SI lower orbit")

    ma = d12_2["method_a_independence_polynomial"]
    _require(ma["inf_only_lower_configs"] == 1_048_576 and ma["inf_only_nonzero_poly_evals"] == 955_908, "Method A r0")
    _require(ma["inf_only_sum_mod_11"] == 6 and ma["one_avoiding_inf_lower_configs"] == 10, "Method A sums")
    _require(ma["one_avoiding_inf_sum_mod_11"] == 8 and ma["d_inact_mod_11"] == 3, "Method A total")
    mb = d12_2["method_b_centered_orbit_cancellation"]
    exp_b_res = {str(i): v for i, v in enumerate((3, 0, 8, 4, 3, 5, 2, 10, 8, 7, 7, 5, 7))}
    _require(mb["centered_5_orbits_count"] == 30 and mb["residue_mod_11_by_avoiding_inf_size"] == exp_b_res, "Method B")
    _require(sum(exp_b_res.values()) % 11 == 3 and mb["d_inact_mod_11"] == 3, "Method B sum")
    _require(d12_2["conclusion"]["delta_mod_11"] == 10 and d12_2["toy_sanity_checks"]["all_exact_match"] is True, "Concl")

    # 2. Sharp bounds & regressions (results_r25_sharp_bounds.json)
    sb = strict_json_loads(DATA_DIR / "results_r25_sharp_bounds.json")
    di = sb["degree_independent_criterion"]
    _require(di["total_randomized_cases"] >= 3_000 and di["all_passed"] is True, "Degree-indep count")
    _require((35 - 9 * ((pow(17, -1, 9) * 35) % 9)) % 81 == 26, "Strict example R != 26")
    _require((8 * 35 - 9 * 35) % 81 == 46 and 127 % 81 == 46 and 64 <= 127 <= 192, "Strict example R_trunc")
    rng = random.Random(20261217)
    for _ in range(200):
        c_v, b_v, t_v = rng.randint(1, 30), rng.randint(2, 60), rng.randint(3, 500)
        mp_v = c_v + b_v
        if math.gcd(mp_v, t_v) != 1:
            continue
        q_v, s_sm = rng.randint(1, 50), rng.randint(-100, 100)
        s_v = mp_v * q_v
        s_bg = s_v - s_sm - rng.randint(-5, 5) * t_v
        l_v = t_v // math.gcd(b_v, t_v)
        z_v = s_v + rng.randint(-10, 10) * l_v
        _require((s_bg - b_v * ((pow(mp_v, -1, l_v) * z_v) % l_v)) % t_v == (c_v * q_v - s_sm) % t_v, "DI trial")

    s10 = sb["sharp_n10_k1_obstruction"]
    t5_1 = 2 * (3**16) - 1
    w4_1 = 3**8 - 1
    x10 = 2 * _pow_pe_safe({3: 5888}) * pow(t5_1, 126)
    q_hi, q_lo = x10 - 1, x10 - (x10 >> 400) - 2
    _require(q_lo.bit_length() == q_hi.bit_length() == 12_655 == s10["Q_bit_length"], "(10,1) Q bits")
    _require(_kk_shadow(8, 6) == 26 and _kk_shadow(10, 6) == 33, "(10,1) KK")
    j8 = _pow_pe_safe({3: 6144 - 32 * 8 + 16 * 26}) * pow(t5_1, 126 - 26)
    j7 = _pow_pe_safe({3: 6144 - 32 * 7 + 16 * 42}) * pow(t5_1, 126 - 42)
    _require(j8.bit_length() == 12_628 and j8 < q_lo and q_hi < j7, "(10,1) J threshold 8")
    f10 = _pow_pe_safe({3: 6144 - 32 * 10 + 16 * 33}) * pow(t5_1, 126 - 33) * pow(w4_1, 10)
    f9 = _pow_pe_safe({3: 6144 - 32 * 9 + 16 * 54}) * pow(t5_1, 126 - 54) * pow(w4_1, 9)
    _require(q_lo // f10 == q_hi // f10 == 399 and f9 // q_hi == f9 // q_lo == 336, "(10,1) F threshold 10")
    _require(math.gcd(w4_1, (pow(3, 256, w4_1) + 20) % w4_1) == 1, "(10,1) gcd(w4, M')")

    td = sb["n10_k2_t_direct_and_f10"]
    _require(td["T_direct_exponents"] == {"3": 6000, "5": 171_228} and td["five_adic_cutoff"] == 16_164, "T_direct")
    pe_a5_2 = a_block_prime_powers(2, 5)
    t5_2 = 2 * _pow_pe_safe(pe_a5_2) - 1
    rhs_td = 2 * pow(t5_2, 126)
    lhs_td = _pow_pe_safe({3: 112, 5: 16_475})
    lhs_tm = _pow_pe_safe({3: 112, 5: 16_474})
    _require(lhs_td > rhs_td and lhs_tm * ((1 << 400) + 2) < rhs_td * (1 << 400), "T_direct exact power check")
    _require(td["log2_T_direct_50dec"].startswith("407088.8788357"), "log2 T_direct")
    _require(td["log2_q_max_tight_50dec"].startswith("407087.4348685"), "log2 q_tight")
    _require(td["grouped_identity_coeffs_r_u_f"] == [1536, 256, 32] and td["kk_max_V"] == 120, "T_direct KK")
    kk_best = max(
        32 * u + 64 * r - 8 * _kk_shadow(r, 7) - 16 * _kk_shadow(u, 6)
        for r in range(57 // 6 + 1)
        for u in range(_kk_shadow(r, 7), 57 - 6 * r + 1)
    )
    _require(kk_best == 120 and td["edge_sector_min_L5"] == 22_192, "T_direct live KK/edge")
    validate_t_direct_witness(td["strictness_witness"])
    f10_rec = td["M_prime_10_2_F10"]
    _require(f10_rec["log2_N0_DLOG_1e6_bracket"] == ["76191.158264", "76191.191159"], "F10 bracket")
    _require(f10_rec["outward_3dec_upper_bound"] == "76191.192", "F10 outward 3-dec")

    p5r = sb["p5_red_sum_regression"]
    _require(p5r["checksum_comparisons_total"] == 18 and p5r["checksum_comparisons_matched"] == 18, "p=5 count")
    _require(int(p5r["montgomery_selftest_trials"]) >= 50, "Montgomery self-test count")
    d4_ref = strict_json_loads(DATA_DIR / "results_n11_k4.json")
    d6_ref = strict_json_loads(DATA_DIR / "results_n12_k6.json")
    for sl in p5r["slices"]:
        _require(sl["matches_frozen"] is True, f"p=5 slice failed: {sl}")
        if sl["pair"] == [11, 4]:
            exp_ck = [ch[f"b{sl['level_j']}_red_ck"] for ch in d4_ref[sl["modulus"]]["channels"] if ch["p"] == 5][0]
        else:
            exp_ck = [ch["e_s_red_ck"] for ch in d6_ref[sl["modulus"]]["channels"] if ch["p"] == 5][0]
        _require(sl["checksums"] == exp_ck, f"p=5 slice mismatch vs frozen JSON: {sl}")

    vm = sb["vandermonde_order_f01"]
    _require(vm["cases_verified"] == 25 and vm["a4_h5_order"] == 64, "F01 header")
    for a_v in range(1, 6):
        mod_a = 1 << a_v
        for h_v in range(2, 7):
            exp_ord = 1 << (a_v + (h_v - 1).bit_length() - 1)
            got_ord = next(m for m in range(1, exp_ord + 1) if all(math.comb(m, j) % mod_a == 0 for j in range(1, h_v)))
            _require(got_ord == exp_ord and vm["orders"][f"a{a_v}_h{h_v}"] == exp_ord, f"F01 a={a_v} h={h_v}")
    _require(all(math.comb(64, j) % 16 == 0 for j in range(1, 5)), "16 | binom(64, 1..4)")

    # 3. Runtime python -O rejection & os.path.samefile guards across all 10 src/*.py scripts
    no_assert_scripts = {
        "prove_n11_k4.py",
        "prove_n12_k6.py",
        "prove_n12_k7_to_k10.py",
        "verify_p17_exceptional_orbits.py",
        "verify_n12_k2_mod11.py",
        "verify_r25_sharp_bounds.py",
    }
    for fn in EXPECTED_PY_FILES:
        py_p = SRC_DIR / fn
        txt = py_p.read_text(encoding="utf-8")
        _require("os.path.samefile" in txt, f"Missing os.path.samefile guard in src/{fn}")
        if fn in no_assert_scripts:
            tree = ast.parse(txt, filename=fn)
            _require(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), f"Remaining assert in src/{fn}")
        proc = subprocess.run([sys.executable, "-O", "-B", str(py_p), "--help"], capture_output=True, text=True)
        _require(
            proc.returncode != 0 and "RuntimeError" in proc.stderr,
            f"src/{fn} did not reject python -O (rc={proc.returncode})",
        )

    return {
        "D12_2_delta_mod_11": 10,
        "sharp_10_1_thresholds": [8, 10],
        "T_direct_cutoff": 16_164,
        "p5_red_checksums_matched": 18,
        "vandermonde_orders_checked": 25,
        "python_O_rejected_scripts": len(EXPECTED_PY_FILES),
    }


def run_all_gates(*, require_pdf: bool = False, denylist_file: Path | None = None) -> dict[str, Any]:
    return {
        "gate0_hygiene": check_hygiene_and_firewalls(require_pdf=require_pdf, denylist_file=denylist_file),
        "gate1_manifest": check_manifest(),
        "gate2_n12_closures": check_n12_closures(),
        "gate3_n11_k4_closure": check_n11_k4_closure(),
        "gate4_structural": check_structural_theorems_and_formulas(),
        "gate5_combinatorial": check_combinatorial_crosschecks(),
        "gate6_sharpenings": check_sharpenings_and_parity(),
        "gate7_theorem6_p17": check_theorem6_p17_exceptional_orbits(),
        "gate8_metadata": check_root_metadata(),
        "gate9_v1_artifacts_and_guards": check_new_v1_artifacts_and_runtime_guards(),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Standalone verification gate for CAR-O03 Companion Release 25.")
    parser.add_argument(
        "--require-pdf",
        action="store_true",
        help="Fail closed if paper/paper.pdf is missing (otherwise scanned iff present).",
    )
    parser.add_argument(
        "--denylist-file",
        type=Path,
        default=None,
        help="Optional external file with newline-separated lowercase substrings to reject during Gate 0.",
    )
    args = parser.parse_args(argv)
    t0 = time.perf_counter()
    print("=" * 76, flush=True)
    print("CAR-O03 COMPANION RELEASE 25 (v1.0.0) STANDALONE GATE (ZERO src/ IMPORTS)", flush=True)
    print("=" * 76, flush=True)
    steps = (
        (
            "gate0_hygiene",
            lambda: check_hygiene_and_firewalls(require_pdf=args.require_pdf, denylist_file=args.denylist_file),
        ),
        ("gate1_manifest", check_manifest),
        ("gate2_n12_closures", check_n12_closures),
        ("gate3_n11_k4_closure", check_n11_k4_closure),
        ("gate4_structural", check_structural_theorems_and_formulas),
        ("gate5_combinatorial", check_combinatorial_crosschecks),
        ("gate6_sharpenings", check_sharpenings_and_parity),
        ("gate7_theorem6_p17", check_theorem6_p17_exceptional_orbits),
        ("gate8_metadata", check_root_metadata),
        ("gate9_v1_artifacts_and_guards", check_new_v1_artifacts_and_runtime_guards),
    )
    for k, fn in steps:
        ts = time.perf_counter()
        v = fn()
        print(f"[{k} PASS] ({time.perf_counter() - ts:.2f}s) {v}", flush=True)
    print(f"\nALL 10 INDEPENDENT VERIFICATION GATES PASSED in {time.perf_counter() - t0:.2f}s!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
