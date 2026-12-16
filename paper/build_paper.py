#!/usr/bin/env python3
"""Deterministic temp-dir LaTeX build and publication gate for paper.tex."""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True

PAPER_DIR = Path(__file__).resolve().parent
REPO_ROOT = PAPER_DIR.parent.resolve()
SOURCE_FILES = (
    "paper.tex",
    "references.bib",
    "sections/00_title_abstract.tex",
    "sections/01_introduction.tex",
    "sections/02_degree_d_criterion.tex",
    "sections/03_closures_n11_n12.tex",
    "sections/04_structural_theorems.tex",
    "sections/05_exceptional_orbits_p17.tex",
    "sections/06_feasibility_and_open_problems.tex",
    "sections/A_artifact_map.tex",
)
STALE_SUFFIXES = (
    ".aux", ".log", ".bbl", ".blg", ".out", ".toc", ".fls", ".fdb_latexmk", ".tmp", ".part", ".png", ".synctex",
)
RE_OVERFULL = re.compile(r"Overfull \\[hv]box")
RE_LATEX_WARN = re.compile(r"^(?:LaTeX|Package [^\n]+) Warning:", re.M)
RE_UNDEF_REF = re.compile(r"LaTeX Warning: Reference .* undefined|There were undefined references")
RE_UNDEF_CITE = re.compile(r"LaTeX Warning: Citation .* undefined|There were undefined citations")
RE_MULT_LABEL = re.compile(r"There were multiply-defined labels|LaTeX Warning: Label .* multiply defined")
RE_RERUN = re.compile(r"Label\(s\) may have changed|Rerun to get cross-references right")
RE_BIB_WARN = re.compile(r"Warning--|I couldn't open|I found no|error message|There (?:was|were) \d+ error", re.I)
SOURCE_DATE_EPOCH = "1796860800"


def check_lf_and_clean_tree() -> None:
    """Verify LF-only encoding across paper/ and zero stale build artifacts or caches."""
    for p in PAPER_DIR.rglob("*"):
        if p.is_dir():
            if p.name in {"__pycache__", ".ruff_cache", ".pytest_cache"}:
                raise RuntimeError(f"Prohibited cache directory in paper/: {p}")
            continue
        if p.suffix in STALE_SUFFIXES:
            raise RuntimeError(f"Stale build artifact in paper/: {p}")
        if p.suffix == ".pdf" and p.name != "paper.pdf":
            raise RuntimeError(f"Unexpected PDF in paper/: {p}")
        if p.suffix in {".tex", ".bib", ".py", ".json"} and b"\r" in p.read_bytes():
            raise RuntimeError(f"CR byte detected in {p}")


def check_pdf_fonts(pdf_path: Path) -> None:
    """Verify all PDF fonts are embedded and no Type 3 font appears."""
    proc = subprocess.run(
        ["pdffonts", str(pdf_path)], capture_output=True, encoding="utf-8", errors="replace", check=True
    )
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    if len(lines) < 3:
        raise RuntimeError(f"Unexpected pdffonts output:\n{proc.stdout}")
    for ln in lines[2:]:
        if "Type 3" in ln:
            raise RuntimeError(f"Prohibited Type 3 font in PDF: {ln}")
        cols = ln.split()
        # Rightmost pdffonts columns: ... emb sub uni obj id
        if len(cols) < 7 or cols[-5] != "yes" or cols[-4] not in ("yes", "no") or cols[-3] not in ("yes", "no"):
            raise RuntimeError(f"Unembedded or malformed font entry in PDF: {ln}")


def check_pdf_metadata(pdf_bytes: bytes) -> None:
    """Reject creation dates, trailer IDs, and host paths in the PDF bytes."""
    for token in (b"/CreationDate", b"/ModDate", b"/ID ["):
        if token in pdf_bytes:
            raise RuntimeError(f"Reproducibility token {token!r} present in PDF")
    lowered = pdf_bytes.lower()
    sep = b"\\"
    fragments = (
        b"d:" + sep + b"etc",
        b"c:" + sep + b"users",
        b"d:" + b"/etc",
        b"c:" + b"/users",
        b"/ho" + b"me/",
        sep + b"app" + b"data" + sep,
    )
    for token in fragments:
        if token in lowered:
            raise RuntimeError(f"Host path fragment {token!r} present in PDF")


def compile_once_in_temp(stage: Path) -> tuple[bytes, str, str, int]:
    """Copy sources into stage, compile reproducibly to .aux convergence, return (pdf, log, blg, pages)."""
    for rel in SOURCE_FILES:
        src = PAPER_DIR / rel
        if not src.is_file():
            raise FileNotFoundError(f"Missing required source file: {src}")
        dst = stage / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)

    env = dict(os.environ)
    env["SOURCE_DATE_EPOCH"] = SOURCE_DATE_EPOCH
    env["FORCE_SOURCE_DATE"] = "1"
    env["TZ"] = "UTC"

    def run_cmd(cmd: list[str]) -> None:
        res = subprocess.run(cmd, cwd=stage, env=env, capture_output=True, encoding="utf-8", errors="replace")
        if res.returncode != 0:
            raise RuntimeError(
                f"Command {' '.join(cmd)} failed ({res.returncode}):\n{res.stdout[-3000:]}\n{res.stderr[-2000:]}"
            )

    pdflatex = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "paper.tex"]
    run_cmd(pdflatex)
    run_cmd(["bibtex", "paper"])
    aux_prev = ""
    for _pass in range(5):
        run_cmd(pdflatex)
        aux_now = hashlib.sha256((stage / "paper.aux").read_bytes()).hexdigest()
        log_txt = (stage / "paper.log").read_text(encoding="utf-8", errors="replace")
        if aux_now == aux_prev and not RE_RERUN.search(log_txt):
            break
        aux_prev = aux_now
    else:
        raise RuntimeError("LaTeX cross-references failed to stabilize within 5 passes")

    log_txt = (stage / "paper.log").read_text(encoding="utf-8", errors="replace")
    blg_txt = (stage / "paper.blg").read_text(encoding="utf-8", errors="replace")
    if RE_OVERFULL.search(log_txt):
        cur_file = "paper.tex"
        file_hits: list[str] = []
        for ln in log_txt.splitlines():
            for fm in re.finditer(r"\((?:\./)?(sections/[^)\s]+\.tex)", ln):
                cur_file = fm.group(1)
            if RE_OVERFULL.search(ln):
                file_hits.append(f"[{cur_file}] {ln}")
        raise RuntimeError("Overfull box detected:\n" + "\n".join(file_hits[:30]))
    if RE_UNDEF_REF.search(log_txt) or RE_UNDEF_CITE.search(log_txt) or RE_MULT_LABEL.search(log_txt):
        raise RuntimeError("Undefined references/citations or multiply-defined labels in paper.log")
    latex_warns = [ln for ln in log_txt.splitlines() if RE_LATEX_WARN.match(ln)]
    if latex_warns:
        raise RuntimeError("Unexpected LaTeX Warning(s) in paper.log:\n" + "\n".join(latex_warns[:20]))
    if RE_BIB_WARN.search(blg_txt):
        raise RuntimeError(f"BibTeX warnings/errors in paper.blg:\n{blg_txt}")

    pdf_path = stage / "paper.pdf"
    check_pdf_fonts(pdf_path)
    pdf_bytes = pdf_path.read_bytes()
    check_pdf_metadata(pdf_bytes)
    info = subprocess.run(
        ["pdfinfo", str(pdf_path)], capture_output=True, encoding="utf-8", errors="replace", check=True
    ).stdout
    m_pages = re.search(r"^Pages:\s*(\d+)", info, re.M)
    pages = int(m_pages.group(1)) if m_pages else 0
    return pdf_bytes, log_txt, blg_txt, pages


def _is_same_or_inside_repo(candidate: Path) -> bool:
    """Return True if candidate equals or lies beneath REPO_ROOT (checking os.path.samefile on existing ancestors)."""
    repo = REPO_ROOT.resolve()
    resolved = candidate.resolve(strict=False)
    if resolved == repo or repo in resolved.parents:
        return True
    for anc in (candidate, *candidate.parents, resolved, *resolved.parents):
        if anc.exists():
            try:
                if os.path.samefile(anc, repo):
                    return True
            except OSError:
                pass
    return False


def ensure_outside_repo(candidate: Path, label: str) -> Path:
    """Reject any path inside or equal to REPO_ROOT and return its resolved Path."""
    if _is_same_or_inside_repo(candidate):
        raise RuntimeError(f"{label} must lie strictly outside the repository root ({REPO_ROOT}): {candidate}")
    return candidate.resolve(strict=False)


def _same_existing_file(a: Path, b: Path) -> bool:
    """Return True iff both paths exist and refer to the same underlying file."""
    if not (a.exists() and b.exists()):
        return False
    try:
        return os.path.samefile(a, b)
    except OSError:
        return False


def resolve_lint_script(cli_arg: str | None) -> Path | None:
    """Locate an optional external prose linter via --lint-script or PAPER_LINT_SCRIPT."""
    raw = cli_arg or os.environ.get("PAPER_LINT_SCRIPT")
    if not raw:
        return None
    cand = Path(raw)
    if not cand.is_file():
        raise FileNotFoundError(f"Configured lint script not found: {cand}")
    return cand


def main() -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Build paper.pdf reproducibly inside ephemeral system temporary directories. "
            "The repository source tree is never modified during --check-only or dry-run execution."
        )
    )
    parser.add_argument("--lint-script", default=None, help="Optional path to lint_paper_prose.py")
    parser.add_argument(
        "--skip-lint",
        action="store_true",
        help=(
            "Skip the prose linter. In build mode this acts as a dry run (paper.pdf is not written). "
            "When combined with --check-only, the existing paper.pdf is still verified byte-for-byte."
        ),
    )
    parser.add_argument(
        "--allow-unlinted-publish",
        action="store_true",
        help="Allow publishing paper.pdf when no external lint script is configured (ignored if --skip-lint is set).",
    )
    parser.add_argument(
        "--check-only",
        action="store_true",
        help=(
            "Leave the repository strictly read-only and verify unconditionally that the reproducible dual build "
            "matches the existing paper.pdf byte-for-byte. Uses ephemeral system temporary directories for LaTeX "
            "compilation and missing-file mutation fixtures. Cannot be combined with --log-copy."
        ),
    )
    parser.add_argument(
        "--log-copy",
        default=None,
        help="Optional path outside the repository receiving a copy of paper.log (rejected with --check-only).",
    )
    args = parser.parse_args()

    if args.check_only and args.log_copy:
        raise SystemExit("[FAIL] --log-copy cannot be combined with --check-only (no persistent writes allowed).")
    if args.log_copy:
        ensure_outside_repo(Path(args.log_copy), "--log-copy target")
    ensure_outside_repo(Path(tempfile.gettempdir()), "Temporary build base directory")

    check_lf_and_clean_tree()

    # Gate 1: positional numbers + mutation self-test
    subprocess.run(
        [sys.executable, "-B", "-X", "utf8", str(PAPER_DIR / "verify_paper_numbers.py"), "--mutation-test"],
        check=True,
    )

    lint_script = None if args.skip_lint else resolve_lint_script(args.lint_script)

    # Gate 2: dual deterministic temp-dir builds
    with tempfile.TemporaryDirectory(prefix="r25_build1_") as d1, tempfile.TemporaryDirectory(
        prefix="r25_build2_"
    ) as d2:
        stage1 = ensure_outside_repo(Path(d1), "Temporary build directory 1")
        stage2 = ensure_outside_repo(Path(d2), "Temporary build directory 2")
        p1_bytes, _log1, _blg1, pages1 = compile_once_in_temp(stage1)
        p2_bytes, _log2, _blg2, pages2 = compile_once_in_temp(stage2)
        h1 = hashlib.sha256(p1_bytes).hexdigest()
        h2 = hashlib.sha256(p2_bytes).hexdigest()
        if h1 != h2 or pages1 != pages2:
            raise RuntimeError(f"Non-deterministic PDF build: {h1} ({pages1}p) vs {h2} ({pages2}p)")

        if args.skip_lint:
            print("[INFO] --skip-lint active; skipping prose lint.")
        elif lint_script is None:
            print(
                "[INFO] External prose linter not configured (pass --lint-script or set PAPER_LINT_SCRIPT); "
                "skipping prose lint."
            )
        else:
            lint_proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-X",
                    "utf8",
                    str(lint_script),
                    str(PAPER_DIR),
                    "--strict",
                    "--log",
                    str(Path(d1) / "paper.log"),
                    "--pdf",
                    str(Path(d1) / "paper.pdf"),
                ],
                capture_output=True,
                encoding="utf-8",
                errors="replace",
            )
            if lint_proc.stdout.strip():
                print(lint_proc.stdout.strip())
            if lint_proc.stderr.strip():
                print(lint_proc.stderr.strip(), file=sys.stderr)
            if lint_proc.returncode != 0:
                raise RuntimeError(f"lint_paper_prose.py failed ({lint_proc.returncode})")

        pdf_out = PAPER_DIR / "paper.pdf"
        if args.log_copy:
            log_dst = ensure_outside_repo(Path(args.log_copy), "--log-copy target")
            log_src = stage1 / "paper.log"
            if _same_existing_file(log_dst, pdf_out):
                raise RuntimeError(f"--log-copy target aliases paper.pdf: {log_dst}")
            if _same_existing_file(log_dst, log_src):
                raise RuntimeError(f"--log-copy target aliases temporary paper.log: {log_dst}")
            log_dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(log_src, log_dst)
        if args.check_only:
            if not pdf_out.is_file():
                raise FileNotFoundError(f"Missing published PDF for --check-only: {pdf_out}")
            h_disk = hashlib.sha256(pdf_out.read_bytes()).hexdigest()
            if h_disk != h1:
                raise RuntimeError(f"Published paper.pdf differs from reproducible build: disk={h_disk} vs built={h1}")
        elif args.skip_lint or (lint_script is None and not args.allow_unlinted_publish):
            reason = "--skip-lint" if args.skip_lint else "no lint script configured"
            print(f"[DRY-RUN] {reason}; paper.pdf not published ({pages1} pages, sha256={h1})")
            check_lf_and_clean_tree()
            return 0
        else:
            tmp_out = PAPER_DIR / "paper.pdf.part"
            tmp_out.write_bytes(p1_bytes)
            os.replace(tmp_out, pdf_out)

    check_lf_and_clean_tree()
    print(f"[PASS] Reproducible build: {pages1} pages, sha256={h1}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
