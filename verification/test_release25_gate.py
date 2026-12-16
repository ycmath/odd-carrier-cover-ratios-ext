#!/usr/bin/env python3
"""Pytest release gate for CAR-O03 Companion Release 25 (v1.0.0).

Pure Python stdlib only (no third-party imports, zero imports from src/).
Run cleanly with zero cache directories:
    ruff check --no-cache .
    python -B -m pytest -p no:cacheprovider -v verification/test_release25_gate.py
"""

from __future__ import annotations

import ast
import copy
import subprocess
import sys
import tempfile
from decimal import Decimal
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[1]
VERIF_DIR = ROOT / "verification"
if str(VERIF_DIR) not in sys.path:
    sys.path.insert(0, str(VERIF_DIR))

import verify_release25_gate as v25  # noqa: E402


def _assert_rejected(fn: Any, label: str) -> None:
    try:
        fn()
    except AssertionError:
        return
    raise AssertionError(f"Negative mutation {label!r} was unexpectedly accepted!")


def test_verification_scripts_have_zero_src_imports() -> None:
    """Enforce zero imports from src/ and pure-stdlib hygiene across verification/."""
    for fn in ("verify_release25_gate.py", "test_release25_gate.py"):
        py_path = VERIF_DIR / fn
        v25.check_python_ast_and_non_mat(py_path, forbid_src_imports=True)
        tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=fn)
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                assert all(a.name.split(".")[0] != "src" for a in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                assert node.module.split(".")[0] != "src"


def test_hygiene_firewalls_zero_exemptions_and_pdf() -> None:
    """Gate 0: LF-only, zero caches/binaries, zero-exemption vendor/host scan, Homonym Firewall."""
    res = v25.check_hygiene_and_firewalls(require_pdf=False)
    assert res["cr_bytes"] == 0
    assert res["caches_and_binaries"] == 0
    assert res["python_scripts_audited"] == 14  # 10 src + 2 verification + 2 paper
    assert res["rust_engines_audited"] == 3
    assert int(res["text_files_scanned_zero_exemptions"]) >= 29


def test_homonym_regex_and_token_scanner_mutations() -> None:
    """Negative/positive tests for braced D_{...} regex, Windows drive paths, and split vendor tokens."""
    for bad in ("D_{11}", "D_{12}", "D_{n}", "D_{25+1156j}", "D_n", "D_12", "$D_{11}$", "D_{12}."):
        assert v25.BARE_DN_STRICT_RE.findall(bad) != [], f"Missed bare ratio: {bad!r}"
    for good in ("D_{12}(k)", "D_{11}(4)", "D_n(k)", "D_{25+1156j}(2)", "D_9(1)"):
        assert v25.BARE_DN_STRICT_RE.findall(good) == [], f"False positive on valid ratio: {good!r}"

    # Split-literal bad tokens so this file stays clean under zero-exemption scanning.
    bad_samples = (
        ("drive_e_bs", "E:" + "\\foo\\bar"),
        ("drive_z_fs", "Z:" + "/tmp/x"),
        ("drive_d_etc", "d:" + "/etc"),
        ("vendor_v6", "g" + "pt6"),
        ("vendor_q", "Q" + "wen3"),
        ("vendor_concat", "my" + "cla" + "ude"),
    )
    for label, sample in bad_samples:
        _assert_rejected(lambda s=sample, lbl=label: v25._scan_text_tokens(lbl, s), label)

    for ok in (
        "https://doi.org/10.5281/zenodo.25284190",
        "http://example.org/a/b",
        "mailto:wcy0969@gmail.com",
        "doi:10.5281/zenodo.25221839",
        "external-release21-v1.0.0",
    ):
        v25._scan_text_tokens("ok_url", ok)

    # Generic POSIX host-path prefixes rejected
    _assert_rejected(lambda: v25._scan_text_tokens("posix_home", "/ho" + "me/alice"), "posix_home")
    _assert_rejected(lambda: v25._scan_text_tokens("posix_users", "/us" + "ers/alice"), "posix_users")

    # Optional external --denylist-file support (using split-literal dummy token so test file stays clean)
    dummy_tok = "forbidden_" + "sample_" + "xyz"
    with tempfile.TemporaryDirectory(prefix="r25_deny_") as td:
        deny_p = Path(td) / "deny.txt"
        deny_p.write_text(f"# comment\n\n  {dummy_tok.upper()}  \n", encoding="utf-8")
        loaded = v25.load_denylist_file(deny_p)
        assert loaded == (dummy_tok,)
        _assert_rejected(
            lambda: v25._scan_text_tokens("deny_probe", f"prefix {dummy_tok} suffix", extra_tokens=loaded),
            "external_denylist_hit",
        )
        v25._scan_text_tokens("deny_clean", "clean text without match", extra_tokens=loaded)
        _assert_rejected(lambda: v25.load_denylist_file(Path(td) / "missing.txt"), "missing_denylist_file")

    # .log and .out banned from repository
    assert ".log" in v25.BANNED_SUFFIXES and ".out" in v25.BANNED_SUFFIXES


def test_paper_pdf_hygiene_scan() -> None:
    """Fail-closed pdftotext + pdfinfo metadata hygiene scan of paper/paper.pdf."""
    res = v25.check_paper_pdf_hygiene(require_pdf=True)
    assert res["checked"] is True
    assert res["pdfinfo_checked"] is True
    assert int(res["extracted_chars"]) > 0


def test_sha256_manifest_and_rust_provenance() -> None:
    """Gate 1: All 10 JSONs, 3 Rust engines (byte-exact), and 10 Python scripts."""
    res = v25.check_manifest()
    assert res == {
        "data_files_verified": 10,
        "rust_sources_verified": 3,
        "python_scripts_verified": 10,
        "total_manifest_entries": 23,
    }


def test_n12_closures_k6_to_k11() -> None:
    """Gate 2: D_{12}(6..10) + cross-engine D_{12}(11) replay at D_LOG = 100k & 150k."""
    res = v25.check_n12_closures()
    assert res["(12,6)"]["q0_Tstar_1e9p7"] == 668_064_931
    assert res["(12,6)"]["q0_Tprime_1e9p7"] == 389_643_751
    assert res["(12,6)"]["tq_margins"] == [14_129, 8_206]
    assert res["(12,6)"]["tt_margins"] == [733_415, 727_492]
    assert res["(12,10)"]["q0_Tstar_1e9p7"] == 460_468_575
    assert res["(12,10)"]["tt_margins"] == [22_969, 10_521]
    assert res["(12,11)"]["q0_Tstar_1e9p7"] == 342_914_800
    assert res["(12,11)"]["q0_Tprime_1e9p7"] == 960_231_448

    # Negative mutation: breaking k=10 vs k=11 s_big_ck parity on T_prime MUST fail.
    d710 = v25.strict_json_loads(v25.DATA_DIR / "results_n12_k7_to_k10.json")
    r10_bad = copy.deepcopy(d710["verified_by_k"]["10"])
    r11_ok = d710["verified_by_k"]["11"]
    r10_bad["T_prime"]["channels"][0]["s_big_ck"] = [0, 0, 0]
    _assert_rejected(
        lambda: v25.validate_k10_k11_s_big_parity(r10_bad, r11_ok),
        "k10_k11_tprime_sbig_mismatch",
    )

    # F06 negative regression: same-cardinality substitution (11, 0) -> (7, 6) MUST be rejected.
    d6 = v25.strict_json_loads(v25.DATA_DIR / "results_n12_k6.json")
    vp6 = {m: v25.a_block_prime_powers(6, m) for m in range(2, 12)}
    pe_e6 = dict(vp6[11])
    pe_e6[3] -= 1
    t_star6 = {3: 48_300_000, 5: 1_047_000, 7: 13_504_000, 11: 13_902_000, 13: 3_493_000}
    orig_red = copy.deepcopy(d6["gate1a"]["red_classes"])
    v25.validate_n12_red_classes(6, vp6, pe_e6, t_star6, orig_red)
    sub_red = [[7, 6] if pair == [11, 0] else pair for pair in orig_red]
    assert len(sub_red) == 14 and [7, 6] in sub_red and [11, 0] not in sub_red
    _assert_rejected(
        lambda: v25.validate_n12_red_classes(6, vp6, pe_e6, t_star6, sub_red),
        "f06_same_cardinality_red_sub_11_0_to_7_6",
    )
    dup_red = orig_red[:-1] + [orig_red[0]]
    _assert_rejected(
        lambda: v25.validate_n12_red_classes(6, vp6, pe_e6, t_star6, dup_red),
        "f06_duplicate_red_class",
    )


def test_n11_k4_closure() -> None:
    """Gate 3: D_{11}(4) degree-4 hybrid-degree closure at D_LOG = 100k & 150k."""
    res = v25.check_n11_k4_closure()
    assert res["q0_T2_1e9p7"] == 591_553_361
    assert res["q0_T1_1e9p7"] == 531_715_129
    assert res["tq_margins"] == [81_670, 77_398]
    assert res["tt_margins"] == [34_741, 30_469]


def test_gate3_negative_mutations_n12_and_n11() -> None:
    """Adversarial in-memory mutations against channel sets, widths, k_T, endpoints, and signed-sum guard."""
    # n = 12, k = 6 T_star baseline
    d6 = v25.strict_json_loads(v25.DATA_DIR / "results_n12_k6.json")
    exp_n12 = {3: 48_300_000, 5: 1_047_000, 7: 13_504_000, 11: 13_902_000, 13: 3_493_000}
    sm12 = d6["T_star"]
    g6 = d6["gate1a"]
    kw12: dict[str, Any] = {
        "c": 8,
        "d": 2,
        "t_bits_lo": int(g6["t_star_bits_interval"][0]),
        "q_max_bits": int(g6["q_max_loose_upper_bits"]),
        "c_q_shift": 6,
        "s_small_upper_bits": int(g6["s_small_upper_bits"]),
        "is_n11": False,
        "margin_key": "q0_trunc_margin_over_q_max_loose_bits",
    }
    v25.verify_gate3_summary("baseline_n12", sm12, exp_n12, **kw12)

    m_del = copy.deepcopy(sm12)
    m_del["channels"] = [ch for ch in m_del["channels"] if ch["p"] != 13]
    _assert_rejected(lambda: v25.verify_gate3_summary("n12_del_p13", m_del, exp_n12, **kw12), "n12_del_p13")

    m_wide = copy.deepcopy(sm12)
    lo_r = int(m_wide["frac_r_lo_hex"], 16)
    m_wide["frac_r_hi_hex"] = f"{lo_r + 17:x}"
    _assert_rejected(lambda: v25.verify_gate3_summary("n12_wide_17", m_wide, exp_n12, **kw12), "n12_wide_17")

    m_half = copy.deepcopy(sm12)
    m_half["frac_r_lo_hex"] = f"{1 << 1023:x}"
    m_half["frac_r_hi_hex"] = f"{(1 << 1023) + 5:x}"
    _assert_rejected(lambda: v25.verify_gate3_summary("n12_kt_mismatch", m_half, exp_n12, **kw12), "n12_kt_mismatch")

    m_top = copy.deepcopy(sm12)
    m_top["exclusion"]["frac_r_lo_top64_hex"] = "0000000000000000"
    _assert_rejected(lambda: v25.verify_gate3_summary("n12_top64", m_top, exp_n12, **kw12), "n12_top64")

    m_qck = copy.deepcopy(sm12)
    m_qck["q0_trunc_mod_1e9p7"] = (m_qck["q0_trunc_mod_1e9p7"] + 1) % v25.MOD_1E9P7
    _assert_rejected(lambda: v25.verify_gate3_summary("n12_qck_flip", m_qck, exp_n12, **kw12), "n12_qck_flip")

    m_guard = copy.deepcopy(sm12)
    m_guard["frac_r_lo_hex"] = f"{1 << 20:x}"
    m_guard["frac_r_hi_hex"] = f"{(1 << 20) + 2:x}"
    _assert_rejected(lambda: v25.verify_gate3_summary("n12_inside_guard", m_guard, exp_n12, **kw12), "n12_inside_guard")

    kw12_bad_tail = dict(kw12, s_small_upper_bits=kw12["t_bits_lo"] - 1_000)
    _assert_rejected(lambda: v25.verify_gate3_summary("n12_tail_1000", sm12, exp_n12, **kw12_bad_tail), "n12_tail_1000")

    # F07 negative mutations: zero-width brackets, wrong width != s, non-canonical checksums, touching-only interval
    m_zw_r = copy.deepcopy(sm12)
    m_zw_r["frac_r_hi_hex"] = m_zw_r["frac_r_lo_hex"]
    _assert_rejected(lambda: v25.verify_gate3_summary("f07_zero_width_r", m_zw_r, exp_n12, **kw12), "f07_zero_width_r")

    m_zw_q = copy.deepcopy(sm12)
    m_zw_q["frac_q0_hi_hex"] = m_zw_q["frac_q0_lo_hex"]
    _assert_rejected(lambda: v25.verify_gate3_summary("f07_zero_width_q", m_zw_q, exp_n12, **kw12), "f07_zero_width_q")

    m_w3 = copy.deepcopy(sm12)
    m_w3["frac_r_hi_hex"] = f"{lo_r + 3:x}"
    _assert_rejected(lambda: v25.verify_gate3_summary("f07_wrong_width_3", m_w3, exp_n12, **kw12), "f07_wrong_width_3")

    m_ck_plus = copy.deepcopy(sm12)
    m_ck_plus["channels"][0]["r_ck"][0] += v25.MOD_1E9P7
    _assert_rejected(lambda: v25.verify_gate3_summary("f07_ck_plus_mod", m_ck_plus, exp_n12, **kw12), "f07_ck_plus_mod")

    m_ck_neg = copy.deepcopy(sm12)
    m_ck_neg["channels"][0]["s_big_ck"][1] = -1
    _assert_rejected(lambda: v25.verify_gate3_summary("f07_ck_neg", m_ck_neg, exp_n12, **kw12), "f07_ck_neg")

    m_ck_top = copy.deepcopy(sm12)
    m_ck_top["r_mod_998"] += 998_244_353
    _assert_rejected(lambda: v25.verify_gate3_summary("f07_top_ck_plus_mod", m_ck_top, exp_n12, **kw12), "f07_top_ck_plus_mod")

    m_ck_bool = copy.deepcopy(sm12)
    m_ck_bool["channels"][1]["s_big_ck"][0] = False
    _assert_rejected(lambda: v25.verify_gate3_summary("f07_ck_bool", m_ck_bool, exp_n12, **kw12), "f07_ck_bool")

    # Touching-only endpoint: set lo_r' = 64 * hi_q - k_T * 2^1024, hi_r' = lo_r' + 5 (so k_T*S + lo_r' == c^d*hi_q)
    base_res = v25.verify_gate3_summary("base_kt", sm12, exp_n12, **kw12)
    k_t_12 = base_res["k_t"]
    hi_q_12 = int(sm12["frac_q0_hi_hex"], 16)
    touch_lo = 64 * hi_q_12 - k_t_12 * v25.SCALE_1024
    m_touch = copy.deepcopy(sm12)
    m_touch["frac_r_lo_hex"] = f"{touch_lo:x}"
    m_touch["frac_r_hi_hex"] = f"{touch_lo + 5:x}"
    _assert_rejected(lambda: v25.verify_gate3_summary("f07_touching_only", m_touch, exp_n12, **kw12), "f07_touching_only")

    # n = 11, k = 4 T1 baseline (degree 4, c = 22)
    d4 = v25.strict_json_loads(v25.DATA_DIR / "results_n11_k4.json")
    exp_n11 = {3: 5_507_000, 5: 424_000, 7: 2_360_000}
    sm11 = d4["T1"]
    g4 = d4["gate1a"]
    kw11: dict[str, Any] = {
        "c": 22,
        "d": 4,
        "t_bits_lo": int(g4["t1_bits_interval"][0]),
        "q_max_bits": int(g4["qmax_loose_ub"]),
        "c_q_shift": 18,
        "s_small_upper_bits": int(g4["c3_s_small_ub"]),
        "is_n11": True,
        "margin_key": "q0_trunc_margin_over_qmax_loose_bits",
    }
    v25.verify_gate3_summary("baseline_n11", sm11, exp_n11, **kw11)

    m11_del = copy.deepcopy(sm11)
    m11_del["channels"] = [ch for ch in m11_del["channels"] if ch["p"] != 7]
    _assert_rejected(lambda: v25.verify_gate3_summary("n11_del_p7", m11_del, exp_n11, **kw11), "n11_del_p7")

    m11_ch = copy.deepcopy(sm11)
    m11_ch["channels"][0]["r_ck"][0] = (m11_ch["channels"][0]["r_ck"][0] + 1) % v25.MOD_1E9P7
    _assert_rejected(lambda: v25.verify_gate3_summary("n11_rck_flip", m11_ch, exp_n11, **kw11), "n11_rck_flip")

    m11_kt = copy.deepcopy(sm11)
    m11_kt["frac_q0_lo_hex"] = f"{1 << 1022:x}"
    m11_kt["frac_q0_hi_hex"] = f"{(1 << 1022) + 3:x}"
    _assert_rejected(lambda: v25.verify_gate3_summary("n11_kt_mismatch", m11_kt, exp_n11, **kw11), "n11_kt_mismatch")


def test_structural_theorems_and_bruteforce() -> None:
    """Gate 4: Degree-4 identity, t_5 coprimality, 19-pair matrix, n=11 K_5 brute-force."""
    res = v25.check_structural_theorems_and_formulas()
    assert res["feasibility_rows"] == 19
    assert res["n11_k5_bruteforce_r0_r5"] == "EXACT_MATCH"


def test_combinatorial_crosschecks_literal_12_k7() -> None:
    """Gate 5: Unpruned literal [12] ground-set K_7 duality (s in 1..5) and 2,350,602 + 1."""
    res = v25.check_combinatorial_crosschecks()
    assert res["literal_12_k7_subsets_checked"] == 128
    assert res["affected_s"] == [1, 2, 3, 4, 5]
    assert res["labeled_mass"] == "2350602+1"


def test_sharpenings_theorem1_and_theorem5_prime() -> None:
    """Gate 6: C2/C3 (3^5712 * 5^171426)/C4 (roadmap only), Theorem 1, Theorem 5'."""
    res = v25.check_sharpenings_and_parity()
    assert res["C2_all_split"] is True
    assert res["C3_Tnew_log2_lb"] == "407090.74944"
    assert res["C4_roadmap_only"] is True
    assert res["Theorem5_prime"] is True

    # Negative mutations on C3 dominance witness & exact_log2_floor mismatch
    fs = v25.strict_json_loads(v25.DATA_DIR / "results_frontier_v2_sharpenings.json")
    dom_orig = fs["n10_k2"]["C3_new_modulus"]["family_level_dominance_all_r2_sectors"]
    v25.validate_c3_dominance(dom_orig)

    d_surv = copy.deepcopy(dom_orig)
    d_surv["new_only_survivors"] = 100
    _assert_rejected(lambda: v25.validate_c3_dominance(d_surv), "c3_new_only_survivors_100")

    d_empty = copy.deepcopy(dom_orig)
    d_empty["strictness_witness"]["members"] = []
    _assert_rejected(lambda: v25.validate_c3_dominance(d_empty), "c3_empty_witness")

    d_dup = copy.deepcopy(dom_orig)
    d_dup["strictness_witness"]["members"][1] = list(d_dup["strictness_witness"]["members"][0])
    _assert_rejected(lambda: v25.validate_c3_dominance(d_dup), "c3_dup_witness_member")

    d_one5 = copy.deepcopy(dom_orig)
    d_one5["strictness_witness"]["one5"] = 111
    _assert_rejected(lambda: v25.validate_c3_dominance(d_one5), "c3_bad_one5")

    d_loss5 = copy.deepcopy(dom_orig)
    d_loss5["strictness_witness"]["loss5"] = 15_800
    _assert_rejected(lambda: v25.validate_c3_dominance(d_loss5), "c3_bad_loss5")

    _assert_rejected(lambda: v25.exact_log2_floor({3: 1}, tol=Decimal("0.6")), "exact_floor_mismatch")


def test_theorem6_p17_exceptional_orbits() -> None:
    """Gate 7: p = 17 exceptional cyclic orbits (364 / 48, density 16/289 for k in {2, 3})."""
    res = v25.check_theorem6_p17_exceptional_orbits()
    assert res == {"orbits": 364, "exceptional": 48, "compat_j1_to_4": 0, "density": "16/289"}


def test_root_metadata_and_zenodo_doi_relation_swap() -> None:
    """Gate 8: Root metadata + exact .zenodo.json 4-tuples + negative DOI-relation swap mutations."""
    res = v25.check_root_metadata()
    assert res["related_identifiers_verified"] == 8
    assert res["cff_references_verified"] == 6

    zen = v25.strict_json_loads(ROOT / ".zenodo.json")
    orig = zen["related_identifiers"]

    # 1. Swap DOI identifiers across distinct relations (continues <-> references)
    swapped = copy.deepcopy(orig)
    idx_a = next(i for i, r in enumerate(swapped) if r["identifier"] == "10.5281/zenodo.25284190")
    idx_b = next(i for i, r in enumerate(swapped) if r["identifier"] == "10.5281/zenodo.25221840")
    swapped[idx_a]["identifier"], swapped[idx_b]["identifier"] = (
        swapped[idx_b]["identifier"],
        swapped[idx_a]["identifier"],
    )
    _assert_rejected(
        lambda: v25.validate_related_identifiers("swapped", swapped, v25.EXPECTED_ZENODO_RELATED_IDENTIFIERS),
        "zenodo_doi_relation_swap",
    )

    # 2. Duplicate an entry
    duped = copy.deepcopy(orig) + [copy.deepcopy(orig[0])]
    _assert_rejected(
        lambda: v25.validate_related_identifiers("duped", duped, v25.EXPECTED_ZENODO_RELATED_IDENTIFIERS),
        "zenodo_duplicate",
    )

    # 3. Drop an entry
    dropped = copy.deepcopy(orig[:-1])
    _assert_rejected(
        lambda: v25.validate_related_identifiers("dropped", dropped, v25.EXPECTED_ZENODO_RELATED_IDENTIFIERS),
        "zenodo_drop",
    )

    # 4. Mutate resource_type
    bad_rt = copy.deepcopy(orig)
    bad_rt[0]["resource_type"] = "dataset"
    _assert_rejected(
        lambda: v25.validate_related_identifiers("bad_rt", bad_rt, v25.EXPECTED_ZENODO_RELATED_IDENTIFIERS),
        "zenodo_bad_resource_type",
    )

    # 5. Swap R21 v1.0.1 (25284190) and v1.0.0 (25221840) DOIs inside CITATION.cff
    cff = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    cff_swapped = (
        cff.replace("10.5281/zenodo.25284190", "__TMP_DOI__")
        .replace("10.5281/zenodo.25221840", "10.5281/zenodo.25284190")
        .replace("__TMP_DOI__", "10.5281/zenodo.25221840")
    )
    _assert_rejected(lambda: v25.validate_citation_cff_references(cff_swapped), "cff_r21_doi_version_swap")

    # 6. Inject a spurious DOI on the DOI-pending R20 expanded entry
    cff_spurious = cff.replace(
        'version: "1.0.0-expanded-doi-pending"\n',
        'version: "1.0.0-expanded-doi-pending"\n    doi: 10.5281/zenodo.99999999\n',
    )
    _assert_rejected(lambda: v25.validate_citation_cff_references(cff_spurious), "cff_spurious_r20_doi")


def test_gate9_new_artifacts_and_runtime_guards() -> None:
    """Gate 9: D_{12}(2) mod 11, sharp bounds, 18 p=5 checksums, python -O rejection, and samefile --out guard."""
    res = v25.check_new_v1_artifacts_and_runtime_guards()
    assert res == {
        "D12_2_delta_mod_11": 10,
        "sharp_10_1_thresholds": [8, 10],
        "T_direct_cutoff": 16_164,
        "p5_red_checksums_matched": 18,
        "vandermonde_orders_checked": 25,
        "python_O_rejected_scripts": 10,
    }

    sb = v25.strict_json_loads(v25.DATA_DIR / "results_r25_sharp_bounds.json")
    sw = sb["n10_k2_t_direct_and_f10"]["strictness_witness"]
    v25.validate_t_direct_witness(sw)
    sw_drop = copy.deepcopy(sw)
    sw_drop["members"].pop()
    _assert_rejected(lambda: v25.validate_t_direct_witness(sw_drop), "tdirect_witness_drop_member")
    sw_l5 = copy.deepcopy(sw)
    sw_l5["L5"] = 16_127
    _assert_rejected(lambda: v25.validate_t_direct_witness(sw_l5), "tdirect_witness_bad_l5")

    # CLI --out guard rejects overwriting locked data/ artifacts
    for script, target in (
        ("prove_n11_k4.py", "results_n11_k4.json"),
        ("verify_n12_k2_mod11.py", "results_n12_k2_mod11.json"),
        ("verify_r25_sharp_bounds.py", "data_manifest_sha256.json"),
    ):
        proc = subprocess.run(
            [sys.executable, "-B", "-X", "utf8", str(v25.SRC_DIR / script), "--out", str(v25.DATA_DIR / target)],
            capture_output=True,
            text=True,
        )
        assert proc.returncode != 0 and "Refusing to overwrite" in proc.stderr, (script, target, proc.returncode)
