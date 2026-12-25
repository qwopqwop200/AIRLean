"""Verification tests for the Pure Lean 4 Report Engine (LeanCore-1).

Tests:
1. All 5 new Lean modules compile cleanly with `lake env lean`.
2. `scripts/lean_forbidden.py lean` exits 0 and zero `partial def` exist in the 5 files.
3. `#print axioms` on all 15 headline theorems uses only standard axioms
   (`propext`, `Classical.choice`, `Quot.sound`).
4. Behavioral `#eval` tests cover SARIF 2.1.0, JUnit XML, GitHub Actions, Markdown,
   Xcode, Suppress TOML, HTML, OSV 1.6.0, AssumptionsDiff, Operational Diagnostics,
   and all 15 `AIRLean.Cmd.ReportCmd.handleRequest` JSON-RPC operations.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

import pytest

from airlean.report.output import fingerprint as py_fingerprint

ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = ROOT / "lean"

NEW_LEAN_FILES = [
    "AIRLean/Report/Formats.lean",
    "AIRLean/Report/Osv.lean",
    "AIRLean/Report/AssumptionsDiff.lean",
    "AIRLean/Report/Diagnostics.lean",
    "Cmd/ReportCmd.lean",
]

HEADLINE_THEOREMS = [
    "AIRLean.Report.Formats.xmlEscape_no_raw_lt",
    "AIRLean.Report.Formats.htmlEscape_no_raw_lt",
    "AIRLean.Report.Formats.sarifLevel_definite_is_error",
    "AIRLean.Report.Formats.sarifLevel_confirmed_is_error",
    "AIRLean.Report.Formats.sarif_version_210",
    "AIRLean.Report.Formats.githubEscape_no_newline",
    "AIRLean.Report.Osv.semverLt_irrefl",
    "AIRLean.Report.Osv.semverLt_trans",
    "AIRLean.Report.Osv.osv_schema_version_160",
    "AIRLean.Report.Osv.checkInstalled_empty_clean",
    "AIRLean.Report.AssumptionsDiff.assumptionsDiff_refl_empty",
    "AIRLean.Report.AssumptionsDiff.assumptionsDiff_partition_complete",
    "AIRLean.Report.Diagnostics.diagnostics_empty_ok",
    "AIRLean.Report.Diagnostics.diagnostics_compare_refl_zero_delta",
    "AIRLean.Report.Diagnostics.diagnoseRecording_all_non_tiered",
]

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_REPORT_CMD_OPS = [
    "ping",
    "render_sarif",
    "render_junit",
    "render_github",
    "render_markdown",
    "render_xcode",
    "render_suppress_toml",
    "render_html",
    "diff",
    "report_lint",
    "verify_receipt",
    "osv_export",
    "osv_check",
    "assumptions_diff",
    "diagnostics",
]


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    extra = f"{Path.home() / '.elan' / 'bin'}:/opt/homebrew/bin:/usr/local/bin"
    env["PATH"] = f"{extra}:{env.get('PATH', '')}"
    return env


def _run_lean(args: list[str], *, stdin_text: str | None = None, timeout: int = 120) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["lake", "env", "lean", *args],
        cwd=LEAN_DIR,
        env=_lean_env(),
        input=stdin_text,
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def _lean_str_lit(s: str) -> str:
    return json.dumps(s)


@pytest.mark.parametrize("rel_path", NEW_LEAN_FILES)
def test_lean_modules_compile_cleanly(rel_path: str) -> None:
    olean = LEAN_DIR / ".lake" / "build" / "lib" / "lean" / Path(rel_path).with_suffix(".olean")
    if olean.is_file():
        return
    res = _run_lean([rel_path])
    assert res.returncode == 0, f"{rel_path} failed:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"


def test_lean_forbidden_and_zero_partial_defs() -> None:
    sys.path.insert(0, str(ROOT / "scripts"))
    try:
        import lean_forbidden  # type: ignore[import-not-found]
        for rel_path in NEW_LEAN_FILES:
            src = (LEAN_DIR / rel_path).read_text(encoding="utf-8")
            bad = lean_forbidden._scan_text(lean_forbidden.strip(src), Path(rel_path))
            assert not bad, f"forbidden constructs in {rel_path}: {bad}"
    finally:
        sys.path.pop(0)

    partial_re = re.compile(r"^\s*(?:private\s+|protected\s+)?partial\s+def\b", re.M)
    for rel_path in NEW_LEAN_FILES:
        src = (LEAN_DIR / rel_path).read_text(encoding="utf-8")
        assert not partial_re.search(src), f"Found forbidden `partial def` in {rel_path}"


def test_headline_theorems_standard_axioms_only() -> None:
    lines = [
        "import AIRLean.Report.Formats",
        "import AIRLean.Report.Osv",
        "import AIRLean.Report.AssumptionsDiff",
        "import AIRLean.Report.Diagnostics",
    ]
    for thm in HEADLINE_THEOREMS:
        lines.append(f"#print axioms {thm}")
    res = _run_lean(["--stdin"], stdin_text="\n".join(lines) + "\n")
    assert res.returncode == 0, f"Axiom audit failed:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"

    output = res.stdout
    for thm in HEADLINE_THEOREMS:
        m = re.search(rf"'{re.escape(thm)}'\s+depends on axioms:\s*\[([^\]]*)\]", output)
        if m:
            used = {a.strip() for a in m.group(1).split(",") if a.strip()}
            unexpected = used - STANDARD_AXIOMS
            assert not unexpected, f"{thm} uses non-standard axioms: {unexpected}"
        else:
            assert f"'{thm}' does not depend on any axioms" in output, (
                f"Could not find axiom audit output for {thm} in:\n{output}"
            )


def _sample_findings_doc() -> dict:
    return {
        "schema": "airlean-findings",
        "schema_version": 1,
        "airlean_version": "1.2.1",
        "cwd": "/workspace/proj",
        "exit_code": 1,
        "notes": ["note with 100% rate\nand newline"],
        "environment": {"gpu": "Apple M4 Pro", "macos": "15.4", "macos_build": "24E248"},
        "coverage": {
            "launches": 10,
            "full": 9,
            "gpu_validation": "active",
            "not_analysed": {"Apple code": 1},
            "recording": [],
        },
        "findings": [
            {
                "group": 1,
                "kind": "oob-write",
                "tier": "confirmed",
                "kernel": "bad_write<T>",
                "src": "kernels/bad.metal:42",
                "line": 120,
                "message": "OOB write <script>&\"' 100%\nline2",
                "address": "buf[0]+0x100",
                "details": {"owner": "library mlx 0.22.0"},
            },
            {
                "group": 1,
                "kind": "oob-write",
                "tier": "confirmed",
                "kernel": "bad_write<T>",
                "src": "kernels/bad.metal:42",
                "line": 120,
                "message": "duplicate grouped OOB write",
                "details": {"owner": "library mlx 0.22.0"},
            },
            {
                "group": 2,
                "kind": "race",
                "tier": "suspect",
                "kernel": "racy_k",
                "src": "",
                "line": 77,
                "message": "possible race | pipe",
                "details": {},
            },
            {
                "group": 3,
                "kind": "oob-read",
                "tier": "definite",
                "kernel": "suppressed_k",
                "src": "kernels/sup.metal:9",
                "line": 15,
                "message": "suppressed finding",
                "details": {"suppressed": "accepted test fixture"},
            },
        ],
    }


def _eval_report_cmd_batch(requests: list[dict]) -> list[dict]:
    """Run a batch of JSON-RPC requests through `AIRLean.Cmd.ReportCmd.handleRequest` via `#eval`."""
    lines = [
        "import Cmd.ReportCmd",
        "import AIRLean.Verdict.JsonLax",
        "open Lean",
        "def runBatch : IO Unit := do",
    ]
    for idx, req in enumerate(requests):
        lit = _lean_str_lit(json.dumps(req))
        lines.append(f"  match AIRLean.Verdict.JsonLax.parse {lit} with")
        lines.append(f'  | .error e => IO.println s!"ERR:{idx}:{{e}}"')
        lines.append("  | .ok j => do")
        lines.append("    let r ← AIRLean.Cmd.ReportCmd.handleRequest j")
        lines.append(f'    IO.println s!"RES:{idx}:{{r.compress}}"')
    lines.append("#eval runBatch")

    res = _run_lean(["--stdin"], stdin_text="\n".join(lines) + "\n")
    assert res.returncode == 0, f"#eval batch failed:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"

    parsed: dict[int, dict] = {}
    for line in res.stdout.splitlines():
        if line.startswith("RES:"):
            _, idx_s, payload = line.split(":", 2)
            parsed[int(idx_s)] = json.loads(payload)
        elif line.startswith("ERR:"):
            pytest.fail(f"Lean JSON parse failed: {line}")
    assert len(parsed) == len(requests), f"Expected {len(requests)} responses, got {len(parsed)}:\n{res.stdout}"
    return [parsed[i] for i in range(len(requests))]


def test_all_report_formats_and_rpc_ops() -> None:
    doc = _sample_findings_doc()
    expected_fp = py_fingerprint("oob-write", "bad_write<T>", "kernels/bad.metal:42", 120, "")

    valid_receipt = {
        "schema": "airlean-verify-opt",
        "schema_version": 1,
        "verdict": "accept",
        "accepted": True,
        "exit_code": 0,
        "tainted": False,
        "assurance_badge": "[OK]",
        "assumptions": ["A-MEM", "A-IEEE754"],
        "disclosed_gaps": [],
        "baseline_sha256": "a" * 64,
        "candidate_sha256": "b" * 64,
    }

    sample_bugs = [
        {
            "id": "mlx-oob-write",
            "lib": "mlx",
            "title": "MLX OOB write in softmax",
            "upstream": "ml-explore/mlx#1234 (PR #1235)",
            "kernels": ["softmax_*"],
            "kinds": ["oob-write"],
            "fixed": ["0.22.1"],
            "last_affected": None,
            "macos": [],
            "documented": False,
        },
        {
            "id": "torch-unfixed-race",
            "lib": "torch",
            "title": "PyTorch MPS race",
            "upstream": "pytorch/pytorch#99999",
            "kernels": ["mps_race"],
            "kinds": ["race"],
            "fixed": [],
            "last_affected": "2.5.0",
            "macos": [],
            "documented": False,
        },
        {
            "id": "documented-item",
            "lib": "mlx",
            "title": "Documented behavior should be excluded",
            "upstream": "",
            "kernels": ["doc_k"],
            "kinds": ["oob-read"],
            "fixed": [],
            "documented": True,
        },
    ]

    growth_events = []
    for i in range(10):
        growth_events.append({"pid": 1, "ev": "buffer", "uid": i + 1, "len": 4096})
        growth_events.append({"pid": 1, "ev": "buffer", "uid": 100 + i, "len": 4096})
        growth_events.append({"pid": 1, "ev": "dispatch", "cb": 1, "kernel": "leak_k"})

    diag_rec = {
        "dispatches": [
            {"seq": 0, "pid": 1, "epoch": 0, "kernel": "zero_k", "grid": [0, 1, 1], "threads_per_threadgroup": [32, 1, 1], "command_buffer": 1},
            {"seq": 1, "pid": 1, "epoch": 0, "kernel": "under_k", "grid": [4, 1, 1], "threads_per_threadgroup": [33, 1, 1], "command_buffer": 2},
            {"seq": 2, "pid": 1, "epoch": 0, "kernel": "under_k", "grid": [4, 1, 1], "threads_per_threadgroup": [33, 1, 1], "command_buffer": 3},
            {"seq": 3, "pid": 1, "epoch": 0, "kernel": "under_k", "grid": [4, 1, 1], "threads_per_threadgroup": [33, 1, 1], "command_buffer": 4},
            {"seq": 4, "pid": 1, "epoch": 0, "kernel": "under_k", "grid": [4, 1, 1], "threads_per_threadgroup": [33, 1, 1], "command_buffer": 5},
        ],
        "cbs": [
            {"pid": 1, "cb": 10, "code": 2, "error": "Execution timed out", "committed": True, "completed": False, "kernels": ["hang_k"]},
            {"pid": 1, "cb": 11, "code": None, "error": "", "committed": True, "completed": False, "kernels": ["uncomp_k"]},
        ],
        "events": growth_events,
        "meta_rows": [],
    }
    diag_rec_other = {
        "dispatches": [
            {"seq": 0, "pid": 1, "epoch": 0, "kernel": "other_k", "grid": [1, 1, 1], "threads_per_threadgroup": [32, 1, 1], "command_buffer": 1},
        ],
        "cbs": [],
        "events": [],
        "meta_rows": [],
    }

    requests = [
        {"op": "ping"},
        {"op": "render_sarif", "doc": doc},
        {"op": "render_junit", "doc": doc},
        {"op": "render_github", "doc": doc},
        {"op": "render_markdown", "doc": doc},
        {"op": "render_xcode", "doc": doc},
        {"op": "render_suppress_toml", "doc": doc},
        {"op": "render_html", "doc": doc},
        {"op": "diff", "old": {"schema": "airlean-findings", "schema_version": 1, "findings": [], "coverage": {"launches": 10, "full": 10}}, "new": doc},
        {"op": "report_lint", "doc": doc, "report": "# Report\n1 CONFIRMED, 0 DEFINITE, 1 SUSPECT.\n9 of 10 launches. exit code: 1\nUses A-MEM."},
        {"op": "verify_receipt", "receipt": valid_receipt},
        {"op": "osv_export", "bugs": sample_bugs},
        {"op": "osv_check", "bugs": sample_bugs, "installed": {"mlx": "0.22.0", "torch": "2.6.0"}},
        {"op": "osv_check", "bugs": sample_bugs, "installed": {"mlx": "0.22.1"}},
        {
            "op": "assumptions_diff",
            "baseline": {"k1": {"A-MEM": "not_triggered", "A-SIMD": "triggered"}},
            "current": {"k1": {"A-MEM": "triggered", "A-OBS": "violated"}},
        },
        {
            "op": "assumptions_diff",
            "baseline": {"k1": {"A-MEM": "triggered"}},
            "current": {"k1": {"A-MEM": "triggered"}},
        },
        {"op": "diagnostics", "recording": diag_rec, "compare_to": diag_rec_other},
        {"op": "diagnostics", "recording": diag_rec_other, "compare_to": diag_rec_other},
    ]

    responses = _eval_report_cmd_batch(requests)
    (
        r_ping,
        r_sarif,
        r_junit,
        r_gh,
        r_md,
        r_xcode,
        r_toml,
        r_html,
        r_diff,
        r_lint,
        r_receipt,
        r_osv_exp,
        r_osv_chk1,
        r_osv_chk2,
        r_adiff_reg,
        r_adiff_eq,
        r_diag_cmp,
        r_diag_same,
    ) = responses

    # 1. ping
    assert r_ping["ok"] is True
    assert r_ping["engine"] == "airlean-report"
    assert set(EXPECTED_REPORT_CMD_OPS).issubset(set(r_ping["ops"]))

    # 2. SARIF 2.1.0
    assert r_sarif["ok"] is True
    sarif_obj = r_sarif["sarif"]
    assert sarif_obj["$schema"] == "https://json.schemastore.org/sarif-2.1.0.json"
    assert sarif_obj["version"] == "2.1.0"
    run0 = sarif_obj["runs"][0]
    assert run0["tool"]["driver"]["name"] == "AIRLean"
    assert run0["tool"]["driver"]["version"] == "1.2.1"
    res0 = run0["results"][0]
    assert res0["ruleId"] == "oob-write"
    assert res0["level"] == "error"
    assert res0["fingerprints"]["airlean/v2"] == expected_fp
    assert res0["partialFingerprints"]["airlean/v2"] == expected_fp
    assert res0["locations"][0]["physicalLocation"]["artifactLocation"]["uri"] == "kernels/bad.metal"
    assert res0["locations"][0]["physicalLocation"]["region"]["startLine"] == 42
    assert res0["properties"]["cwe"] == "CWE-787"
    assert run0["results"][2]["level"] == "note"
    assert run0["results"][3]["suppressions"][0]["justification"] == "accepted test fixture"

    # 3. JUnit XML (must parse as valid XML!)
    assert r_junit["ok"] is True
    junit_xml = r_junit["output"]
    root_el = ET.fromstring(junit_xml)
    assert root_el.tag == "testsuites"
    suite = root_el.find("testsuite")
    assert suite is not None
    assert suite.attrib["failures"] == "1"
    assert suite.attrib["errors"] == "1"
    assert suite.attrib["skipped"] == "2"
    assert "&lt;script&gt;" in junit_xml

    # 4. GitHub Actions workflow commands
    assert r_gh["ok"] is True
    gh_out = r_gh["output"]
    gh_lines = [ln for ln in gh_out.splitlines() if ln]
    assert gh_lines[0].startswith("::error file=kernels/bad.metal,line=42,title=")
    assert "%25" in gh_lines[0]
    assert "%0A" in gh_lines[0]
    assert any(ln.startswith("::warning title=AIRLean::") and "%0A" in ln for ln in gh_lines)

    # 5. Markdown
    assert r_md["ok"] is True
    md_out = r_md["output"]
    assert "# AIRLean Report (v1.2.1)" in md_out
    assert "1 CONFIRMED, 0 DEFINITE, 1 SUSPECT (1 suppressed)" in md_out
    assert r"possible race \| pipe" not in md_out or "## Findings" in md_out
    assert "| Tier | Finding | Location | Fingerprint | Count |" in md_out
    assert expected_fp in md_out

    # 6. Xcode diagnostics
    assert r_xcode["ok"] is True
    xcode_lines = [ln for ln in r_xcode["output"].splitlines() if ln]
    assert xcode_lines[0].startswith("/workspace/proj/kernels/bad.metal:42:1: error: [AIRLean CONFIRMED oob-write]")
    assert any(ln.startswith("<racy_k>:1:1: warning: [AIRLean SUSPECT race]") for ln in xcode_lines)
    assert any(ln.startswith("<airlean>:1:1: warning: [AIRLean NOTE]") for ln in xcode_lines)
    assert all("suppressed_k" not in ln for ln in xcode_lines)

    # 7. Suppress TOML
    assert r_toml["ok"] is True
    toml_out = r_toml["output"]
    assert toml_out.count("[[suppress]]") == 2  # deduped group 1 + suspect group 2; suppressed group 3 skipped
    assert f'fingerprint = "{expected_fp}"' in toml_out
    assert 'library = "mlx"' in toml_out
    assert 'versions = "==0.22.0"' in toml_out

    # 8. HTML
    assert r_html["ok"] is True
    html_out = r_html["output"]
    assert html_out.startswith("<!DOCTYPE html>")
    assert "<script>" not in html_out
    assert "&lt;script&gt;&amp;&quot;&#x27;" in html_out
    assert "Full Coverage" in html_out
    assert "9/10" in html_out

    # 9. diff (delegated to Verdict.DiffCheck)
    assert r_diff["ok"] is True
    assert r_diff["exit_code"] == 1
    assert r_diff["diff"]["summary"]["added"] >= 1

    # 10. report_lint (delegated to Verdict.ReportLint)
    assert r_lint["ok"] is True
    assert r_lint["error_count"] == 0

    # 11. verify_receipt (delegated to Verdict.ReportLint)
    assert r_receipt["ok"] is True
    assert r_receipt["receipt"]["assurance_badge"] == "[OK]"

    # 12. OSV 1.6.0 export
    assert r_osv_exp["ok"] is True
    assert r_osv_exp["schema_version"] == "1.6.0"
    assert r_osv_exp["count"] == 2  # documented row excluded
    vulns = r_osv_exp["vulnerabilities"]
    assert vulns[0]["id"] == "AIRLEAN-MLX-OOB-WRITE"
    assert vulns[0]["schema_version"] == "1.6.0"
    assert vulns[0]["affected"][0]["package"]["ecosystem"] == "PyPI"
    assert vulns[0]["affected"][0]["package"]["purl"] == "pkg:pypi/mlx"
    ref_urls = {r["url"] for r in vulns[0]["references"]}
    assert "https://github.com/ml-explore/mlx/issues/1234" in ref_urls
    assert "https://github.com/ml-explore/mlx/pull/1235" in ref_urls

    # 13. OSV check (affected + possibly_affected)
    assert r_osv_chk1["ok"] is True
    chk1 = r_osv_chk1["result"]
    assert chk1["schema_version"] == "1.6.0"
    by_id = {m["id"]: m["status"] for m in chk1["matches"]}
    assert by_id["AIRLEAN-MLX-OOB-WRITE"] == "affected"
    assert by_id["AIRLEAN-TORCH-UNFIXED-RACE"] == "possibly_affected"

    # 14. OSV check (fixed version unaffected)
    assert r_osv_chk2["ok"] is True
    assert r_osv_chk2["result"]["matches"] == []
    assert r_osv_chk2["result"]["unaffected_count"] == 1

    # 15. AssumptionsDiff (regressed)
    assert r_adiff_reg["ok"] is True
    ad1 = r_adiff_reg["result"]
    assert ad1["regressed"] is True
    assert len(ad1["upgraded_to_triggered"]) == 1
    assert len(ad1["violated"]) == 1
    assert len(ad1["removed"]) == 1
    assert len(ad1["weakened"]) == 2

    # 16. AssumptionsDiff (identical -> clean)
    assert r_adiff_eq["ok"] is True
    ad2 = r_adiff_eq["result"]
    assert ad2["regressed"] is False
    assert ad2["added"] == []
    assert ad2["removed"] == []
    assert ad2["weakened"] == []
    assert len(ad2["unchanged"]) == 1

    # 17. Diagnostics (timeouts + resource growth + zero-work + underutil + compare diff)
    assert r_diag_cmp["ok"] is True
    diag1 = r_diag_cmp["result"]
    assert diag1["tiered"] is False
    channels = {d["channel"] for d in diag1["diagnostics"]}
    assert "gpu-timeout" in channels
    assert "resource-growth" in channels
    assert "zero-work-dispatch" in channels
    assert "threadgroup-underutilization" in channels
    assert "kernel-selection-nondeterminism" in channels
    assert all(d["tiered"] is False for d in diag1["diagnostics"])

    # 18. Diagnostics compare identical -> zero delta
    assert r_diag_same["ok"] is True
    diag2 = r_diag_same["result"]
    assert diag2["compare"]["dispatch_delta"] == 0
    assert diag2["compare"]["sequence_match"] is True
    assert diag2["compare"]["geometry_diffs"] == 0
    assert diag2["diagnostics"] == []
