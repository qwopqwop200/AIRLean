"""Tests for Lean-Extreme Pillars 1 & 5:
- `AIRLean.Verdict.ReportLint` (pure Lean 4 report linter + `airlean-verify-opt` receipt verifier)
- `AIRLean.Verdict.DiffCheck` (pure Lean 4 findings diff & CI exit-code gate)
- `AIRLean.Cmd.NativeCli` (standalone Python-free native CLI dispatcher)
- `lean/ffi/metal_host.m` + `scripts/build_native_host.sh` (standalone ObjC Metal host binary
  strictly outside Lean's TCB)
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO_ROOT / "lean"
VERDICT_DIR = LEAN_DIR / "AIRLean" / "Verdict"
CMD_DIR = LEAN_DIR / "Cmd"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

pytestmark = pytest.mark.lean


def _lean_bin_and_path() -> tuple[str, str]:
    lean_bin = subprocess.run(
        ["lake", "env", "which", "lean"],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=60,
        check=True,
    ).stdout.strip()
    base_lp = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=60,
        check=True,
    ).stdout.strip()
    return lean_bin, base_lp


@pytest.fixture(scope="module")
def lean_overlay(tmp_path_factory: pytest.TempPathFactory) -> tuple[str, dict[str, str]]:
    """Compile `ReportLint`, `DiffCheck`, and `Cmd.NativeCli` into a temporary `LEAN_PATH`
    overlay without modifying `lean/.lake/`."""
    tmp_path = tmp_path_factory.mktemp("native_cli_olean")
    lean_bin, base_lp = _lean_bin_and_path()

    overlay = tmp_path / "olean"
    overlay_air = overlay / "AIRLean"
    overlay_verdict = overlay_air / "Verdict"
    overlay_cmd = overlay / "Cmd"
    overlay_verdict.mkdir(parents=True, exist_ok=True)
    overlay_cmd.mkdir(parents=True, exist_ok=True)

    lake_air = LEAN_DIR / ".lake" / "build" / "lib" / "lean" / "AIRLean"
    for child in lake_air.iterdir():
        if child.name != "Verdict":
            (overlay_air / child.name).symlink_to(child)

    lake_verdict = lake_air / "Verdict"
    for child in lake_verdict.iterdir():
        if not child.name.startswith(("ReportLint.", "DiffCheck.")):
            (overlay_verdict / child.name).symlink_to(child)

    lake_cmd = LEAN_DIR / ".lake" / "build" / "lib" / "lean" / "Cmd"
    if lake_cmd.is_dir():
        for child in lake_cmd.iterdir():
            if not child.name.startswith("NativeCli."):
                (overlay_cmd / child.name).symlink_to(child)

    env = os.environ.copy()
    env["LEAN_PATH"] = f"{overlay}:{base_lp}"

    for src, out_olean in (
        ("AIRLean/Verdict/ReportLint.lean", overlay_verdict / "ReportLint.olean"),
        ("AIRLean/Verdict/DiffCheck.lean", overlay_verdict / "DiffCheck.olean"),
        ("Cmd/NativeCli.lean", overlay_cmd / "NativeCli.olean"),
    ):
        r = subprocess.run(
            [lean_bin, "-o", str(out_olean), src],
            cwd=LEAN_DIR,
            env=env,
            capture_output=True,
            text=True,
            timeout=180,
        )
        assert r.returncode == 0, f"{src} failed:\n{r.stdout}\n{r.stderr}"

    return lean_bin, env


def _parse_axioms(stdout: str, theorem_name: str) -> set[str]:
    m = re.search(rf"'{re.escape(theorem_name)}' depends on axioms: \[([^\]]*)\]", stdout)
    if m:
        return {a.strip() for a in m.group(1).split(",") if a.strip()}
    if f"'{theorem_name}' does not depend on any axioms" in stdout:
        return set()
    raise AssertionError(f"missing #print axioms line for {theorem_name} in:\n{stdout}")


def test_native_lean_files_forbidden_and_zero_partial_defs():
    """`ReportLint.lean`, `DiffCheck.lean`, and `Cmd/NativeCli.lean` pass `lean_forbidden.py`
    and contain zero `partial def`, `@[extern]`, `@[export]`, `@[init]`, or `unsafe`."""
    targets = [
        VERDICT_DIR / "ReportLint.lean",
        VERDICT_DIR / "DiffCheck.lean",
        CMD_DIR / "NativeCli.lean",
    ]
    r = subprocess.run(
        [sys.executable, str(REPO_ROOT / "scripts" / "lean_forbidden.py"), str(LEAN_DIR)],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert r.returncode == 0, f"lean_forbidden failed:\n{r.stdout}\n{r.stderr}"

    for path in targets:
        assert path.is_file(), f"missing {path}"
        raw = path.read_text(encoding="utf-8")
        # Strip block and line comments before scanning code for attributes/partial defs.
        code = re.sub(r"/-.*?-/", "", raw, flags=re.S)
        code = re.sub(r"--[^\n]*", "", code)
        assert not re.search(r"(?m)^\s*(?:private\s+|protected\s+)?partial\s+def\b", code), (
            f"unexpected partial def in {path}"
        )
        for forbidden_attr in ("@[extern", "@[export", "@[init"):
            assert forbidden_attr not in code, f"unexpected {forbidden_attr} in {path}"


def test_report_lint_eval_and_axioms(lean_overlay: tuple[str, dict[str, str]], tmp_path: Path):
    """Exercise `ReportLint` report linting, receipt verification, and theorem axioms via `lean`."""
    lean_bin, env = lean_overlay
    sha_a = "a" * 64
    sha_b = "b" * 64
    sha_c = "c" * 64
    script = tmp_path / "check_report_lint.lean"
    script.write_text(
        f'''import AIRLean.Verdict.ReportLint

open Lean
open AIRLean.Verdict.ReportLint

private def sampleFindings : Json :=
  Json.mkObj [
    ("schema", .str "airlean-findings"),
    ("schema_version", .num 1),
    ("exit_code", .num 1),
    ("coverage", Json.mkObj [("launches", .num 10), ("full", .num 8)]),
    ("findings", .arr #[
      Json.mkObj [
        ("group", .num 1), ("tier", .str "confirmed"),
        ("kind", .str "oob-write"), ("kernel", .str "matmul_k"),
        ("details", Json.mkObj [])
      ],
      Json.mkObj [
        ("group", .num 2), ("tier", .str "suspect"),
        ("kind", .str "race"), ("kernel", .str "reduce_k"),
        ("details", Json.mkObj [])
      ]
    ])
  ]

private def cleanReport : String :=
  "Summary: 1 CONFIRMED, 0 DEFINITE, 1 SUSPECT.\\n" ++
  "Coverage: 8 of 10 launches. Exit code: 1.\\n" ++
  "CONFIRMED: oob-write in matmul_k (assumptions A-LLVM14, A-MEM, A-PROVE-DISJOINT-BUFS).\\n" ++
  "```\\nA-INSIDE-CODE-BLOCK 99 CONFIRMED\\n```\\n"

private def badReport : String :=
  "Summary: 2 CONFIRMED, DEFINITE: 3.\\n" ++
  "Coverage: 5 of 10 launches. Exit code: 0.\\n" ++
  "Assumes A-FAKE-99. CONFIRMED: oob-write in phantom_kernel.\\n" ++
  "Overall: all clean.\\n"

private def validOkReceipt : Json :=
  Json.mkObj [
    ("schema", .str "airlean-verify-opt"),
    ("schema_version", .num 1),
    ("verdict", .str "accept"),
    ("accepted", .bool true),
    ("exit_code", .num 0),
    ("tainted", .bool false),
    ("assurance_badge", .str "[OK]"),
    ("disclosed_gaps", .arr #[]),
    ("assumptions", .arr #[.str "A-LLVM14", .str "A-MEM", .str "A-SIMD", .str "A-IEEE754"]),
    ("provenance", Json.mkObj [
      ("baseline_sha256", .str "{sha_a}"),
      ("candidate_sha256", .str "{sha_b}"),
      ("spec_sha256", .str "{sha_c}")
    ])
  ]

private def taintedOkReceipt : Json :=
  Json.mkObj [
    ("schema", .str "airlean-verify-opt"),
    ("schema_version", .num 1),
    ("verdict", .str "accept"),
    ("accepted", .bool true),
    ("exit_code", .num 0),
    ("tainted", .bool true),
    ("assurance_badge", .str "[OK]"),
    ("disclosed_gaps", .arr #[]),
    ("assumptions", .arr #[.str "A-LLVM14"])
  ]

private def badExitReceipt : Json :=
  Json.mkObj [
    ("schema", .str "airlean-verify-opt"),
    ("schema_version", .num 1),
    ("verdict", .str "accept"),
    ("accepted", .bool true),
    ("exit_code", .num 1),
    ("tainted", .bool false),
    ("assurance_badge", .str "[OK]"),
    ("disclosed_gaps", .arr #[]),
    ("assumptions", .arr #[.str "A-LLVM14"])
  ]

private def badAssumptionReceipt : Json :=
  Json.mkObj [
    ("schema", .str "airlean-verify-opt"),
    ("schema_version", .num 1),
    ("verdict", .str "accept"),
    ("accepted", .bool true),
    ("exit_code", .num 0),
    ("tainted", .bool false),
    ("assurance_badge", .str "[OK]"),
    ("disclosed_gaps", .arr #[]),
    ("assumptions", .arr #[.str "A-NOT-REAL"])
  ]

private def badDigestReceipt : Json :=
  Json.mkObj [
    ("schema", .str "airlean-verify-opt"),
    ("schema_version", .num 1),
    ("verdict", .str "accept"),
    ("accepted", .bool true),
    ("exit_code", .num 0),
    ("tainted", .bool false),
    ("assurance_badge", .str "[OK]"),
    ("disclosed_gaps", .arr #[]),
    ("assumptions", .arr #[.str "A-LLVM14"]),
    ("provenance", Json.mkObj [("baseline_sha256", .str "not-a-sha256")])
  ]

#eval (do
  match checkReport cleanReport sampleFindings with
  | .ok errs =>
    if !errs.isEmpty then throw (IO.userError s!"expected 0 errors on cleanReport, got {{repr errs}}")
  | .error e => throw (IO.userError s!"cleanReport failed: {{e}}")

  match checkReport badReport sampleFindings with
  | .ok errs =>
    let codes := errs.map LintError.code
    for req in ["tier-count-mismatch", "overstated-verdict", "coverage-count-mismatch",
                "exit-code-mismatch", "unknown-assumption-id", "ungrounded-finding-claim"] do
      if !codes.contains req then
        throw (IO.userError s!"missing expected error code '{{req}}' in {{codes}}")
  | .error e => throw (IO.userError s!"badReport failed: {{e}}")

  match verifyOptReceipt validOkReceipt with
  | .ok rc =>
    if !(rc.accepted && !rc.tainted && rc.exitCode == 0 && rc.assuranceBadge == "[OK]") then
      throw (IO.userError "validOkReceipt produced unexpected ReceiptCheck")
  | .error e => throw (IO.userError s!"validOkReceipt rejected: {{e}}")

  let badCases : List (String × Json) := [
    ("taintedOk", taintedOkReceipt), ("badExit", badExitReceipt),
    ("badAssumption", badAssumptionReceipt), ("badDigest", badDigestReceipt)
  ]
  for item in badCases do
    match verifyOptReceipt item.2 with
    | .ok _ => throw (IO.userError s!"expected {{item.1}} receipt to be rejected")
    | .error _ => pure ()

  IO.println "REPORT_LINT_EVAL_OK" : IO Unit)

#print axioms AIRLean.Verdict.ReportLint.checkReportGT_ok_implies_valid_assumptions
#print axioms AIRLean.Verdict.ReportLint.checkReport_ok_implies_valid_assumptions
#print axioms AIRLean.Verdict.ReportLint.verifyOptReceipt_ok_badge_implies_clean
#print axioms AIRLean.Verdict.ReportLint.verifyOptReceipt_ok_assumptions_valid
''',
        encoding="utf-8",
    )

    r = subprocess.run(
        [lean_bin, str(script)],
        cwd=LEAN_DIR,
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert r.returncode == 0, f"ReportLint eval/axiom check failed:\n{r.stdout}\n{r.stderr}"
    assert "REPORT_LINT_EVAL_OK" in r.stdout

    for thm in (
        "AIRLean.Verdict.ReportLint.checkReportGT_ok_implies_valid_assumptions",
        "AIRLean.Verdict.ReportLint.checkReport_ok_implies_valid_assumptions",
        "AIRLean.Verdict.ReportLint.verifyOptReceipt_ok_badge_implies_clean",
        "AIRLean.Verdict.ReportLint.verifyOptReceipt_ok_assumptions_valid",
    ):
        used = _parse_axioms(r.stdout, thm)
        assert used <= ALLOWED_AXIOMS, f"{thm} uses forbidden axioms: {used - ALLOWED_AXIOMS}"


def test_diff_check_eval_and_axioms(lean_overlay: tuple[str, dict[str, str]], tmp_path: Path):
    """Exercise `DiffCheck` diffing, exit-code gating, and theorem axioms via `lean`."""
    lean_bin, env = lean_overlay
    script = tmp_path / "check_diff_check.lean"
    script.write_text(
        '''import AIRLean.Verdict.DiffCheck

open AIRLean.Verdict.DiffCheck

private def fSuspect : FindingEntry :=
  { fingerprint := "fp001", tier := .suspect, kind := "race", kernel := "k1", line := 10 }

private def fDefiniteSameFp : FindingEntry :=
  { fingerprint := "fp001", tier := .definite, kind := "race", kernel := "k1", line := 10 }

private def fConfirmedNew : FindingEntry :=
  { fingerprint := "", tier := .confirmed, kind := "oob-write", kernel := "k2", line := 42 }

private def docBase : FindingsDoc :=
  { findings := [fSuspect], coverage := { launches := 10, full := 10 }, exitCode := 0 }

private def docEscalated : FindingsDoc :=
  { findings := [fDefiniteSameFp], coverage := { launches := 10, full := 10 }, exitCode := 1 }

private def docAddedConfirmed : FindingsDoc :=
  { findings := [fSuspect, fConfirmedNew], coverage := { launches := 10, full := 10 }, exitCode := 1 }

private def docCovDrop : FindingsDoc :=
  { findings := [fSuspect], coverage := { launches := 10, full := 7 }, exitCode := 0 }

private def docResolved : FindingsDoc :=
  { findings := [], coverage := { launches := 10, full := 10 }, exitCode := 0 }

#eval do
  -- Identical diff
  let dSame := diffDocs docBase docBase
  if !(dSame.added.isEmpty && dSame.escalated.isEmpty && dSame.resolved.isEmpty && !dSame.coverageDrop) then
    throw (IO.userError "identical diff not clean")
  if decideDiffExit defaultFailOnTiers true dSame != 0 then
    throw (IO.userError "identical diff exit != 0")

  -- Escalated SUSPECT -> DEFINITE => exit 1
  let dEsc := diffDocs docBase docEscalated
  if dEsc.escalated.length != 1 || decideDiffExit defaultFailOnTiers false dEsc != 1 then
    throw (IO.userError "escalated diff did not exit 1")

  -- Demoted DEFINITE -> SUSPECT => exit 0
  let dDem := diffDocs docEscalated docBase
  if dDem.demoted.length != 1 || decideDiffExit defaultFailOnTiers false dDem != 0 then
    throw (IO.userError "demoted diff did not exit 0")

  -- Added CONFIRMED (using (kind, kernel, line) fallback key) => exit 1
  let dAdd := diffDocs docBase docAddedConfirmed
  if dAdd.added.length != 1 || decideDiffExit defaultFailOnTiers false dAdd != 1 then
    throw (IO.userError "added confirmed diff did not exit 1")

  -- Resolved => exit 0
  let dRes := diffDocs docBase docResolved
  if dRes.resolved.length != 1 || decideDiffExit defaultFailOnTiers false dRes != 0 then
    throw (IO.userError "resolved diff did not exit 0")

  -- Coverage drop: 0 without flag, 3 with failOnCoverageDrop = true
  let dCov := diffDocs docBase docCovDrop
  if !dCov.coverageDrop then
    throw (IO.userError "expected coverageDrop = true")
  if decideDiffExit defaultFailOnTiers false dCov != 0 then
    throw (IO.userError "coverageDrop without flag should exit 0")
  if decideDiffExit defaultFailOnTiers true dCov != 3 then
    throw (IO.userError "coverageDrop with flag should exit 3")

  IO.println "DIFF_CHECK_EVAL_OK"

#print axioms AIRLean.Verdict.DiffCheck.diff_identical_no_regressions
#print axioms AIRLean.Verdict.DiffCheck.decideDiffExit_added_strong_exits_one
#print axioms AIRLean.Verdict.DiffCheck.decideDiffExit_escalated_strong_exits_one
#print axioms AIRLean.Verdict.DiffCheck.decideDiffExit_coverage_drop_exits_three
''',
        encoding="utf-8",
    )

    r = subprocess.run(
        [lean_bin, str(script)],
        cwd=LEAN_DIR,
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert r.returncode == 0, f"DiffCheck eval/axiom check failed:\n{r.stdout}\n{r.stderr}"
    assert "DIFF_CHECK_EVAL_OK" in r.stdout

    for thm in (
        "AIRLean.Verdict.DiffCheck.diff_identical_no_regressions",
        "AIRLean.Verdict.DiffCheck.decideDiffExit_added_strong_exits_one",
        "AIRLean.Verdict.DiffCheck.decideDiffExit_escalated_strong_exits_one",
        "AIRLean.Verdict.DiffCheck.decideDiffExit_coverage_drop_exits_three",
    ):
        used = _parse_axioms(r.stdout, thm)
        assert used <= ALLOWED_AXIOMS, f"{thm} uses forbidden axioms: {used - ALLOWED_AXIOMS}"


def test_native_cli_subcommands_end_to_end(lean_overlay: tuple[str, dict[str, str]], tmp_path: Path):
    """Run `AIRLean.Cmd.NativeCli.main` via `lean --run` on real files for `report-lint`,
    `verify-receipt`, and `diff`."""
    lean_bin, env = lean_overlay

    runner = tmp_path / "run_native_cli.lean"
    runner.write_text(
        "import Cmd.NativeCli\n\ndef main (args : List String) : IO UInt32 := AIRLean.Cmd.NativeCli.main args\n",
        encoding="utf-8",
    )

    def invoke(*cli_args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [lean_bin, "--run", str(runner), *cli_args],
            cwd=LEAN_DIR,
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )

    old_json = tmp_path / "old.json"
    new_json = tmp_path / "new.json"
    cov_drop_json = tmp_path / "cov_drop.json"
    good_md = tmp_path / "good.md"
    bad_md = tmp_path / "bad.md"
    ok_receipt = tmp_path / "ok_receipt.json"
    bad_receipt = tmp_path / "bad_receipt.json"

    old_doc = {
        "schema": "airlean-findings",
        "schema_version": 1,
        "exit_code": 0,
        "coverage": {"launches": 4, "full": 4},
        "findings": [],
    }
    new_doc = {
        "schema": "airlean-findings",
        "schema_version": 1,
        "exit_code": 1,
        "coverage": {"launches": 4, "full": 4},
        "findings": [
            {
                "group": 1,
                "fingerprint": "abcdef0123456789",
                "tier": "confirmed",
                "kind": "oob-write",
                "kernel": "gemm_tile",
                "line": 77,
                "src": "gemm.metal:12",
                "message": "out of bounds write",
                "details": {},
            }
        ],
    }
    cov_drop_doc = {
        "schema": "airlean-findings",
        "schema_version": 1,
        "exit_code": 0,
        "coverage": {"launches": 4, "full": 2},
        "findings": [],
    }

    old_json.write_text(json.dumps(old_doc), encoding="utf-8")
    new_json.write_text(json.dumps(new_doc), encoding="utf-8")
    cov_drop_json.write_text(json.dumps(cov_drop_doc), encoding="utf-8")
    good_md.write_text(
        "1 CONFIRMED, 0 DEFINITE, 0 SUSPECT. 4 of 4 launches. Exit code: 1.\n"
        "CONFIRMED: oob-write in gemm_tile (A-MEM, A-LLVM14).\n",
        encoding="utf-8",
    )
    bad_md.write_text(
        "0 CONFIRMED. Exit code: 0. Uses A-NONEXISTENT.\n",
        encoding="utf-8",
    )
    ok_receipt.write_text(
        json.dumps(
            {
                "schema": "airlean-verify-opt",
                "schema_version": 1,
                "verdict": "accept",
                "accepted": True,
                "exit_code": 0,
                "tainted": False,
                "assurance_badge": "[OK]",
                "disclosed_gaps": [],
                "assumptions": ["A-LLVM14", "A-MEM", "A-SIMD", "A-IEEE754"],
                "provenance": {"baseline_sha256": "0" * 64, "candidate_sha256": "f" * 64},
            }
        ),
        encoding="utf-8",
    )
    bad_receipt.write_text(
        json.dumps(
            {
                "schema": "airlean-verify-opt",
                "schema_version": 1,
                "verdict": "accept",
                "accepted": True,
                "exit_code": 0,
                "tainted": True,
                "assurance_badge": "[OK]",
                "disclosed_gaps": [],
                "assumptions": ["A-LLVM14"],
            }
        ),
        encoding="utf-8",
    )

    # 1. report-lint clean -> exit 0
    r_ok = invoke("report-lint", str(new_json), str(good_md))
    assert r_ok.returncode == 0, f"{r_ok.stdout}\n{r_ok.stderr}"
    payload = json.loads(r_ok.stdout)
    assert payload["ok"] is True
    assert payload["error_count"] == 0

    # 2. report-lint mismatch -> exit 1
    r_bad = invoke("report-lint", str(new_json), str(bad_md))
    assert r_bad.returncode == 1, f"{r_bad.stdout}\n{r_bad.stderr}"
    bad_payload = json.loads(r_bad.stdout)
    assert bad_payload["ok"] is False
    bad_codes = {e["code"] for e in bad_payload["errors"]}
    assert {"tier-count-mismatch", "exit-code-mismatch", "unknown-assumption-id"} <= bad_codes

    # 3. verify-receipt clean -> exit 0
    r_rc_ok = invoke("verify-receipt", str(ok_receipt))
    assert r_rc_ok.returncode == 0, f"{r_rc_ok.stdout}\n{r_rc_ok.stderr}"
    assert json.loads(r_rc_ok.stdout)["ok"] is True

    # 4. verify-receipt tampered -> exit 1
    r_rc_bad = invoke("verify-receipt", str(bad_receipt))
    assert r_rc_bad.returncode == 1, f"{r_rc_bad.stdout}\n{r_rc_bad.stderr}"
    assert json.loads(r_rc_bad.stdout)["ok"] is False

    # 5. diff identical -> exit 0
    r_diff_same = invoke("diff", str(old_json), str(old_json))
    assert r_diff_same.returncode == 0, f"{r_diff_same.stdout}\n{r_diff_same.stderr}"
    assert json.loads(r_diff_same.stdout)["exit_code"] == 0

    # 6. diff regression (added CONFIRMED) -> exit 1
    r_diff_reg = invoke("diff", str(old_json), str(new_json))
    assert r_diff_reg.returncode == 1, f"{r_diff_reg.stdout}\n{r_diff_reg.stderr}"
    reg_payload = json.loads(r_diff_reg.stdout)
    assert reg_payload["summary"]["added"] == 1
    assert reg_payload["exit_code"] == 1

    # 7. diff coverage drop with --fail-on-coverage-drop -> exit 3
    r_diff_cov = invoke("diff", str(old_json), str(cov_drop_json), "--fail-on-coverage-drop")
    assert r_diff_cov.returncode == 3, f"{r_diff_cov.stdout}\n{r_diff_cov.stderr}"
    cov_payload = json.loads(r_diff_cov.stdout)
    assert cov_payload["coverage"]["dropped"] is True
    assert cov_payload["exit_code"] == 3


def test_metal_host_build_info_and_cli(lean_overlay: tuple[str, dict[str, str]], tmp_path: Path):
    """Build standalone ObjC `airlean-metal-host` via `scripts/build_native_host.sh` and test
    `--info` plus `NativeCli metal-info` (auto-skips on headless/non-GPU hosts)."""
    if sys.platform != "darwin":
        pytest.skip("Metal host binary requires macOS")

    host_bin = tmp_path / "airlean-metal-host"
    build = subprocess.run(
        [str(REPO_ROOT / "scripts" / "build_native_host.sh"), str(host_bin)],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert build.returncode == 0, f"build_native_host.sh failed:\n{build.stdout}\n{build.stderr}"
    assert host_bin.is_file()

    info = subprocess.run(
        [str(host_bin), "--info"],
        capture_output=True,
        text=True,
        timeout=30,
    )
    data = json.loads(info.stdout)
    if not data.get("available"):
        pytest.skip(f"no Metal GPU available in this environment: {data.get('error')}")

    assert info.returncode == 0
    assert data["ok"] is True
    assert isinstance(data["name"], str) and data["name"]
    assert isinstance(data["registry_id"], int) and data["registry_id"] > 0
    assert isinstance(data["gpu_family"], str) and data["gpu_family"]
    assert isinstance(data["has_unified_memory"], bool)
    assert data["max_threads_per_threadgroup"]["width"] > 0
    assert data["max_threadgroup_memory_length"] > 0

    # Verify Lean `NativeCli metal-info --host-bin ...` bridges to the host binary cleanly
    lean_bin, env = lean_overlay
    runner = tmp_path / "run_metal_info.lean"
    runner.write_text(
        "import Cmd.NativeCli\n\ndef main (args : List String) : IO UInt32 := AIRLean.Cmd.NativeCli.main args\n",
        encoding="utf-8",
    )
    cli_info = subprocess.run(
        [lean_bin, "--run", str(runner), "metal-info", "--host-bin", str(host_bin)],
        cwd=LEAN_DIR,
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert cli_info.returncode == 0, f"{cli_info.stdout}\n{cli_info.stderr}"
    cli_data = json.loads(cli_info.stdout)
    assert cli_data["name"] == data["name"]
    assert cli_data["gpu_family"] == data["gpu_family"]

    # Optional smoke test of `--run` when `xcrun metal` and `xcrun metallib` are available on a real Apple GPU
    if shutil.which("xcrun") and data["gpu_family"].startswith("Apple"):
        src_metal = tmp_path / "smoke.metal"
        src_metal.write_text(
            "#include <metal_stdlib>\nusing namespace metal;\n"
            "kernel void smoke_noop(device uint* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
            "  out[gid] = gid;\n"
            "}\n",
            encoding="utf-8",
        )
        air_path = tmp_path / "smoke.air"
        lib_path = tmp_path / "smoke.metallib"
        c1 = subprocess.run(
            ["xcrun", "-sdk", "macosx", "metal", "-c", str(src_metal), "-o", str(air_path)],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if c1.returncode == 0:
            c2 = subprocess.run(
                ["xcrun", "-sdk", "macosx", "metallib", str(air_path), "-o", str(lib_path)],
                capture_output=True,
                text=True,
                timeout=60,
            )
            if c2.returncode == 0:
                run_res = subprocess.run(
                    [
                        str(host_bin),
                        "--run",
                        str(lib_path),
                        "--kernel",
                        "smoke_noop",
                        "--grid",
                        "32",
                        "--tg",
                        "32",
                    ],
                    capture_output=True,
                    text=True,
                    timeout=30,
                )
                assert run_res.returncode == 0, f"{run_res.stdout}\n{run_res.stderr}"
                run_data = json.loads(run_res.stdout)
                assert run_data["ok"] is True
                assert run_data["status"] == "completed"
                assert run_data["kernel"] == "smoke_noop"
