"""LeanCore-2 tests for the pure Lean 4 Engine Core:
- `lean/AIRLean/Engine/ShardMerge.lean`
- `lean/AIRLean/Engine/ConfigParse.lean`
- `lean/AIRLean/Engine/Sampling.lean`
- `lean/AIRLean/Engine/FindingsCore.lean`
- `lean/Cmd/EngineCmd.lean`

Verifies compilation, zero `partial def`, `scripts/lean_forbidden.py`, `#print axioms`
(standard 3 axioms only), `#eval` behavioral suites across all 4 Engine modules,
byte-for-byte SHA-256 fingerprint parity with `airlean.report.output.fingerprint`,
and all 9 `EngineCmd` JSON-RPC operations.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.report.output import fingerprint as py_fingerprint

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO_ROOT / "lean"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

ENGINE_LEAN_FILES = (
    "AIRLean/Engine/ShardMerge.lean",
    "AIRLean/Engine/ConfigParse.lean",
    "AIRLean/Engine/Sampling.lean",
    "AIRLean/Engine/FindingsCore.lean",
    "Cmd/EngineCmd.lean",
)

ENGINE_LEAN_MODULES = (
    "AIRLean.Engine.ShardMerge",
    "AIRLean.Engine.ConfigParse",
    "AIRLean.Engine.Sampling",
    "AIRLean.Engine.FindingsCore",
    "Cmd.EngineCmd",
)

HEADLINE_THEOREMS = (
    "AIRLean.Engine.ShardMerge.shardMerge_tier_monotone",
    "AIRLean.Engine.ShardMerge.shardMerge_coverage_additive",
    "AIRLean.Engine.ShardMerge.shardComplete_all_present",
    "AIRLean.Engine.ShardMerge.shardComplete_range",
    "AIRLean.Engine.ConfigParse.configMerge_cli_overrides_file",
    "AIRLean.Engine.ConfigParse.configMerge_file_overrides_default",
    "AIRLean.Engine.ConfigParse.configMerge_falls_back_to_default",
    "AIRLean.Engine.ConfigParse.configValidate_rejects_unknown_key",
    "AIRLean.Engine.ConfigParse.parseToml_deterministic",
    "AIRLean.Engine.Sampling.sampleTgs_all_inBounds",
    "AIRLean.Engine.Sampling.sampleTgs_bounded_len",
    "AIRLean.Engine.Sampling.sampleTgs_includes_origin_when_nonempty",
    "AIRLean.Engine.Sampling.sampleTgs_includes_last_corner",
    "AIRLean.Engine.Sampling.sampleTgs_nodup",
    "AIRLean.Engine.FindingsCore.suppress_preserves_count",
    "AIRLean.Engine.FindingsCore.suppress_preserves_tier",
    "AIRLean.Engine.FindingsCore.suppress_marks_when_matched",
    "AIRLean.Engine.FindingsCore.groupFindings_preserves_total",
    "AIRLean.Engine.FindingsCore.sortFindings_tier_ordered",
    "AIRLean.Engine.FindingsCore.fingerprint_deterministic",
    "AIRLean.Engine.FindingsCore.computeStats_percentile_monotone",
)


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    elan_bin = str(Path.home() / ".elan" / "bin")
    path = env.get("PATH", "")
    parts = [p for p in (elan_bin, "/opt/homebrew/bin", "/usr/local/bin") if p not in path.split(":")]
    if parts:
        env["PATH"] = ":".join(parts) + (":" + path if path else "")
    return env


def _ensure_engine_lean_built() -> None:
    proc = subprocess.run(
        ["lake", "build", *ENGINE_LEAN_MODULES],
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + "\n" + proc.stderr


def _run_lean_stdin(snippet: str) -> str:
    _ensure_engine_lean_built()
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet + "\n",
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=180,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + "\n" + proc.stderr
    return proc.stdout


def _parse_print_axioms(output: str) -> dict[str, set[str]]:
    result: dict[str, set[str]] = {}
    no_ax = re.compile(r"^'([^']+)' does not depend on any axioms$")
    has_ax = re.compile(r"^'([^']+)' depends on axioms: \[(.*)\]$", re.DOTALL)
    records: list[str] = []
    for line in output.splitlines():
        if line.startswith("'"):
            records.append(line.strip())
        elif records and line.strip():
            records[-1] += " " + line.strip()
    for rec in records:
        m0 = no_ax.match(rec)
        if m0:
            result[m0.group(1)] = set()
            continue
        m1 = has_ax.match(rec)
        if m1:
            result[m1.group(1)] = {a.strip() for a in m1.group(2).split(",") if a.strip()}
    return result


@pytest.mark.lean
def test_leancore2_files_compile_no_partial_and_forbidden_clean():
    """All 5 Lean files must compile cleanly, contain zero `partial def`, and pass `lean_forbidden.py`."""
    _ensure_engine_lean_built()
    env = _lean_env()
    for rel in ENGINE_LEAN_FILES:
        proc = subprocess.run(
            ["lake", "env", "lean", rel],
            cwd=LEAN_DIR,
            env=env,
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        assert proc.returncode == 0, f"{rel} failed:\n{proc.stdout}\n{proc.stderr}"
        src = (LEAN_DIR / rel).read_text(encoding="utf-8")
        # Strip block and line comments before checking for `partial def` declarations.
        code_only = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
        code_only = re.sub(r"--[^\n]*", "", code_only)
        assert not re.search(r"\bpartial\s+def\b", code_only), f"`partial def` found in {rel}"

    forbidden_proc = subprocess.run(
        [sys.executable, str(REPO_ROOT / "scripts" / "lean_forbidden.py"), str(LEAN_DIR)],
        env=env,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert forbidden_proc.returncode == 0, forbidden_proc.stdout + "\n" + forbidden_proc.stderr


@pytest.mark.lean
def test_leancore2_headline_theorems_standard_axioms_only():
    """Every headline theorem must depend only on `propext`, `Classical.choice`, and `Quot.sound`."""
    snippet = "\n".join(
        [
            *(f"import {mod}" for mod in ENGINE_LEAN_MODULES[:-1]),
            *[f"#print axioms {thm}" for thm in HEADLINE_THEOREMS],
        ]
    )
    stdout = _run_lean_stdin(snippet)
    parsed = _parse_print_axioms(stdout)
    for thm in HEADLINE_THEOREMS:
        assert thm in parsed, f"missing `#print axioms` output for {thm}:\n{stdout}"
        extra = parsed[thm] - STANDARD_AXIOMS
        assert not extra, f"{thm} depends on non-standard axioms: {extra}"


@pytest.mark.lean
def test_leancore2_eval_shard_merge():
    """Behavioral `#eval` checks for `AIRLean.Engine.ShardMerge`."""
    snippet = r"""
import AIRLean.Engine.ShardMerge
open AIRLean.Engine.ShardMerge

def fSusp : ShardFinding := { kind := "oob-write", tier := .suspect, kernel := "k_main", line := 12, message := "oob" }
def fConf : ShardFinding := { kind := "oob-write", tier := .confirmed, kernel := "k_main", line := 12, message := "oob" }
def fDefSup : ShardFinding := { kind := "race", tier := .definite, kernel := "k_race", line := 40, suppressed := true }
def fDefAct : ShardFinding := { kind := "race", tier := .definite, kernel := "k_race", line := 40, suppressed := false }

def s0 : ShardReport :=
  { shardIndex := 0, shardTotal := 3
    findings := [fSusp, fDefSup]
    coverage := { launches := 5, full := 4, represented := 1 }
    stopReasons := [("time_limit", 1)] }

def s1 : ShardReport :=
  { shardIndex := 1, shardTotal := 3
    findings := [fConf]
    coverage := { launches := 7, full := 6, fromCache := 1 }
    stopReasons := [("time_limit", 2), ("no_air", 1)] }

def s2 : ShardReport :=
  { shardIndex := 2, shardTotal := 3
    findings := [fDefAct]
    coverage := { launches := 3, appleReplayed := 3 }
    stopReasons := [] }

def mComplete := mergeShards [s0, s1, s2]
def mIncomplete := mergeShards [s0, s2]

#eval (mComplete.shardsComplete, mComplete.findings.length, mComplete.confirmedCount, mComplete.definiteCount,
       mComplete.suspectCount, mComplete.coverage.launches, mComplete.coverage.full,
       mComplete.exitCode, mComplete.stopReasons,
       mIncomplete.shardsComplete, mIncomplete.missingShardIndices,
       (mComplete.findings.map (fun f => (f.tier.toString, f.suppressed, f.group))))
"""
    stdout = " ".join(_run_lean_stdin(snippet).split())
    assert "(true, 2, 1, 1, 0, 15, 10, 1," in stdout, stdout
    assert '("no_air", 1)' in stdout and '("time_limit", 3)' in stdout, stdout
    assert "false, [1]," in stdout, stdout
    assert '[("confirmed", false, 1), ("definite", false, 2)]' in stdout, stdout


@pytest.mark.lean
def test_leancore2_eval_config_parse():
    """Behavioral `#eval` checks for `AIRLean.Engine.ConfigParse`."""
    snippet = r"""
import AIRLean.Engine.ConfigParse
open AIRLean.Engine.ConfigParse

def sampleToml : String := String.intercalate "\n" [
  "# Top-level defaults",
  "seed = 42",
  "preview = true",
  "[analyze]",
  "max-steps = 100000",
  "time-limit = 12.5",
  "kernel = [\"gemm_f16\", \"softmax\"] # inline comment",
  "[record]",
  "max-bytes = 65536",
  "[[suppress]]",
  "reason = \"known upstream issue\"",
  "kind = \"oob-read\"",
  "kernel = \"legacy_*\""
]

def badToml : String := "[analyze]\nnot-a-real-key = 1\ndebug = true\n"

def testParse : Bool :=
  match parseToml sampleToml with
  | .error _ => false
  | .ok doc =>
    match configValidate doc with
    | .error _ => false
    | .ok vdoc =>
      let fileMap := docToConfigMap vdoc
      let defaults : ConfigMap := [("seed", .int 1), ("analyze.workers", .int 4)]
      let cli : ConfigMap := [("seed", .int 99)]
      let merged := configMerge defaults fileMap cli
      configLookup merged "seed" == some (.int 99) &&
      configLookup merged "preview" == some (.bool true) &&
      configLookup merged "analyze.workers" == some (.int 4) &&
      configLookup merged "analyze.time-limit" == some (.float 125 1) &&
      configLookup merged "analyze.kernel" == some (.arr [.str "gemm_f16", .str "softmax"])

def testRejectBad : Bool :=
  match parseToml badToml with
  | .error _ => false
  | .ok doc =>
    match configValidate doc with
    | .ok _ => false
    | .error errs => errs.length == 2

#eval (testParse, testRejectBad)
"""
    stdout = _run_lean_stdin(snippet)
    assert "(true, true)" in stdout, stdout


@pytest.mark.lean
def test_leancore2_eval_sampling():
    """Behavioral `#eval` checks for `AIRLean.Engine.Sampling`."""
    snippet = r"""
import AIRLean.Engine.Sampling
open AIRLean.Engine.Sampling

def g : Dim3 := ⟨100, 50, 3⟩
def t : Dim3 := ⟨32, 16, 2⟩
def d : Dim3 := gridTgDims g t
def s0 := sampleTgs g t 0
def s1 := sampleTgs g t 1
def s2 := sampleTgs g t 2
def s12 := sampleTgs g t 12
def disjoint := affineOverlapPairs ⟨16, 1, 1⟩ 64 64 4
def overlap := affineOverlapPairs ⟨16, 1, 1⟩ 32 64 4

#eval (d, s0.length, s1, s2, decide (s12.length ≤ 12),
       s12.all (inBoundsB d), s12.contains ⟨0, 0, 0⟩, s12.contains ⟨3, 3, 1⟩,
       disjoint.isEmpty, !overlap.isEmpty)
"""
    stdout = " ".join(_run_lean_stdin(snippet).split())
    assert "{ x := 4, y := 4, z := 2 }" in stdout, stdout
    assert "0, [{ x := 0, y := 0, z := 0 }]" in stdout, stdout
    assert "[{ x := 0, y := 0, z := 0 }, { x := 3, y := 3, z := 1 }]" in stdout, stdout
    assert "true, true, true, true, true, true)" in stdout, stdout


@pytest.mark.lean
def test_leancore2_eval_findings_core_and_python_fingerprint_parity():
    """Behavioral `#eval` checks for `FindingsCore` plus exact SHA-256 parity with Python."""
    cases = [
        ("oob-write", "gemm_kernel", "src/kernels/gemm.metal:42", 100, ""),
        ("race", "reduce_sum", "/abs/path/to/reduce.metal:17", 55, ""),
        ("uninit-read", "conv2d", "", 88, "@conv2d: % = load i32, ptr % #0"),
        ("div-by-zero", "norm_fwd", "", 19, ""),
    ]
    expected_fps = [py_fingerprint(k, kn, src, ln, anc) for k, kn, src, ln, anc in cases]

    lean_fp_exprs = ", ".join(
        f'fingerprintParts {json.dumps(k)} {json.dumps(kn)} {json.dumps(src)} {ln} {json.dumps(anc)}'
        for k, kn, src, ln, anc in cases
    )
    snippet = f"""
import AIRLean.Engine.FindingsCore
open AIRLean.Engine.FindingsCore

def fps : List String := [{lean_fp_exprs}]

def f1 : EngineFinding := {{ tier := .suspect, kind := "oob-read", kernel := "k_b", rule := "r1", line := 20, src := "a.metal:20" }}
def f2 : EngineFinding := {{ tier := .confirmed, kind := "oob-write", kernel := "k_a", rule := "r2", line := 10, src := "b.metal:10" }}
def f3 : EngineFinding := {{ tier := .confirmed, kind := "oob-write", kernel := "k_a", rule := "r2", line := 15, src := "b.metal:15" }}
def f4 : EngineFinding := {{ tier := .definite, kind := "race", kernel := "k_c", rule := "r3", line := 5 }}

def rActive : SuppressionRule := {{ reason := "accepted", kind := some "oob-read", kernel := some "k_*" }}
def rExpired : SuppressionRule := {{ reason := "old", kind := some "race", expired := true }}

def sup := applySuppressions [rActive, rExpired] [f1, f2, f3, f4]
def sorted := sortFindings sup
def grouped := groupFindings sorted

def recs : List StageTiming := [
  {{ stage := "stage_a", durationUs := 10000, rssBytes := 100, calls := 1, stopReason := "ok" }},
  {{ stage := "stage_b", durationUs := 20000, rssBytes := 250, calls := 2, stopReason := "time limit" }},
  {{ stage := "stage_b", durationUs := 50000, rssBytes := 300, calls := 1, stopReason := "ok" }},
  {{ stage := "stage_b", durationUs := 100000, rssBytes := 400, calls := 1, stopReason := "out of memory" }}
]
def tel := summarizeTelemetry recs

#eval (fps,
       sup.length,
       (sup.filter (·.suppressed)).length,
       sorted.map (fun f => f.tier.toString),
       grouped.length,
       (grouped.map (fun g => g.items.length)).sum,
       tel.overall.count, tel.overall.mean, tel.overall.p50, tel.overall.p95, tel.overall.max,
       tel.peakRssBytes, tel.stopReasonCounts)
"""
    stdout = " ".join(_run_lean_stdin(snippet).split())
    for fp in expected_fps:
        assert fp in stdout, f"expected Lean SHA-256 fingerprint {fp!r} in:\n{stdout}"
    assert '["confirmed", "confirmed", "definite", "suspect"]' in stdout, stdout
    assert '("oom", 1)' in stdout and '("time_limit", 1)' in stdout and '("ok", 2)' in stdout, stdout
    assert "4, 45000, 20000, 50000, 100000, 400," in stdout, stdout


@pytest.mark.lean
def test_leancore2_eval_engine_cmd_all_9_ops():
    """Verify all 9 JSON-RPC ops + unknown-op error handling in `Cmd/EngineCmd.lean`."""
    requests = [
        {"op": "ping"},
        {
            "op": "shard_merge",
            "reports": [
                {
                    "shard": {"index": 0, "total": 2},
                    "findings": [{"kind": "oob-read", "tier": "suspect", "kernel": "k1", "line": 7}],
                    "coverage": {"launches": 3, "full": 3},
                },
                {
                    "shard": {"index": 1, "total": 2},
                    "findings": [{"kind": "oob-read", "tier": "confirmed", "kernel": "k1", "line": 7}],
                    "coverage": {"launches": 4, "full": 4},
                },
            ],
        },
        {
            "op": "config_parse",
            "text": "[analyze]\nmax-steps = 500\nseed = 7\n",
            "defaults": {"analyze.seed": 1, "analyze.workers": 2},
            "cli": {"analyze.seed": 99},
        },
        {
            "op": "config_validate",
            "text": "[analyze]\nbogus-key = 1\n",
        },
        {
            "op": "sample_tgs",
            "grid": [64, 32, 1],
            "tg": [16, 16, 1],
            "budget": 6,
        },
        {
            "op": "group_findings",
            "findings": [
                {"tier": "suspect", "kind": "oob-read", "kernel": "k", "rule": "r1", "line": 9},
                {"tier": "confirmed", "kind": "oob-write", "kernel": "k", "rule": "r2", "line": 3},
                {"tier": "confirmed", "kind": "oob-write", "kernel": "k", "rule": "r2", "line": 8},
            ],
        },
        {
            "op": "apply_suppressions",
            "findings": [
                {"tier": "definite", "kind": "race", "kernel": "k_match", "line": 4},
                {"tier": "confirmed", "kind": "oob-write", "kernel": "k_keep", "line": 5},
            ],
            "rules": [
                {"reason": "known race", "kind": "race", "kernel": "k_*"},
            ],
        },
        {
            "op": "fingerprint_finding",
            "finding": {"kind": "oob-write", "kernel": "gemm", "src": "dir/gemm.metal:12", "line": 12},
        },
        {
            "op": "telemetry_summary",
            "records": [
                {"stage": "stage_a", "duration_ms": 12.5, "peak_rss_bytes": 1024, "calls": 1},
                {"stage": "stage_b", "duration_ms": 37.5, "peak_rss_bytes": 2048, "calls": 2},
            ],
        },
        {"op": "no_such_op"},
    ]

    lean_lines = [
        "import Cmd.EngineCmd",
        "open Lean AIRLean.Cmd.EngineCmd",
        "def runReq (s : String) : IO Unit := do",
        "  match Json.parse s with",
        '  | .error e => IO.println s!"PARSE_ERR:{e}"',
        "  | .ok j =>",
        "    let res ← handleRequest j",
        "    IO.println res.compress",
    ]
    for req in requests:
        payload = json.dumps(req)
        lean_lines.append(f"#eval runReq {json.dumps(payload)}")

    stdout = _run_lean_stdin("\n".join(lean_lines))
    responses = [json.loads(line) for line in stdout.splitlines() if line.strip().startswith("{")]
    assert len(responses) == len(requests), stdout

    # 0: ping
    assert responses[0]["ok"] is True
    assert set(responses[0]["ops"]) == {
        "ping",
        "shard_merge",
        "config_parse",
        "config_validate",
        "sample_tgs",
        "group_findings",
        "apply_suppressions",
        "fingerprint_finding",
        "telemetry_summary",
    }

    # 1: shard_merge
    assert responses[1]["ok"] is True
    rep = responses[1]["report"]
    assert rep["shards"]["complete"] is True
    assert rep["coverage"]["launches"] == 7
    assert rep["summary"] == {"total": 1, "confirmed": 1, "definite": 0, "suspect": 0}
    assert rep["exit_code"] == 1

    # 2: config_parse
    assert responses[2]["ok"] is True
    assert responses[2]["merged"]["analyze.seed"] == 99
    assert responses[2]["merged"]["analyze.max-steps"] == 500
    assert responses[2]["merged"]["analyze.workers"] == 2

    # 3: config_validate (rejects unknown key)
    assert responses[3]["ok"] is True
    assert responses[3]["valid"] is False
    assert any("bogus-key" in e for e in responses[3]["errors"])

    # 4: sample_tgs
    assert responses[4]["ok"] is True
    assert responses[4]["tg_dims"] == [4, 2, 1]
    assert responses[4]["count"] <= 6
    assert responses[4]["tgs"][0] == [0, 0, 0]
    assert [3, 1, 0] in responses[4]["tgs"]

    # 5: group_findings
    assert responses[5]["ok"] is True
    assert responses[5]["total"] == 3
    assert responses[5]["group_count"] == 2
    assert responses[5]["sorted"][0]["tier"] == "confirmed"
    assert responses[5]["sorted"][-1]["tier"] == "suspect"

    # 6: apply_suppressions
    assert responses[6]["ok"] is True
    assert responses[6]["total"] == 2
    assert responses[6]["suppressed_count"] == 1
    assert responses[6]["findings"][0]["suppressed"] is True
    assert responses[6]["findings"][0]["suppressed_reason"] == "known race"
    assert responses[6]["findings"][1]["suppressed"] is False

    # 7: fingerprint_finding (matches Python byte-for-byte)
    assert responses[7]["ok"] is True
    assert responses[7]["fingerprint"] == py_fingerprint("oob-write", "gemm", "dir/gemm.metal:12", 12)
    assert responses[7]["place"] == "gemm.metal:12"

    # 8: telemetry_summary
    assert responses[8]["ok"] is True
    summ = responses[8]["summary"]
    assert summ["overall"]["count"] == 2
    assert summ["overall"]["total_ms"] == 50.0
    assert summ["overall"]["mean_ms"] == 25.0
    assert summ["overall"]["max_ms"] == 37.5
    assert summ["peak_rss_bytes"] == 2048
    assert summ["total_calls"] == 3

    # 9: unknown op
    assert responses[9]["ok"] is False
    assert "unknown op" in responses[9]["error"]
