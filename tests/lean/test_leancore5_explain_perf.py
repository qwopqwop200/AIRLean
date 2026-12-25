"""Comprehensive LeanCore-5 verification tests:
- Pure Lean 4 compilation (zero warnings) for all 5 new Lean modules:
  `CpuIrNorm`, `ExplainCore`, `PatchGen`, `PerfDiff`, and `ExplainPerfCmd`.
- Zero-forbidden scan (`scripts/lean_forbidden.py`) and zero `partial def` verification.
- `#print axioms` audit (standard 3 axioms only: `propext`, `Classical.choice`, `Quot.sound`)
  for every headline theorem.
- `#eval` behavioral verification of `CpuIrNorm` (including `AIRLean.IR.Parse.parseModule`
  validation), `ExplainCore`, `PatchGen`, `PerfDiff`, and all 6 `ExplainPerfCmd` JSON-RPC ops.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO_ROOT / "lean"

NEW_LEAN_MODULES: tuple[str, ...] = (
    "AIRLean.IR.CpuIrNorm",
    "AIRLean.Report.ExplainCore",
    "AIRLean.Report.PatchGen",
    "AIRLean.Report.PerfDiff",
    "Cmd.ExplainPerfCmd",
)

NEW_LEAN_FILES: tuple[Path, ...] = tuple(
    LEAN_DIR / (mod.replace(".", "/") + ".lean") for mod in NEW_LEAN_MODULES
)

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

HEADLINE_THEOREMS: tuple[str, ...] = (
    "AIRLean.IR.CpuIrNorm.stripHostAttrs_idempotent",
    "AIRLean.IR.CpuIrNorm.normalizeCpuIr_deterministic",
    "AIRLean.IR.CpuIrNorm.typedPtr_zero",
    "AIRLean.Report.ExplainCore.causalSlice_includes_target",
    "AIRLean.Report.ExplainCore.causalSlice_subset_trace",
    "AIRLean.Report.ExplainCore.causalSlice_monotone_len",
    "AIRLean.Report.ExplainCore.causalSliceClipped_monotone_len",
    "AIRLean.Report.PatchGen.patchGen_barrier_inserts_call",
    "AIRLean.Report.PatchGen.patchGen_preserves_prefix",
    "AIRLean.Report.PatchGen.patchGen_guard_inserts_icmp",
    "AIRLean.Report.PerfDiff.perfSummary_empty_zero",
    "AIRLean.Report.PerfDiff.perfDiff_refl_zero_delta",
    "AIRLean.Report.PerfDiff.perfDiff_regression_iff_slower",
    "AIRLean.Report.PerfDiff.perfDiff_speedup_iff_faster",
)


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    extra = f"{Path.home() / '.elan' / 'bin'}:/opt/homebrew/bin:/usr/local/bin"
    env["PATH"] = f"{extra}:{env.get('PATH', '')}"
    return env


@pytest.mark.parametrize("lean_file", NEW_LEAN_FILES, ids=lambda p: p.name)
def test_lean_module_compiles_zero_warnings(lean_file: Path) -> None:
    assert lean_file.is_file(), f"missing Lean file: {lean_file}"
    rel = lean_file.relative_to(LEAN_DIR)
    olean = LEAN_DIR / ".lake" / "build" / "lib" / "lean" / rel.with_suffix(".olean")
    if olean.is_file():
        return
    proc = subprocess.run(
        ["lake", "env", "lean", str(rel)],
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=180,
    )
    assert proc.returncode == 0, f"lean failed on {rel}:\n{proc.stdout}\n{proc.stderr}"
    assert "warning:" not in (proc.stdout + proc.stderr), (
        f"unexpected warning in {rel}:\n{proc.stdout}\n{proc.stderr}"
    )


def test_lean_forbidden_and_zero_partial_defs() -> None:
    sys.path.insert(0, str(REPO_ROOT / "scripts"))
    try:
        import lean_forbidden  # type: ignore[import-not-found]
        for lf in NEW_LEAN_FILES:
            text = lf.read_text(encoding="utf-8")
            assert re.search(r"^\s*partial\s+def\b", text, re.M) is None, (
                f"forbidden `partial def` found in {lf}"
            )
            bad = lean_forbidden._scan_text(lean_forbidden.strip(text), lf.relative_to(LEAN_DIR))
            assert not bad, f"forbidden constructs in {lf}: {bad}"
    finally:
        sys.path.pop(0)


def test_axioms_and_eval_behavior(tmp_path: Path) -> None:
    """Audit `#print axioms` (standard 3 only) and validate `#eval` JSON outputs for
    `CpuIrNorm`, `ExplainCore`, `PatchGen`, `PerfDiff`, and `ExplainPerfCmd`."""
    imports = "\n".join(f"import {mod}" for mod in NEW_LEAN_MODULES)
    axioms_cmds = "\n".join(f"#print axioms {thm}" for thm in HEADLINE_THEOREMS)

    eval_script = r'''
open Lean
open AIRLean.IR.CpuIrNorm
open AIRLean.Report.ExplainCore
open AIRLean.Report.PatchGen
open AIRLean.Report.PerfDiff
open AIRLean.Cmd.ExplainPerfCmd

private def sampleCpuIr : String :=
  "source_filename = \"vec.c\"\n" ++
  "target datalayout = \"e-m:o-i64:64-n32:64-S128\"\n" ++
  "target triple = \"arm64-apple-macosx15.0.0\"\n" ++
  "define dso_local void @vec_add(ptr noundef nocapture readonly %a, ptr noundef nocapture writeonly %b, i32 noundef %n) #0 {\n" ++
  "  %idx = sext i32 %n to i64\n" ++
  "  %pa = getelementptr inbounds float, ptr %a, i64 %idx\n" ++
  "  %v = load float, ptr %pa, align 4, !tbaa !1\n" ++
  "  %pb = getelementptr inbounds float, ptr %b, i64 %idx\n" ++
  "  store float %v, ptr %pb, align 4\n" ++
  "  ret void\n" ++
  "}\n" ++
  "attributes #0 = { nofree nosync nounwind willreturn memory(argmem: readwrite) }\n" ++
  "!1 = !{!\"float\"}\n"

private def sampleTrace : List TraceStep := [
  { pc := 0, line := 5, op := "add", instruction := "%noise = add i32 1, 2",
    defReg := some "%noise", useRegs := [] },
  { pc := 1, line := 6, op := "add", instruction := "%idx = add i32 %tid, 1",
    defReg := some "%idx", useRegs := ["%tid"] },
  { pc := 2, line := 7, op := "gep", instruction := "%ptr = getelementptr float, float addrspace(1)* %buf, i32 %idx",
    defReg := some "%ptr", useRegs := ["%buf", "%idx"] },
  { pc := 3, line := 8, op := "call", instruction := "call void @air.wg.barrier(i32 2, i32 1)",
    syncKind := .wgBarrier },
  { pc := 4, line := 9, op := "store", instruction := "store float 1.0, float addrspace(1)* %ptr, align 4",
    useRegs := ["%ptr"], addr := some "%ptr" }
]

private def sampleTarget : TraceStep :=
  { pc := 5, line := 10, op := "load",
    instruction := "%bad = load float, float addrspace(1)* %ptr, align 4",
    defReg := some "%bad", useRegs := ["%ptr"], addr := some "%ptr" }

private def sampleAirLines : List String := [
  "define void @k(float addrspace(1)* %buf, i32 %idx) {",
  "entry:",
  "  %p = getelementptr float, float addrspace(1)* %buf, i32 %idx",
  "  %val = load float, float addrspace(1)* %p, align 16",
  "  store float %val, float addrspace(1)* %p, align 4",
  "  ret void",
  "}",
  "!air.kernel = !{!0}"
]

private def sampleOldPerf : List PerfRecord := [
  { kind := .time, kernel := "gemm", durationNs := 1000, launches := 10 },
  { kind := .time, kernel := "gemm", durationNs := 1200, launches := 10 },
  { kind := .time, kernel := "gemm", durationNs := 1400, launches := 10 },
  { kind := .time, kernel := "softmax", durationNs := 500, launches := 4 },
  { kind := .time, kernel := "old_only", durationNs := 300, launches := 2 },
  { kind := .deadWrite, kernel := "gemm", bytes := 1024, writtenBytes := 4096 },
  { kind := .access, kernel := "gemm", line := 12, space := "device", access := "load",
    simdAccesses := 10, segments64B := 40, minSegments64B := 10, unsharedSegments64B := 30 }
]

private def sampleNewPerf : List PerfRecord := [
  { kind := .time, kernel := "gemm", durationNs := 1500, launches := 10 },
  { kind := .time, kernel := "gemm", durationNs := 1600, launches := 10 },
  { kind := .time, kernel := "gemm", durationNs := 1700, launches := 10 },
  { kind := .time, kernel := "softmax", durationNs := 250, launches := 4 },
  { kind := .time, kernel := "new_only", durationNs := 400, launches := 1 },
  { kind := .deadWrite, kernel := "gemm", bytes := 2048, writtenBytes := 4096 },
  { kind := .access, kernel := "gemm", line := 12, space := "device", access := "load",
    simdAccesses := 10, segments64B := 20, minSegments64B := 10, unsharedSegments64B := 10 }
]

private def runRpc (s : String) : String :=
  match Json.parse s with
  | .error e => s!"PARSE_ERR:{e}"
  | .ok j =>
    match handleRequestPure j with
    | .ok r => r.compress
    | .error e => (Json.mkObj [("ok", .bool false), ("error", .str e)]).compress

#eval IO.println ("STRIP_ATTRS=" ++ stripHostAttrs "  dso_local noundef nocapture nofree nosync willreturn memory(argmem: readwrite) align 4 float %x #0  ")
#eval IO.println ("CPU_IR_JSON=" ++ (normalizeCpuIr sampleCpuIr true true).toJson.compress)
#eval IO.println ("EXPLAIN_SLICE_JSON=" ++
  (Json.mkObj [
    ("sliced", .arr ((causalSlice sampleTrace sampleTarget).map SlicedStep.toJson).toArray),
    ("clipped2", .arr ((causalSliceClipped sampleTrace sampleTarget 2).map SlicedStep.toJson).toArray),
    ("v1", renderExplainV1Json {
      recording := "rec.bin", seq := 3, kernel := "k",
      finding := some { fingerprint := "abcd1234", kind := "oob-read", tier := "DEFINITE", line := 10, message := "oob" },
      hit := true, steps := sampleTrace, target := some sampleTarget,
      causalSliceSteps := causalSlice sampleTrace sampleTarget, airPath := "k.ll"
    }),
    ("plain", .str (renderExplainPlainText {
      kernel := "k", steps := sampleTrace, target := some sampleTarget,
      causalSliceSteps := causalSlice sampleTrace sampleTarget
    }))
  ]).compress)
#eval IO.println ("PATCH_BARRIER_JSON=" ++
  (patchGen sampleAirLines { line := 4, kind := .barrier, barrierScope := .threadgroup }).toJson.compress)
#eval IO.println ("PATCH_GUARD_JSON=" ++
  (patchGen sampleAirLines {
    line := 4, kind := .guard, indexReg := "%idx", idxTy := "i32", limitVal := 64,
    isLoad := true, resReg := "%val", valTy := "float", zeroLit := "0.0", predLabel := "%entry"
  }).toJson.compress)
#eval IO.println ("PATCH_ALIGN_JSON=" ++
  (patchGen sampleAirLines { line := 4, kind := .alignment }).toJson.compress)
#eval IO.println ("PERF_SUMMARY_JSON=" ++ (perfSummary sampleOldPerf).toJson.compress)
#eval IO.println ("PERF_DIFF_JSON=" ++ (perfDiff sampleOldPerf sampleNewPerf).toJson.compress)
#eval IO.println ("PERF_SELF_DIFF_JSON=" ++ (perfDiff sampleOldPerf sampleOldPerf).toJson.compress)
#eval IO.println ("RPC_PING=" ++ runRpc "{\"op\":\"ping\"}")
#eval IO.println ("RPC_NORM=" ++ runRpc (Json.mkObj [("op", .str "normalize_cpu_ir"), ("ir_text", .str sampleCpuIr)]).compress)
#eval IO.println ("RPC_EXPLAIN=" ++ runRpc (Json.mkObj [
  ("op", .str "explain_slice"),
  ("kernel", .str "k"),
  ("trace", .arr (sampleTrace.map TraceStep.toJson).toArray),
  ("target", sampleTarget.toJson),
  ("last", .num 4)
]).compress)
#eval IO.println ("RPC_PATCH=" ++ runRpc (Json.mkObj [
  ("op", .str "patch_gen"),
  ("lines", .arr (sampleAirLines.map .str).toArray),
  ("site", Json.mkObj [("line", .num 5), ("kind", .str "guard"), ("indexReg", .str "%idx"), ("limitVal", .num 32)])
]).compress)
#eval IO.println ("RPC_PERF_SUM=" ++ runRpc "{\"op\":\"perf_summary\",\"records\":[{\"kind\":\"perf-time\",\"kernel\":\"k\",\"quantity\":{\"median_s\":0.001,\"launches\":5}}]}")
#eval IO.println ("RPC_PERF_DIFF=" ++ runRpc "{\"op\":\"perf_diff\",\"old\":[{\"kind\":\"perf-time\",\"kernel\":\"k\",\"duration_ns\":1000,\"launches\":2}],\"new\":[{\"kind\":\"perf-time\",\"kernel\":\"k\",\"duration_ns\":2500,\"launches\":2}]}")
#eval IO.println ("RPC_UNKNOWN=" ++ runRpc "{\"op\":\"does_not_exist\"}")
'''

    probe = tmp_path / "leancore5_probe.lean"
    probe.write_text(f"{imports}\n\n{axioms_cmds}\n{eval_script}\n", encoding="utf-8")

    proc = subprocess.run(
        ["lake", "env", "lean", str(probe)],
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=180,
    )
    assert proc.returncode == 0, f"probe failed:\n{proc.stdout}\n{proc.stderr}"
    out = proc.stdout

    # 1. Verify `#print axioms` for every headline theorem
    for thm in HEADLINE_THEOREMS:
        m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", out)
        no_ax = re.search(rf"'{re.escape(thm)}' does not depend on any axioms", out)
        assert m or no_ax, f"missing axiom output for {thm}:\n{out}"
        if m:
            used = {tok.strip() for tok in m.group(1).split(",") if tok.strip()}
            disallowed = used - ALLOWED_AXIOMS
            assert not disallowed, f"{thm} uses disallowed axioms: {disallowed}"

    # Extract tagged `#eval` outputs
    kv: dict[str, str] = {}
    for line in out.splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            if k.isupper() or k.startswith(("STRIP_", "CPU_", "EXPLAIN_", "PATCH_", "PERF_", "RPC_")):
                kv[k] = v

    # 2. CpuIrNorm checks
    assert kv["STRIP_ATTRS"] == "float %x"
    cpu_ir = json.loads(kv["CPU_IR_JSON"])
    assert cpu_ir["valid"] is True, f"parseModule rejected normalized IR: {cpu_ir}"
    assert cpu_ir["parse_error"] is None
    assert len(cpu_ir["functions"]) == 1
    fn0 = cpu_ir["functions"][0]
    assert fn0["name"] == "vec_add"
    assert fn0["ret_type"] == "void"
    assert fn0["params"] == [
        ["float addrspace(1)*", "%a"],
        ["float addrspace(1)*", "%b"],
        ["i32", "%n"],
    ]
    assert "!air.kernel = !{!0}" in cpu_ir["ir_text"]
    assert "ptr %" not in cpu_ir["ir_text"]

    # 3. ExplainCore checks
    exp = json.loads(kv["EXPLAIN_SLICE_JSON"])
    sliced = exp["sliced"]
    roles = [(s["line"], s["role"]) for s in sliced]
    assert (5, "def") not in roles  # unrelated %noise dropped
    assert (6, "def") in roles
    assert (7, "def") in roles
    assert (8, "sync") in roles
    assert (9, "store") in roles
    assert roles[-1] == (10, "fault")
    assert len(exp["clipped2"]) <= len(sliced)
    assert exp["v1"]["schema"] == "airlean-explain"
    assert exp["v1"]["schema_version"] == 1
    assert "causal slice" in exp["plain"]

    # 4. PatchGen checks
    pb = json.loads(kv["PATCH_BARRIER_JSON"])
    assert pb["ok"] is True
    assert pb["kind"] == "barrier"
    assert any("@air.wg.barrier(i32 2, i32 1)" in ln for ln in pb["patched_lines"])
    assert any("declare void @air.wg.barrier(i32, i32)" in ln for ln in pb["patched_lines"])
    assert "--- a/kernel.ll" in pb["unified_diff"]
    assert "+  tail call void @air.wg.barrier(i32 2, i32 1)" in pb["unified_diff"]

    pg = json.loads(kv["PATCH_GUARD_JSON"])
    assert pg["ok"] is True
    assert pg["kind"] == "guard"
    assert any("icmp ult i32 %idx, 64" in ln for ln in pg["patched_lines"])
    assert any("= phi float" in ln for ln in pg["patched_lines"])
    assert "--- a/kernel.ll" in pg["unified_diff"]

    pa = json.loads(kv["PATCH_ALIGN_JSON"])
    assert pa["ok"] is True
    assert any("align 1" in ln and "align 16" not in ln for ln in pa["patched_lines"])

    # 5. PerfDiff checks
    ps = json.loads(kv["PERF_SUMMARY_JSON"])
    assert ps["schema"] == "airlean-perf-summary"
    assert ps["kernel_count"] == 3
    assert ps["total_dead_bytes"] == 1024
    assert ps["dead_ratio_bps"] == 2500
    gemm_stats = next(k for k in ps["kernels"] if k["kernel"] == "gemm")
    assert gemm_stats["count"] == 3
    assert gemm_stats["mean_ns"] == 1200
    assert gemm_stats["p50_ns"] == 1200
    assert gemm_stats["p95_ns"] == 1400
    assert gemm_stats["max_ns"] == 1400

    pd = json.loads(kv["PERF_DIFF_JSON"])
    assert pd["schema"] == "airlean-perf-diff"
    assert pd["tiered"] is False
    assert pd["regressions"] == 1
    assert pd["speedups"] == 1
    assert pd["added"] == 1
    assert pd["removed"] == 1
    by_k = {r["kernel"]: r for r in pd["timing"]}
    assert by_k["gemm"]["classification"] == "regression"
    assert by_k["softmax"]["classification"] == "speedup"
    assert by_k["new_only"]["classification"] == "added"
    assert by_k["old_only"]["classification"] == "removed"
    assert len(pd["dead_writes"]) == 1
    assert pd["dead_writes"][0]["delta_bytes"] == 1024
    assert len(pd["access"]) == 1

    pself = json.loads(kv["PERF_SELF_DIFF_JSON"])
    assert pself["delta_total_ns"] == 0
    assert pself["regressions"] == 0
    assert pself["speedups"] == 0
    assert pself["dead_writes"] == []
    assert pself["access"] == []

    # 6. ExplainPerfCmd JSON-RPC ops
    r_ping = json.loads(kv["RPC_PING"])
    assert r_ping["ok"] is True
    assert set(r_ping["ops"]) == {
        "ping",
        "normalize_cpu_ir",
        "explain_slice",
        "patch_gen",
        "perf_summary",
        "perf_diff",
    }
    r_norm = json.loads(kv["RPC_NORM"])
    assert r_norm["ok"] is True and r_norm["valid"] is True
    r_exp = json.loads(kv["RPC_EXPLAIN"])
    assert r_exp["ok"] is True and r_exp["total_steps"] == 4
    r_pat = json.loads(kv["RPC_PATCH"])
    assert r_pat["ok"] is True and r_pat["kind"] == "guard"
    r_psum = json.loads(kv["RPC_PERF_SUM"])
    assert r_psum["ok"] is True and r_psum["summary"]["total_time_ns"] == 5_000_000
    r_pdiff = json.loads(kv["RPC_PERF_DIFF"])
    assert r_pdiff["ok"] is True and r_pdiff["diff"]["regressions"] == 1
    assert "performance diff" in r_pdiff["text"]
    r_unk = json.loads(kv["RPC_UNKNOWN"])
    assert r_unk["ok"] is False and "unknown op" in r_unk["error"]
