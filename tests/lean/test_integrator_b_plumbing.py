"""Integrator-B plumbing tests:
1. `AIRLean.IR.Parse`: empty volatile inline-asm barrier `call void asm sideeffect "", ""()`
   parses cleanly as a no-op barrier while non-empty inline asm fails closed.
2. `AIRLean.Verdict.AirInfo`: `argJson` exports `type_size`, `align_size`, `buffer_size`,
   `builtin`, and `kernelAnswer` exports `max_work_group_size` (preserving all existing keys).
3. `AIRLean.Verdict.Observed`: `"cross-framework"` rule registered in `Observed.rules`.
4. `AIRLean.Verdict.Seal`: `"wavecheck"`, `"opt_gate"`, `"litmus_gate"`, and `"cross-framework"`
   authorized in `Seal.allowed` (fail-closed for unauthorized deciders).
5. `lean/ffi/metal_host.m` (`airlean-metal-host`): `--info` and `--record` CLI validation
   and `posix_spawn` execution.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO / "lean"

TARGET_LEAN_MODULES = [
    "AIRLean.IR.Parse",
    "AIRLean.IR.ParseProof",
    "AIRLean.Verdict.AirInfo",
    "AIRLean.Verdict.Observed",
    "AIRLean.Verdict.Seal",
]

_BUILT = False


def _ensure_lean_built() -> None:
    global _BUILT
    if _BUILT:
        return
    cp = subprocess.run(
        ["lake", "build", *TARGET_LEAN_MODULES],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert cp.returncode == 0, cp.stdout + "\n" + cp.stderr
    _BUILT = True


def _run_lean_eval(snippet: str) -> str:
    _ensure_lean_built()
    cp = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=180,
    )
    assert cp.returncode == 0, cp.stdout + "\n" + cp.stderr
    return cp.stdout


@pytest.mark.lean
def test_parse_empty_asm_barrier_and_reject_nonempty():
    """Empty volatile `call void asm sideeffect "", ""()` parses cleanly; non-empty asm fails closed."""
    snippet = r'''
import AIRLean.IR.Parse

open AIRLean.IR AIRLean.IR.Parse

def mkMod (bodyLine : String) : ByteArray :=
  (String.intercalate "\n" [
    "define void @k(float addrspace(1)* %a) {",
    "entry:",
    "  " ++ bodyLine,
    "  ret void",
    "}"
  ]).toUTF8

def checkOk (line : String) : Bool :=
  match parseModule (mkMod line) with
  | .ok m =>
    match m.functions.head? with
    | some fn =>
      match fn.blocks[0]? with
      | some blk =>
        match blk.instrs[0]? with
        | some ins =>
          ins.res == none && ins.ty == .void &&
          match ins.op with
          | .call callee _ args _ => callee == "llvm.dbg.asm_barrier" && args.isEmpty
          | _ => false
        | none => false
      | none => false
    | none => false
  | .error _ => false

def checkErrAsm (line : String) : Bool :=
  match parseModule (mkMod line) with
  | .error e => e.msg == "inline asm is not supported"
  | .ok _ => false

#eval do
  let okBasic := checkOk "call void asm sideeffect \"\", \"\"()"
  let okTail := checkOk "tail call void asm sideeffect \"\", \"\"() #0"
  let rejNop := checkErrAsm "call void asm \"nop\", \"\"()"
  let rejSideNop := checkErrAsm "call void asm sideeffect \"nop\", \"\"()"
  let rejClobber := checkErrAsm "call void asm sideeffect \"\", \"~{memory}\"()"
  let rejArgs := checkErrAsm "call void asm sideeffect \"\", \"\"(i32 0)"
  let rejNonVolatile := checkErrAsm "call void asm \"\", \"\"()"
  let rejRet := checkErrAsm "%x = call i32 asm sideeffect \"\", \"\"()"
  IO.println s!"ASM_PARSE:{okBasic},{okTail},{rejNop},{rejSideNop},{rejClobber},{rejArgs},{rejNonVolatile},{rejRet}"
'''
    out = _run_lean_eval(snippet)
    assert "ASM_PARSE:true,true,true,true,true,true,true,true" in out, out


@pytest.mark.lean
def test_airinfo_exports_sizes_builtin_and_mwg():
    """`AirInfo.argJson` exports `type_size`/`align_size`/`buffer_size`/`builtin` and `kernelAnswer` exports `max_work_group_size`."""
    snippet = r'''
import AIRLean.Verdict.AirInfo

open Lean AIRLean.Verdict.AirInfo

def sampleLL : ByteArray :=
  (String.intercalate "\n" [
    "define void @test_k(float addrspace(1)* %a, i32 %tid) {",
    "entry:",
    "  store float 1.000000e+00, float addrspace(1)* %a, align 4",
    "  ret void",
    "}",
    "!air.kernel = !{!0}",
    "!0 = !{void (float addrspace(1)*, i32)* @test_k, !1, !2, !5}",
    "!1 = !{}",
    "!2 = !{!3, !4}",
    "!3 = !{i32 0, !\"air.buffer\", !\"air.location_index\", i32 0, i32 1, !\"air.read_write\", !\"air.address_space\", i32 1, !\"air.arg_type_size\", i32 4, !\"air.arg_type_align_size\", i32 4, !\"air.buffer_size\", i32 1024, !\"air.arg_type_name\", !\"float\", !\"air.arg_name\", !\"a\"}",
    "!4 = !{i32 1, !\"air.thread_position_in_grid\", !\"air.arg_type_name\", !\"uint\", !\"air.arg_name\", !\"tid\"}",
    "!5 = !{!\"air.max_work_group_size\", i32 256}"
  ]).toUTF8

#eval do
  let j := kernelAnswer sampleLL "test_k"
  IO.println ("AIRINFO_JSON:" ++ j.compress)
'''
    out = _run_lean_eval(snippet)
    line = next(ln for ln in out.splitlines() if ln.startswith("AIRINFO_JSON:"))
    payload = json.loads(line.split("AIRINFO_JSON:", 1)[1])
    assert payload["parsed"] is True
    assert payload["max_work_group_size"] == 256
    assert payload["store_kind"] == "float"
    assert len(payload["args"]) == 2

    arg0 = payload["args"][0]
    assert arg0["index"] == 0
    assert arg0["kind"] == "buffer"
    assert arg0["name"] == "a"
    assert arg0["type_name"] == "float"
    assert arg0["elem"] == "float"
    assert arg0["address_space"] == 1
    assert arg0["location_index"] == 0
    assert arg0["access"] == "read_write"
    assert arg0["unused"] is False
    assert arg0["type_size"] == 4
    assert arg0["align_size"] == 4
    assert arg0["buffer_size"] == 1024
    assert arg0["builtin"] is None

    arg1 = payload["args"][1]
    assert arg1["index"] == 1
    assert arg1["kind"] == "builtin"
    assert arg1["builtin"] == "air.thread_position_in_grid"
    assert arg1["type_size"] is None
    assert arg1["align_size"] is None
    assert arg1["buffer_size"] is None


@pytest.mark.lean
def test_observed_cross_framework_and_seal_sources():
    """`Observed.missing` wires `"cross-framework"` and `Seal.allowed` authorizes `"wavecheck"`, `"opt_gate"`, `"litmus_gate"`."""
    snippet = r'''
import AIRLean.Verdict.Observed
import AIRLean.Verdict.Seal

open Lean AIRLean.Verdict

#eval do
  let okJson := Json.mkObj [
    ("blamed", .str "mlx"),
    ("kind", .str "value"),
    ("reps", .num 3),
    ("fresh", .str "REPRODUCED"),
    ("blamed_status", .str "confirmed"),
    ("own_cpu_status", .str "unchecked"),
    ("peers", .arr #[Json.mkObj [("framework", .str "candle"), ("status", .str "within")]])
  ]
  let noPeerJson := Json.mkObj [
    ("blamed", .str "mlx"),
    ("kind", .str "value"),
    ("reps", .num 3),
    ("fresh", .str "REPRODUCED"),
    ("blamed_status", .str "confirmed"),
    ("own_cpu_status", .str "unchecked"),
    ("peers", .arr #[])
  ]
  let obsOk := Observed.missing "cross-framework" okJson == some []
  let obsFail := match Observed.missing "cross-framework" noPeerJson with
    | some xs => !xs.isEmpty
    | none => false

  let mkClaim (src : String) : Seal.Claim := {
    source := src, kind := "gate-finding", tier := Seal.CONFIRMED,
    kernel := "", line := none, rule := "", observed := "", hasThread := false
  }
  let mkRec (dec src : String) : Seal.Record := {
    decider := dec, source := src, kind := "gate-finding", tier := Seal.CONFIRMED
  }
  let sealOptOk := (Seal.verifySeals [mkRec "verdictcheck" "opt_gate"] [mkClaim "opt_gate"]).isEmpty
  let sealOptBad := !(Seal.verifySeals [mkRec "fuzzcheck" "opt_gate"] [mkClaim "opt_gate"]).isEmpty
  let sealWaveOk := (Seal.verifySeals [mkRec "wavecheck" "wavecheck"] [mkClaim "wavecheck"]).isEmpty
  let sealWaveBad := !(Seal.verifySeals [mkRec "verdictcheck" "wavecheck"] [mkClaim "wavecheck"]).isEmpty
  let sealLitmusV := (Seal.verifySeals [mkRec "verdictcheck" "litmus_gate"] [mkClaim "litmus_gate"]).isEmpty
  let sealLitmusW := (Seal.verifySeals [mkRec "wavecheck" "litmus_gate"] [mkClaim "litmus_gate"]).isEmpty
  let cfClaim : Seal.Claim := {
    source := "cross-framework", kind := "wrong-output", tier := Seal.CONFIRMED,
    kernel := "", line := none, rule := "", observed := "cross-framework", hasThread := false
  }
  let cfRec : Seal.Record := {
    decider := "verdictcheck", source := "observed", kind := "wrong-output",
    tier := Seal.CONFIRMED, observed := "cross-framework"
  }
  let sealCfOk := (Seal.verifySeals [cfRec] [cfClaim]).isEmpty
  IO.println s!"OBS_SEAL:{obsOk},{obsFail},{sealOptOk},{sealOptBad},{sealWaveOk},{sealWaveBad},{sealLitmusV},{sealLitmusW},{sealCfOk}"
'''
    out = _run_lean_eval(snippet)
    assert "OBS_SEAL:true,true,true,true,true,true,true,true,true" in out, out


def test_metal_host_info_and_record_validation(tmp_path: Path):
    """Build `airlean-metal-host`, verify `--info`, `--record` arg validation, and `posix_spawn` execution."""
    if sys.platform != "darwin":
        pytest.skip("airlean-metal-host requires macOS")

    host_bin = tmp_path / "airlean-metal-host"
    build = subprocess.run(
        [str(REPO / "scripts" / "build_native_host.sh"), str(host_bin)],
        cwd=REPO,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert build.returncode == 0, build.stdout + "\n" + build.stderr
    assert host_bin.is_file()

    # 1. `--info` returns valid JSON
    info = subprocess.run([str(host_bin), "--info"], capture_output=True, text=True, timeout=30)
    info_data = json.loads(info.stdout)
    assert "ok" in info_data and "available" in info_data
    if info_data.get("available"):
        assert info.returncode == 0
        assert info_data["ok"] is True

    # 2. `--record` arg validation fails closed (exit 2) on missing `--` / missing `<cmd>` / missing `<out-dir>`
    for bad_args in (
        ["--record", str(tmp_path / "out.jsonl")],
        ["--record", str(tmp_path / "out.jsonl"), "--"],
        ["--record", "--", "/usr/bin/true"],
        ["--record", str(tmp_path / "out.jsonl"), "--unknown", "--", "/usr/bin/true"],
    ):
        cp = subprocess.run([str(host_bin), *bad_args], capture_output=True, text=True, timeout=30)
        assert cp.returncode == 2, f"expected exit 2 for {bad_args}, got {cp.returncode}: {cp.stdout} {cp.stderr}"
        err_data = json.loads(cp.stdout)
        assert err_data["ok"] is False

    # 3. `--record` with nonexistent `--dylib` fails closed (exit 1)
    missing = subprocess.run(
        [
            str(host_bin),
            "--record",
            str(tmp_path / "rec.jsonl"),
            "--dylib",
            str(tmp_path / "does_not_exist.dylib"),
            "--",
            "/usr/bin/true",
        ],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert missing.returncode == 1
    miss_data = json.loads(missing.stdout)
    assert miss_data["ok"] is False
    assert "dylib" in miss_data["error"].lower()

    # 4. End-to-end `--record` with a real dummy dylib verifying posix_spawn, exit_code, and out_dir
    dummy_c = tmp_path / "dummy.c"
    dummy_dylib = tmp_path / "libdummy.dylib"
    dummy_c.write_text("int airlean_dummy_sym(void) { return 0; }\n", encoding="utf-8")
    cc = subprocess.run(
        ["clang", "-dynamiclib", str(dummy_c), "-o", str(dummy_dylib)],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert cc.returncode == 0, cc.stderr

    out_path = tmp_path / "sub" / "trace.jsonl"
    rec_ok = subprocess.run(
        [
            str(host_bin),
            "--record",
            str(out_path),
            "--dylib",
            str(dummy_dylib),
            "--",
            sys.executable,
            "-c",
            (
                "import os, sys; "
                "assert os.environ.get('MTLREC_OUT') == sys.argv[1]; "
                "assert sys.argv[2] in os.environ.get('DYLD_INSERT_LIBRARIES', ''); "
                "sys.exit(7)"
            ),
            str(out_path),
            str(dummy_dylib),
        ],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert rec_ok.returncode == 0, rec_ok.stdout + "\n" + rec_ok.stderr
    rec_data = json.loads(rec_ok.stdout)
    assert rec_data["ok"] is True
    assert rec_data["exit_code"] == 7
    assert rec_data["out_dir"] == str(out_path)
