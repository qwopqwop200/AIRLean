"""Wave 1D tests (P0-4, P0-5, P0-14):

* P0-4: Stage D per-binding float store-kind inference for mixed-dtype `device char*` buffers
  and quiet-NaN payload parity (zero false-positive `gpu-interp-mismatch`).
* P0-5: Stage D `mcTolerance` / `mcJudge` Inf-vs-finite boundary check (mirroring `inf_accept`),
  FTZ-safe `truncBlockDotB`, input-magnitude-aware `elemLibBound` (`LIB_f(z)`), and optional
  `mmaBlockWidth` / `mma_block_width` on hardware profiles.
* P0-14: Stage A `GpuCheck.nondet_incomplete` telemetry surfacing into `RunTelemetry` /
  `ChecksMatrix` (`stage_a = "incomplete"`) and `--strict-complete` fail-closed exit code 3.
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import time
from pathlib import Path

import pytest

from airlean import cli
from airlean.analyze import Analysis, Coverage
from airlean.cli.parser import build_parser
from airlean.dispatch import CONFIRMED, SUSPECT, BufferBinding, Dispatch, Finding
from airlean.engine import pipeline
from airlean.engine.telemetry import RunTelemetry
from airlean.errors import FINDINGS, OK, TOOL, UNTRUSTED, RunStatus, exit_code, incomplete_stages
from airlean.gpu import check as gpucheck
from airlean.gpu.runner import GpuResult
from airlean.hw import registry

ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = ROOT / "lean"


def _lean_exe() -> str:
    found = shutil.which("lean")
    if found:
        return found
    elan = Path.home() / ".elan" / "bin" / "lean"
    if elan.is_file():
        return str(elan)
    pytest.skip("lean executable not found in PATH or ~/.elan/bin")


def _run_lean(code: str) -> dict:
    env = dict(os.environ)
    lean_lib = LEAN_DIR / ".lake" / "build" / "lib" / "lean"
    env["LEAN_PATH"] = (
        f"{lean_lib}{os.pathsep}{env['LEAN_PATH']}" if env.get("LEAN_PATH") else str(lean_lib)
    )
    proc = subprocess.run(
        [_lean_exe(), "--stdin"],
        cwd=LEAN_DIR,
        env=env,
        input=code,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert proc.returncode == 0, f"lean failed (rc={proc.returncode}):\nstdout={proc.stdout}\nstderr={proc.stderr}"
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    assert lines, f"no stdout from lean:\nstderr={proc.stderr}"
    return json.loads(lines[-1])


# =========================================================================== P0-4: Mixed-dtype char*

MIXED_CHAR_LL = r'''target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

define void @mixed_k(i8 addrspace(1)* %b0, i8 addrspace(1)* %b1, i8 addrspace(1)* %b2, i8 addrspace(1)* %b3, i32 %gid) {
  %p0 = bitcast i8 addrspace(1)* %b0 to half addrspace(1)*
  %q0 = getelementptr inbounds half, half addrspace(1)* %p0, i32 %gid
  store half 0xH3C00, half addrspace(1)* %q0, align 2

  %p1 = bitcast i8 addrspace(1)* %b1 to float addrspace(1)*
  %q1 = getelementptr inbounds float, float addrspace(1)* %p1, i32 %gid
  store float 1.0, float addrspace(1)* %q1, align 4

  %p2h = bitcast i8 addrspace(1)* %b2 to half addrspace(1)*
  store half 0xH3C00, half addrspace(1)* %p2h, align 2
  %p2b = getelementptr inbounds i8, i8 addrspace(1)* %b2, i32 4
  %p2f = bitcast i8 addrspace(1)* %p2b to float addrspace(1)*
  store float 1.0, float addrspace(1)* %p2f, align 4

  %p3 = bitcast i8 addrspace(1)* %b3 to i32 addrspace(1)*
  store i32 42, i32 addrspace(1)* %p3, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i8 addrspace(1)*, i8 addrspace(1)*, i8 addrspace(1)*, i8 addrspace(1)*, i32)* @mixed_k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5, !6, !7}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 1, !"air.arg_type_align_size", i32 1, !"air.arg_type_name", !"char", !"air.arg_name", !"b0"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 1, !"air.arg_type_align_size", i32 1, !"air.arg_type_name", !"char", !"air.arg_name", !"b1"}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 1, !"air.arg_type_align_size", i32 1, !"air.arg_type_name", !"char", !"air.arg_name", !"b2"}
!6 = !{i32 3, !"air.buffer", !"air.location_index", i32 3, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 1, !"air.arg_type_align_size", i32 1, !"air.arg_type_name", !"char", !"air.arg_name", !"b3"}
!7 = !{i32 4, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
'''


def test_p0_4_mixed_dtype_char_binding_inference_and_nan_parity():
    """Per-binding float typing for `device char*`:
    * homogeneous `half` (binding 0) and `float` (binding 1) bindings get inferred even in a mixed kernel;
    * quiet NaN payload differences on homogeneous AND single mixed-dtype `char*` bindings produce 0 FPs;
    * unaligned NaN payload ambiguity on a mixed `char*` binding is capped SUSPECT (never CONFIRMED);
    * real numeric mismatches (`1.0` vs `2.0`) still produce CONFIRMED `gpu-interp-mismatch`;
    * inferred homogeneous `char*` bindings participate in `StageD.approx` (Monte-Carlo tolerance).
    """
    ll_json = json.dumps(MIXED_CHAR_LL)
    lean_code = f"""
import Lean.Data.Json
import AIRLean.IR.Parse
import AIRLean.Verdict.StageD

open Lean AIRLean.IR AIRLean.Verdict AIRLean.Verdict.AirFacts AIRLean.Verdict.StageD

def mkBA (bs : List UInt8) : ByteArray := ByteArray.mk bs.toArray

def main : IO Unit := do
  let llText : String := {ll_json}
  let .ok m := Parse.parseModule llText.toUTF8
    | throw (IO.userError "parseModule failed")
  let code := Code.ofModule m "mixed_k"
  let byB := deviceStoreKindByBinding m "mixed_k"
  let b2Info := (bindingStoreKinds m "mixed_k").lookup 2
  -- Binding 0 (half): quiet NaN payload diff 0x7E00 vs 0x7E01 (little-endian)
  let v0 : View := ⟨mkBA [0x00, 0x7E], mkBA [1, 1]⟩
  let g0 : ByteArray := mkBA [0x01, 0x7E]
  -- Binding 1 (float): quiet NaN payload diff 0x7FC00000 vs 0x7FC00001
  let v1 : View := ⟨mkBA [0x00, 0x00, 0xC0, 0x7F], mkBA [1, 1, 1, 1]⟩
  let g1 : ByteArray := mkBA [0x01, 0x00, 0xC0, 0x7F]
  -- Binding 2 (mixed half+float): aligned half NaN at [0..2), pad [2..4), aligned float NaN at [4..8)
  let v2 : View := ⟨mkBA [0x00, 0x7E, 0x00, 0x00, 0x00, 0x00, 0xC0, 0x7F], mkBA [1, 1, 0, 0, 1, 1, 1, 1]⟩
  let g2 : ByteArray := mkBA [0x01, 0x7E, 0x00, 0x00, 0x01, 0x00, 0xC0, 0x7F]
  -- Binding 3 (i32): identical
  let v3 : View := ⟨mkBA [42, 0, 0, 0], mkBA [1, 1, 1, 1]⟩
  let g3 : ByteArray := mkBA [42, 0, 0, 0]
  let bindings : List Binding := [⟨0, 0, "b0"⟩, ⟨1, 0, "b1"⟩, ⟨2, 0, "b2"⟩, ⟨3, 0, "b3"⟩]
  let tol : Tol := ⟨16.0, 8.0, 2.0 ^ (-6 : Float)⟩
  let facts : RunFacts := ⟨none, none, false, [], 1, 0, false⟩
  let mkViews (m : Std.HashMap Nat View) : Nat → Option View := (m[·]?)
  let mkGpu (m : Std.HashMap Nat ByteArray) : Nat → Option ByteArray := (m[·]?)
  let vmNan : Std.HashMap Nat View := ({{}} : Std.HashMap Nat View).insert 0 v0 |>.insert 1 v1 |>.insert 2 v2 |>.insert 3 v3
  let gmNan : Std.HashMap Nat ByteArray := ({{}} : Std.HashMap Nat ByteArray).insert 0 g0 |>.insert 1 g1 |>.insert 2 g2 |>.insert 3 g3
  let Lnan : Launch := ⟨code, bindings, 1, 0, #[mkGpu gmNan], tol⟩
  let Rnan : Run := ⟨mkViews vmNan, facts, [0, 1, 2, 3]⟩
  let outNan := StageD.run ⟨Lnan, Rnan, none, none, []⟩
  -- Unaligned half quiet NaN on mixed binding 2 at offset [1..3) -> must be SUSPECT (not CONFIRMED)
  let v2u : View := ⟨mkBA [0x00, 0x00, 0x7E, 0x00], mkBA [0, 1, 1, 0]⟩
  let g2u : ByteArray := mkBA [0x00, 0x01, 0x7E, 0x00]
  let vmUnal : Std.HashMap Nat View := ({{}} : Std.HashMap Nat View).insert 2 v2u
  let gmUnal : Std.HashMap Nat ByteArray := ({{}} : Std.HashMap Nat ByteArray).insert 2 g2u
  let Lunal : Launch := ⟨code, [⟨2, 0, "b2"⟩], 1, 0, #[mkGpu gmUnal], tol⟩
  let outUnal := StageD.run ⟨Lunal, ⟨mkViews vmUnal, facts, [2]⟩, none, none, []⟩
  -- Real mismatch on binding 0 (half 1.0 = 0x3C00 vs 2.0 = 0x4000) -> CONFIRMED
  let v0real : View := ⟨mkBA [0x00, 0x3C], mkBA [1, 1]⟩
  let g0real : ByteArray := mkBA [0x00, 0x40]
  let vmReal : Std.HashMap Nat View := ({{}} : Std.HashMap Nat View).insert 0 v0real
  let gmReal : Std.HashMap Nat ByteArray := ({{}} : Std.HashMap Nat ByteArray).insert 0 g0real
  let Lreal : Launch := ⟨code, [⟨0, 0, "b0"⟩], 1, 0, #[mkGpu gmReal], tol⟩
  let outReal := StageD.run ⟨Lreal, ⟨mkViews vmReal, facts, [0]⟩, none, none, []⟩
  -- Approx path enabled for inferred binding 0 (half)
  let v0a : View := ⟨mkBA [0x00, 0x3C], mkBA [2, 2]⟩
  let v0b : View := ⟨mkBA [0x00, 0x3C], mkBA [1, 1]⟩
  let vmA : Std.HashMap Nat View := ({{}} : Std.HashMap Nat View).insert 0 v0a
  let vmB : Std.HashMap Nat View := ({{}} : Std.HashMap Nat View).insert 0 v0b
  let outApprox := StageD.run ⟨Lreal, ⟨mkViews vmA, facts, [0]⟩, some ⟨mkViews vmB, facts, [0]⟩, none, []⟩
  let fkName (o : Option Fk) : Json := match o with | some k => .str k.name | none => .null
  IO.println (Json.compress (Json.mkObj [
    ("global_store_kind", fkName code.storeKind),
    ("by_binding_0", fkName ((byB.lookup 0).join)),
    ("by_binding_1", fkName ((byB.lookup 1).join)),
    ("by_binding_2", fkName ((byB.lookup 2).join)),
    ("by_binding_3", fkName ((byB.lookup 3).join)),
    ("b2_float_kinds", .arr (((b2Info.map (·.floatKinds)).getD []).map (fun k => Json.str k.name)).toArray),
    ("inferred", Json.mkObj (outNan.cl.inferred.map fun (i, k) => (toString i, Json.str k.name))),
    ("nan_found_count", .num outNan.found.length),
    ("unaligned_tiers", .arr (outUnal.found.map (fun f => Json.str f.tier)).toArray),
    ("real_tiers", .arr (outReal.found.map (fun f => Json.str f.tier)).toArray),
    ("real_rules", .arr (outReal.found.map (fun f => match f.rule with | some r => Json.str r | none => .null)).toArray),
    ("approx_elems", .num outApprox.approxElems),
    ("approx_need_b", .bool outApprox.needB)
  ]))

#eval main
"""
    got = _run_lean(lean_code)
    assert got["global_store_kind"] is None
    assert got["by_binding_0"] == "half"
    assert got["by_binding_1"] == "float"
    assert got["by_binding_2"] is None
    assert got["by_binding_3"] is None
    assert set(got["b2_float_kinds"]) == {"half", "float"}
    assert got["inferred"] == {"0": "half", "1": "float"}
    assert got["nan_found_count"] == 0, f"quiet NaN payload FP on mixed char* bindings: {got}"
    assert got["unaligned_tiers"] == ["suspect"], f"unaligned mixed NaN must cap to SUSPECT: {got}"
    assert got["real_tiers"] == ["confirmed"]
    assert got["real_rules"] == ["gpu-interp-mismatch"]
    assert got["approx_elems"] == 1
    assert got["approx_need_b"] is True


# =========================================================================== P0-5: Stage D Inf + truncBlockDotB + LIB_f(z)

def test_p0_5_staged_mcjudge_rejects_spurious_inf_and_accepts_boundary():
    """Stage D `mcJudge` / `mcTolerance`:
    * rejects spurious `+Inf` on non-boundary `half` `65000.0` (64992.0) when `|A| + tol < 65504.0`;
    * rejects spurious `+Inf` on non-boundary `half` `60000.0` under default `2^-6` relative tolerance;
    * rejects `+Inf` vs `-Inf` sign mismatches even when `spread = +Inf`;
    * rejects opposite-sign finite vs `+Inf`;
    * accepts genuine overflow boundary `half` `65408.0` (`65408 + tol >= 65504.0`);
    * accepts `half` `65000.0` vs `+Inf` when a perturbed MC run also overflows to `+Inf`,
      but rejects when a perturbed MC run overflows to opposite-sign `-Inf`.
    """
    lean_code = """
import Lean.Data.Json
import AIRLean.Verdict.StageD

open Lean AIRLean.Verdict.AirFacts AIRLean.Verdict.StageD

def u16BA (x : Nat) : ByteArray :=
  ByteArray.mk #[(x % 256).toUInt8, (x / 256 % 256).toUInt8]

def mkView (x : Nat) : View := ⟨u16BA x, ByteArray.mk #[2, 2]⟩

def main : IO Unit := do
  -- half bit patterns:
  -- 0x7BEF = 64992.0 (~65000.0), 0x7B53 = 60000.0 (60000 exact = 0x7B53? wait 0x7B53=60000: e=30(15), 1024+851=1875, 1875*32=60000!)
  -- 0x7BFC = 65408.0 (only 3 ULPs below maxFinite 65504.0 = 0x7BFF)
  -- 0x7C00 = +Inf, 0xFC00 = -Inf, 0xFBFC = -65408.0
  let h65000 := 0x7BEF
  let h60000 := 0x7B53
  let h65408 := 0x7BFC
  let hNeg65408 := 0xFBFC
  let hPInf := 0x7C00
  let hNInf := 0xFC00
  let tolTight : Tol := ⟨16.0, 8.0, 2.0 ^ (-8 : Float)⟩
  let tolDef : Tol := ⟨16.0, 8.0, 2.0 ^ (-6 : Float)⟩
  -- 1. Non-boundary half 65000.0 vs +Inf with finite MC runs (tight rel 2^-8 -> tol=256, 64992+256=65248 < 65504)
  let rSpurious65000 := mcJudge tolTight .half (mkView h65000) (u16BA hPInf) [some (mkView h65000), some (mkView h65000)] [0]
  -- 2. Non-boundary half 60000.0 vs +Inf with default rel 2^-6 (60000 + 937.5 = 60937.5 < 65504)
  let rSpurious60000 := mcJudge tolDef .half (mkView h60000) (u16BA hPInf) [some (mkView h60000)] [0]
  -- 3. Genuine overflow boundary: 65408.0 vs +Inf (65408 + 256 = 65664 >= 65504)
  let rBoundary := mcJudge tolTight .half (mkView h65408) (u16BA hPInf) [some (mkView h65408)] [0]
  -- 4. Perturbed MC run also overflows to +Inf -> accepted
  let rMcOverflow := mcJudge tolTight .half (mkView h65000) (u16BA hPInf) [some (mkView h65000), some (mkView hPInf)] [0]
  -- 5. Perturbed MC run overflows to opposite-sign -Inf -> rejected!
  let rMcOppSign := mcJudge tolTight .half (mkView h65000) (u16BA hPInf) [some (mkView hNInf)] [0]
  -- 6. Wrong-sign finite (-65408.0) vs +Inf -> rejected!
  let rWrongSign := mcJudge tolDef .half (mkView hNeg65408) (u16BA hPInf) [some (mkView hNeg65408)] [0]
  -- 7. Inf sign mismatch (+Inf vs -Inf) even with infinite spread -> rejected!
  let rInfSign := (mcTolerance tolDef .half (1.0 / 0.0) (-1.0 / 0.0) (1.0 / 0.0) false).isSome
  -- 8. Same-sign Inf (+Inf vs +Inf) -> accepted!
  let rInfSame := (mcTolerance tolDef .half (1.0 / 0.0) (1.0 / 0.0) 0.0 false).isNone
  IO.println (Json.compress (Json.mkObj [
    ("spurious_65000_rejected", .bool (!rSpurious65000.isEmpty)),
    ("spurious_60000_rejected", .bool (!rSpurious60000.isEmpty)),
    ("boundary_65408_accepted", .bool rBoundary.isEmpty),
    ("mc_overflow_accepted", .bool rMcOverflow.isEmpty),
    ("mc_opp_sign_rejected", .bool (!rMcOppSign.isEmpty)),
    ("wrong_sign_rejected", .bool (!rWrongSign.isEmpty)),
    ("inf_sign_mismatch_rejected", .bool rInfSign),
    ("inf_same_sign_accepted", .bool rInfSame)
  ]))

#eval main
"""
    got = _run_lean(lean_code)
    assert got == {
        "spurious_65000_rejected": True,
        "spurious_60000_rejected": True,
        "boundary_65408_accepted": True,
        "mc_overflow_accepted": True,
        "mc_opp_sign_rejected": True,
        "wrong_sign_rejected": True,
        "inf_sign_mismatch_rejected": True,
        "inf_same_sign_accepted": True,
    }


def test_p0_5_trunc_block_dot_and_lib_bound_lean_eval():
    """Verify `truncBlockDotB`, `elemLibBound` (`LIB_f(z)`), `Fuzz.Check.kElem`, and
    `HwProfiles.mmaBlockWidth` directly in Lean."""
    lean_code = """
import Lean.Data.Json
import AIRLean.Bounds.FormatBounds
import AIRLean.Fuzz.Bounds
import AIRLean.Fuzz.Check
import AIRLean.Verdict.HwProfiles

open Lean AIRLean.ErrorBounds AIRLean.Fuzz AIRLean.Verdict

def main : IO Unit := do
  let u32 : Rat := pow2 (-24)
  let tau32 : Rat := pow2 (-126)  -- FTZ normal min for float32
  let shat : Rat := 100
  -- K = 17, b = 8 => ceil(17 / 8) = 3 => (17 + 6) * 2 * u32 * 100 + 17 * tau32
  let tb17 := truncBlockDotB 17 8 u32 tau32 shat
  let want17 : Rat := (17 + 2 * 3) * (2 * u32) * shat + 17 * tau32
  let dom17 := decide (dotB 17 u32 shat ≤ tb17)
  -- K = 64, b = 16 => ceil(64 / 16) = 4
  let tb64 := truncBlockDotB 64 16 u32 tau32 shat
  let want64 : Rat := (64 + 2 * 4) * (2 * u32) * shat + 64 * tau32
  let dom64 := decide (dotB 64 u32 shat ≤ tb64)
  -- FTZ safety: tau32 = 2^-126 strictly exceeds gradual-underflow 2 * eta32 = 2^-148
  let ftzSafer := decide (truncBlockDotB 16 8 u32 (2 * pow2 (-149)) shat < truncBlockDotB 16 8 u32 tau32 shat)
  -- elemLibBound (LIB_f(z))
  let expSmall := (elemLibBound "exp" u32 tau32 (2 * u32 * 10) 1 10).getD 0
  let expLarge := (elemLibBound "exp" u32 tau32 (2 * u32 * 10) 80 10).getD 0
  let expScales := decide (expSmall < expLarge)
  let expFloor96 := decide (pow2 (-96) ≤ (elemLibBound "exp" u32 tau32 0 0 0).getD 0)
  let geluB := (elemLibBound "gelu" u32 tau32 0 50 50).getD 0
  let geluHas8uz := decide (8 * u32 * 50 + tau32 ≤ geluB)
  let sigFloor96 := decide (pow2 (-96) ≤ (elemLibBound "sigmoid" u32 tau32 0 0 0).getD 0)
  let ex2Some := (elemLibBound "ex2" u32 tau32 (2 * u32) 10 1).isSome
  let addNone := (elemLibBound "add" u32 tau32 (2 * u32) 10 1).isNone
  -- HardwareProfile.mmaBlockWidth defaults to none across testedProfiles
  let allMmaNone := testedProfiles.all (fun p => p.mmaBlockWidth.isNone)
  IO.println (Json.compress (Json.mkObj [
    ("tb17_exact", .bool (decide (tb17 = want17))),
    ("dom17", .bool dom17),
    ("tb64_exact", .bool (decide (tb64 = want64))),
    ("dom64", .bool dom64),
    ("ftz_safer", .bool ftzSafer),
    ("exp_scales_with_z", .bool expScales),
    ("exp_floor_96", .bool expFloor96),
    ("gelu_ge_8uz", .bool geluHas8uz),
    ("sigmoid_floor_96", .bool sigFloor96),
    ("ex2_supported", .bool ex2Some),
    ("add_none", .bool addNone),
    ("hw_profiles_mma_none", .bool allMmaNone)
  ]))

#eval main
"""
    got = _run_lean(lean_code)
    assert all(got.values()), f"failed checks: {got}"


def test_p0_5_hw_profile_optional_mma_block_width():
    """`HardwareProfile.mma_block_width` is optional, validated when present, and omitted when None."""
    profiles = registry.load_profiles()
    assert profiles
    p0 = profiles[0]
    assert p0.mma_block_width is None
    assert "mma_block_width" not in p0.to_dict()

    raw = p0.to_dict()
    raw["mma_block_width"] = 8
    assert registry.validate_profile(raw) == []

    bad = dict(raw, mma_block_width=0)
    assert any("mma_block_width" in e for e in registry.validate_profile(bad))
    bad_bool = dict(raw, mma_block_width=True)
    assert any("mma_block_width" in e for e in registry.validate_profile(bad_bool))


# =========================================================================== P0-14: nondet_incomplete + --strict-complete

def _dummy_dispatch(seq: int = 0) -> Dispatch:
    return Dispatch(
        kernel="k_nondet",
        dispatch_kind="threads",
        grid=(4, 1, 1),
        threads_per_threadgroup=(4, 1, 1),
        buffers=[BufferBinding(index=0, length=16, offset=0, data=b"\x00" * 16, data_valid=True)],
        source="kernel void k_nondet(device int *x [[buffer(0)]]) {}",
        seq=seq,
    )


def test_p0_14_nondet_incomplete_on_repeat_failure(monkeypatch):
    """When a nondeterminism repeat returns `again.status != 'ok'`, `GpuCheck.nondet_incomplete`
    is set to True with a descriptive `nondet_reason` and surfaces as `stage_a = 'incomplete'`."""
    d = _dummy_dispatch()
    calls = {"n": 0}

    def fake_run_on_gpu(rd, *, code=None, inputs=None, timeout_s=30.0, validation=False, isolate=False, outputs=True):
        if validation:
            return GpuResult(status="ok")
        calls["n"] += 1
        if calls["n"] == 1:
            return GpuResult(status="ok", buffers_out={0: b"\x01" * 16})
        return GpuResult(status="timeout", error="gpu timed out during repeat")

    monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", fake_run_on_gpu)
    monkeypatch.setattr(gpucheck, "_atomics", lambda _ll: False)
    monkeypatch.setattr(gpucheck, "_ll_of", lambda _d: "/fake/k.ll")
    monkeypatch.setattr(gpucheck, "_writable_indices", lambda _d, _c: None)
    monkeypatch.setattr(gpucheck, "_producer_uses_atomics", lambda _d, _c: False)

    checks = gpucheck.check_dispatches([d], repeats=3, workers=1, validate=True)
    assert len(checks) == 1
    chk = checks[0]
    assert chk.nondet_incomplete is True
    assert "timeout" in chk.nondet_reason
    assert "repeat 1 of 2" in chk.nondet_reason

    tel = RunTelemetry(auto_gc=False)
    pipeline.record_stage_a_checks(checks, tel)
    assert tel.checks["stage_a"] == "incomplete"
    assert any(r["stage"] == "stage_a" and r["kind"] == "timeout" for r in tel.resources)

    summary = pipeline.summarize([], gpu_checks=checks)
    assert summary["checks"]["stage_a"] == "incomplete"


def test_p0_14_nondet_incomplete_on_deadline_expired(monkeypatch):
    """When the wall-clock deadline expires during `repeats > 1`, `GpuCheck` is still emitted with
    `nondet_incomplete=True` rather than silently dropped."""
    d = _dummy_dispatch()
    clock = {"now": 100.0}

    def fake_monotonic():
        return clock["now"]

    def fake_run_on_gpu(rd, *, code=None, inputs=None, timeout_s=30.0, validation=False, isolate=False, outputs=True):
        # Plain run succeeds at t=100, then advance clock past deadline=105 before repeat 1 runs.
        clock["now"] = 106.0
        return GpuResult(status="ok", buffers_out={0: b"\x01" * 16})

    monkeypatch.setattr(time, "monotonic", fake_monotonic)
    monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", fake_run_on_gpu)
    monkeypatch.setattr(gpucheck, "_atomics", lambda _ll: False)
    monkeypatch.setattr(gpucheck, "_ll_of", lambda _d: "/fake/k.ll")
    monkeypatch.setattr(gpucheck, "_writable_indices", lambda _d, _c: None)
    monkeypatch.setattr(gpucheck, "_producer_uses_atomics", lambda _d, _c: False)

    checks = gpucheck.check_dispatches([d], repeats=3, workers=1, validate=True, deadline=105.0)
    assert len(checks) == 1
    chk = checks[0]
    assert chk.nondet_incomplete is True
    assert "deadline expired" in chk.nondet_reason


def test_p0_14_nondet_complete_sets_stage_a_passed(monkeypatch):
    """When all repeats succeed with identical outputs, `nondet_incomplete` is False and
    `stage_a` is `'passed'`."""
    d = _dummy_dispatch()

    def fake_run_on_gpu(rd, *, code=None, inputs=None, timeout_s=30.0, validation=False, isolate=False, outputs=True):
        return GpuResult(status="ok", buffers_out={0: b"\x01" * 16} if not validation else {})

    monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", fake_run_on_gpu)
    monkeypatch.setattr(gpucheck, "_atomics", lambda _ll: False)
    monkeypatch.setattr(gpucheck, "_ll_of", lambda _d: "/fake/k.ll")
    monkeypatch.setattr(gpucheck, "_writable_indices", lambda _d, _c: None)
    monkeypatch.setattr(gpucheck, "_producer_uses_atomics", lambda _d, _c: False)

    checks = gpucheck.check_dispatches([d], repeats=3, workers=1, validate=True)
    assert len(checks) == 1
    assert checks[0].nondet_incomplete is False
    assert checks[0].nondet_reason == ""

    summary = pipeline.summarize([], gpu_checks=checks)
    assert summary["checks"]["stage_a"] == "passed"


def test_p0_14_exit_code_strict_complete_gate():
    """`exit_code(..., strict_complete=True)` returns UNTRUSTED (3) on any `incomplete` or `not_run`
    stage while preserving default backwards-compatible behavior when `strict_complete=False`."""
    inc_checks = {
        "stage_a": "incomplete",
        "stage_b": "passed",
        "stage_c": "not_requested",
        "stage_d": "not_requested",
        "inter_dispatch": "passed",
    }
    not_run_checks = {
        "stage_a": "passed",
        "stage_b": "not_run",
        "stage_c": "not_requested",
        "stage_d": "not_requested",
        "inter_dispatch": "passed",
    }
    clean_checks = {
        "stage_a": "passed",
        "stage_b": "passed",
        "stage_c": "not_requested",
        "stage_d": "not_requested",
        "inter_dispatch": "passed",
    }
    assert incomplete_stages(inc_checks) == ["stage_a=incomplete"]
    assert incomplete_stages(not_run_checks) == ["stage_b=not_run"]
    assert incomplete_stages(clean_checks) == []

    # Backwards-compatible default (strict_complete=False)
    assert exit_code([], checks=inc_checks) == OK
    assert exit_code([], checks=not_run_checks) == OK

    # Fail-closed with strict_complete=True
    assert exit_code([], checks=inc_checks, strict_complete=True) == UNTRUSTED
    assert exit_code([], checks=not_run_checks, strict_complete=True) == UNTRUSTED
    assert exit_code([], checks=clean_checks, strict_complete=True) == OK

    # Precedence: FINDINGS (1) > TOOL (4) > UNTRUSTED (3)
    conf = Finding(kind="oob-write", tier=CONFIRMED, kernel="k", message="m")
    assert exit_code([conf], checks=inc_checks, strict_complete=True) == FINDINGS
    tool_st = RunStatus(tool_failures=["lean binary missing"])
    assert exit_code([], status=tool_st, checks=inc_checks, strict_complete=True) == TOOL
    # SUSPECT finding does not trigger FINDINGS; strict_complete still returns UNTRUSTED (3)
    susp = Finding(kind="race", tier=SUSPECT, kernel="k", message="m")
    assert exit_code([susp], checks=inc_checks, strict_complete=True) == UNTRUSTED


def test_p0_14_cli_strict_complete_flag_and_analyze_exit(monkeypatch, tmp_path: Path):
    """CLI `--strict-complete` parses on `analyze`/`check`/`kernel` and causes `cmd_analyze` to
    exit 3 (`UNTRUSTED`) on incomplete checks while default behavior exits 0."""
    parser = build_parser()
    a_default = parser.parse_args(["analyze", "rec.jsonl"])
    assert a_default.strict_complete is False
    a_strict = parser.parse_args(["analyze", "rec.jsonl", "--strict-complete"])
    assert a_strict.strict_complete is True
    c_strict = parser.parse_args(["check", "--strict-complete", "--", "echo", "hi"])
    assert c_strict.strict_complete is True

    rec = tmp_path / "rec.jsonl"
    rec.write_text("", encoding="utf-8")

    def fake_run_pipeline(_ds, _rec, _opts):
        res = Analysis()
        res.coverage = Coverage(launches=1, full=0, time_limited=[("k", 1, 0, 1, 4)], inter_dispatch="ran")
        res.stats["gpu:ok"] = 1
        return res

    monkeypatch.setattr("airlean.analyze.run_pipeline", fake_run_pipeline)
    monkeypatch.setattr(cli, "load_jsonl", lambda _p: [_dummy_dispatch()])
    monkeypatch.setattr(cli.config, "suppression", lambda _p: (None, []))

    args_off = parser.parse_args(["analyze", str(rec), "--no-diffexec"])
    args_off.unchanged, args_off.baseline = frozenset(), None
    assert cli.cmd_analyze(args_off) == OK

    args_on = parser.parse_args(["analyze", str(rec), "--no-diffexec", "--strict-complete"])
    args_on.unchanged, args_on.baseline = frozenset(), None
    assert cli.cmd_analyze(args_on) == UNTRUSTED
