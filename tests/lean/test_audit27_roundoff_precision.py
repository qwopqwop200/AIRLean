"""Wave 4A regression tests for:
- T1-2 (`Prove/Roundoff.lean`): GCD-free dyadic `Dy`, inductive affine round-off envelope `DyEst`
  (IEEE-754 `f16`/`bf16`/`f32` and Apple Silicon FTZ `tau`), `withinTolB`, and `BoundedEquivTier`
  separation from `bitExact` and `idealReal`.
- T1-4a (`Prove/PrecisionGate.lean` & `Verdict/PrecisionLint.lean`): LePallas-style bounded
  fixed-point static mixed-precision narrowing taint pass and strictly-`SUSPECT` lint report.
"""
from __future__ import annotations

import subprocess
from pathlib import Path

import pytest
from conftest import lean_bin

LEAN_DIR = Path(__file__).resolve().parents[2] / "lean"

pytestmark = pytest.mark.lean


def _run_lean_stdin(snippet: str) -> str:
    lean_bin("AIRLean")
    r = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert r.returncode == 0, r.stdout + "\n" + r.stderr
    return r.stdout


def test_dy_exact_arithmetic_and_shift_round_up():
    """GCD-free dyadic arithmetic (`add`, `sub`, `mul`, `neg`, `abs`, `max`, `min`, `leB`,
    `shiftRightRoundUp`) agrees with exact `Rat` denotations across positive, negative, and
    mismatched-exponent values."""
    snippet = """
import AIRLean.Prove.Roundoff

open AIRLean.Prove

private def checkDy : Bool :=
  let a : Dy := ⟨3, -2⟩          -- 3/4
  let b : Dy := ⟨-5, -3⟩         -- -5/8
  let c : Dy := ⟨7, 1⟩           -- 14
  let sumAB := a.add b           -- 1/8
  let diffAB := a.sub b          -- 11/8
  let prodAC := a.mul c          -- 21/2
  let prodZero := a.mul Dy.zero
  let rUpPos := (⟨13, -4⟩ : Dy).shiftRightRoundUp 2   -- ceil(13/4) * 2^-2 = 4 * 2^-2 = 1 >= 13/16
  let rUpNeg := (⟨-13, -4⟩ : Dy).shiftRightRoundUp 2  -- ceil(-13/4) * 2^-2 = -3 * 2^-2 = -3/4 >= -13/16
  let rUpExact := (⟨12, -4⟩ : Dy).shiftRightRoundUp 2 -- 3 * 2^-2 = 12/16 exact
  sumAB.toRat == (1 / 8 : Rat) &&
  diffAB.toRat == (11 / 8 : Rat) &&
  prodAC.toRat == (21 / 2 : Rat) &&
  prodZero.toRat == (0 : Rat) &&
  b.abs.toRat == (5 / 8 : Rat) &&
  b.neg.toRat == (5 / 8 : Rat) &&
  b.leB a &&
  !(a.leB b) &&
  (a.max b).toRat == a.toRat &&
  (a.min b).toRat == b.toRat &&
  (⟨13, -4⟩ : Dy).leB rUpPos &&
  rUpPos.toRat == (1 : Rat) &&
  (⟨-13, -4⟩ : Dy).leB rUpNeg &&
  rUpNeg.toRat == (-3 / 4 : Rat) &&
  rUpExact.toRat == (3 / 4 : Rat)

#eval checkDy
"""
    out = _run_lean_stdin(snippet)
    assert "true" in out, out


def test_dyest_roundoff_propagation_and_within_tol():
    """`DyEst` inductive propagation (`const`, `var`, `add`, `sub`, `mul`, `fma`, `round`,
    `roundFmt`, `compressErr`) passes `withinTolB` when bounds satisfy tolerance and fails when
    tolerance is violated (including f16/bf16 narrowing and Apple FTZ `tau`)."""
    snippet = """
import AIRLean.Prove.Roundoff

open AIRLean.Prove AIRLean.IR

private def checkRoundoffAndTol : Bool :=
  -- Inputs in [1, 4] (same sign) and [-2, 2] (mixed sign)
  let x := DyEst.var (Dy.ofInt 1) (Dy.ofInt 4)
  let y := DyEst.var (Dy.ofInt 1) (Dy.ofInt 4)
  let z := DyEst.var (Dy.ofInt 1) (Dy.ofInt 4)
  let m := DyEst.var (Dy.ofInt (-2)) (Dy.ofInt 2)

  -- 1. Single fp32 FMA vs separate fp32 mul + add (both IEEE subnormal and Apple FTZ)
  let fma32 := (DyEst.fma x y z).roundFmt .float false
  let sep32 := ((x.mul y).roundFmt .float false |>.add z).roundFmt .float false
  let fma32Ftz := (DyEst.fma x y z).roundFmt .float true

  -- 2. Narrow fp16 and bf16 rounded FMAs have much larger error
  let fma16 := (DyEst.fma x y z).roundFmt .half false
  let fmaBf16 := (DyEst.fma x y z).roundFmt .bfloat false

  -- 3. Mixed-sign subtraction folds relative error into absErr (cancellation)
  let diffMixed := (x.roundFmt .float false).sub (m.roundFmt .float false)

  -- 4. Upward mantissa compression preserves tolerance when budget has headroom
  let fma32Comp := fma32.compressErr 2

  -- Tolerances
  let tightAtol := Dy.pow2 (-140)
  let tightRtol := Dy.pow2 (-23)     -- 2^-23 > 2^-24 (fp32 FMA passes, sep32/f16/bf16 fail!)
  let sepRtol := Dy.pow2 (-22)       -- 2^-22 accommodates 2 fp32 roundings
  let ftzAtol := Dy.pow2 (-125)      -- accommodates Apple FTZ tau = 2^-126
  let f16Tol := Dy.pow2 (-10)        -- 2^-10 accommodates f16 u = 2^-11 (bf16 u = 2^-8 fails!)
  let mixedAtol := Dy.pow2 (-20)     -- accommodates |x| + |m| <= 6 times 2^-24

  -- Pass cases
  fma32.withinTolB tightAtol tightRtol &&
  sep32.withinTolB tightAtol sepRtol &&
  fma32Ftz.withinTolB ftzAtol tightRtol &&
  fma16.withinTolB (Dy.pow2 (-24)) f16Tol &&
  diffMixed.withinTolB mixedAtol Dy.zero &&
  fma32Comp.withinTolB (Dy.pow2 (-100)) (Dy.pow2 (-20)) &&

  -- Strict failure cases (tolerance violated)
  !(sep32.withinTolB tightAtol (Dy.pow2 (-24))) &&
  !(fma32Ftz.withinTolB tightAtol tightRtol) &&
  !(fma16.withinTolB tightAtol tightRtol) &&
  !(fmaBf16.withinTolB (Dy.pow2 (-24)) f16Tol) &&
  !(diffMixed.withinTolB (Dy.pow2 (-25)) Dy.zero)

private def checkTierSeparation : Bool :=
  let b := BoundedEquivTier.boundedError (1 / 1000) (1 / 1000)
  b != BoundedEquivTier.bitExact &&
  b != BoundedEquivTier.idealReal &&
  b.label != BoundedEquivTier.bitExact.label &&
  b.label != BoundedEquivTier.idealReal.label

#eval (checkRoundoffAndTol, checkTierSeparation)
"""
    out = _run_lean_stdin(snippet)
    assert "(true, true)" in out, out


def test_precision_gate_and_lint_flags_buggy_narrow_loop_and_exp():
    """`PrecisionGate` and `PrecisionLint` flag:
    (a) a loop with `fptrunc float -> half` (and `-> bfloat`) feeding back into a loop-carried
        `phi` accumulator (both direct `phi half` and transitive `fptrunc -> fpext -> phi float`),
    (b) `fptrunc float -> half` feeding `air.exp2.f16` (through `fsub`) and `fdiv`/`air.recip.f16`,
    and strictly emit tier `SUSPECT` (`"suspect"`) with rule `"precision-narrowing-lead"`."""
    snippet = r"""
import AIRLean.IR.Parse
import AIRLean.Prove.PrecisionGate
import AIRLean.Verdict.PrecisionLint

open AIRLean.IR AIRLean.Prove AIRLean.Verdict.PrecisionLint

private def buggyLoopDirectLL : String := "
define void @buggy_half_accum(half addrspace(1)* %in, half addrspace(1)* %out, i32 %n) {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %inc, %loop ]
  %acc = phi half [ 0.0, %entry ], [ %acc_trunc, %loop ]
  %acc32 = fpext half %acc to float
  %p = getelementptr half, half addrspace(1)* %in, i32 %i
  %v16 = load half, half addrspace(1)* %p
  %v32 = fpext half %v16 to float
  %sum32 = fadd float %acc32, %v32
  %acc_trunc = fptrunc float %sum32 to half
  %inc = add i32 %i, 1
  %cond = icmp slt i32 %inc, %n
  br i1 %cond, label %loop, label %exit
exit:
  store half %acc_trunc, half addrspace(1)* %out
  ret void
}
"

private def buggyLoopTransitiveLL : String := "
define void @buggy_bf16_roundtrip(float addrspace(1)* %in, float addrspace(1)* %out, i32 %n) {
entry:
  br label %header
header:
  %i = phi i32 [ 0, %entry ], [ %inc, %body ]
  %acc = phi float [ 0.0, %entry ], [ %acc_ext, %body ]
  %cond = icmp slt i32 %i, %n
  br i1 %cond, label %body, label %exit
body:
  %p = getelementptr float, float addrspace(1)* %in, i32 %i
  %v = load float, float addrspace(1)* %p
  %sum = fadd float %acc, %v
  %narrow = fptrunc float %sum to bfloat
  %acc_ext = fpext bfloat %narrow to float
  %inc = add i32 %i, 1
  br label %header
exit:
  store float %acc, float addrspace(1)* %out
  ret void
}
"

private def buggySoftmaxLL : String := "
declare half @air.exp2.f16(half)
declare half @air.recip.f16(half)

define void @buggy_softmax(float %x, float %m, float %sum, half addrspace(1)* %out) {
entry:
  %x16 = fptrunc float %x to half
  %m16 = fptrunc float %m to half
  %diff16 = fsub half %x16, %m16
  %e16 = call half @air.exp2.f16(half %diff16)
  %s16 = fptrunc float %sum to half
  %inv16 = call half @air.recip.f16(half %s16)
  %norm16 = fmul half %e16, %inv16
  %div16 = fdiv half %e16, %s16
  %res = fadd half %norm16, %div16
  store half %res, half addrspace(1)* %out
  ret void
}
"

private def checkBuggy : Bool :=
  match Parse.parseModule buggyLoopDirectLL.toUTF8,
        Parse.parseModule buggyLoopTransitiveLL.toUTF8,
        Parse.parseModule buggySoftmaxLL.toUTF8 with
  | .ok m1, .ok m2, .ok m3 =>
    match m1.function? "buggy_half_accum",
          m2.function? "buggy_bf16_roundtrip",
          m3.function? "buggy_softmax" with
    | some f1, some f2, some f3 =>
      let l1 := ofFunction f1
      let l2 := ofFunction f2
      let l3 := ofFunction f3
      let allLeads := l1 ++ l2 ++ l3
      let allSuspect := allLeads.all fun x =>
        x.tier == tierSuspect &&
        x.tier != tierDefinite &&
        x.tier != tierConfirmed &&
        x.kind == precisionKind &&
        x.rule == precisionRule
      let mod1 := ofModule m1
      let mod1Ok := mod1.length == 1 && mod1.all fun (_, ls) =>
        !ls.isEmpty && ls.all (·.tier == tierSuspect)
      !(precGateOk f1) &&
      l1.any (fun x => x.pattern == .narrowLoopAccum && x.fkind == .half) &&
      !(precGateOk f2) &&
      l2.any (fun x => x.pattern == .narrowLoopAccum && x.fkind == .bfloat) &&
      !(precGateOk f3) &&
      l3.any (fun x => x.pattern == .narrowExpInput && x.fkind == .half) &&
      l3.length == 3 &&
      allSuspect &&
      mod1Ok
    | _, _, _ => false
  | _, _, _ => false

#eval checkBuggy
"""
    out = _run_lean_stdin(snippet)
    assert "true" in out, out


def test_precision_gate_and_lint_clean_on_fp32_accum_and_softmax():
    """`PrecisionGate` and `PrecisionLint` stay 100% clean (`precGateOk = true`, zero leads) on:
    - a properly fp32-accumulated loop that only narrows `float -> half` after loop exit,
    - a clean fp32 softmax (`fsub` -> `air.exp2.f32` -> `fdiv`) narrowing only on final store,
    - an acyclic `if/else` diamond with a `phi` merge (not a loop back-edge)."""
    snippet = r"""
import AIRLean.IR.Parse
import AIRLean.Prove.PrecisionGate
import AIRLean.Verdict.PrecisionLint

open AIRLean.IR AIRLean.Prove AIRLean.Verdict.PrecisionLint

private def cleanFp32LoopLL : String := "
define void @clean_fp32_accum(half addrspace(1)* %in, half addrspace(1)* %out, i32 %n) {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %inc, %loop ]
  %acc = phi float [ 0.0, %entry ], [ %next, %loop ]
  %p = getelementptr half, half addrspace(1)* %in, i32 %i
  %v16 = load half, half addrspace(1)* %p
  %v32 = fpext half %v16 to float
  %next = fadd float %acc, %v32
  %inc = add i32 %i, 1
  %cond = icmp slt i32 %inc, %n
  br i1 %cond, label %loop, label %exit
exit:
  %final16 = fptrunc float %next to half
  store half %final16, half addrspace(1)* %out
  ret void
}
"

private def cleanFp32SoftmaxLL : String := "
declare float @air.exp2.f32(float)

define void @clean_fp32_softmax(half %xh, float %m, float %sum, half addrspace(1)* %out) {
entry:
  %x = fpext half %xh to float
  %diff = fsub float %x, %m
  %e = call float @air.exp2.f32(float %diff)
  %norm = fdiv float %e, %sum
  %out16 = fptrunc float %norm to half
  store half %out16, half addrspace(1)* %out
  ret void
}
"

private def cleanAcyclicDiamondLL : String := "
define void @clean_diamond(i1 %c, float %a, float %b, half addrspace(1)* %out) {
entry:
  br i1 %c, label %then, label %else
then:
  %t16 = fptrunc float %a to half
  br label %merge
else:
  %e16 = fptrunc float %b to half
  br label %merge
merge:
  %res = phi half [ %t16, %then ], [ %e16, %else ]
  store half %res, half addrspace(1)* %out
  ret void
}
"

private def checkClean : Bool :=
  match Parse.parseModule cleanFp32LoopLL.toUTF8,
        Parse.parseModule cleanFp32SoftmaxLL.toUTF8,
        Parse.parseModule cleanAcyclicDiamondLL.toUTF8 with
  | .ok m1, .ok m2, .ok m3 =>
    match m1.function? "clean_fp32_accum",
          m2.function? "clean_fp32_softmax",
          m3.function? "clean_diamond" with
    | some f1, some f2, some f3 =>
      precGateOk f1 && (ofFunction f1).isEmpty &&
      precGateOk f2 && (ofFunction f2).isEmpty &&
      precGateOk f3 && (ofFunction f3).isEmpty
    | _, _, _ => false
  | _, _, _ => false

#eval checkClean
"""
    out = _run_lean_stdin(snippet)
    assert "true" in out, out


def test_precision_lint_json_answer():
    """`PrecisionLint.answer` parses `.ll` text via JSON and reports strictly `suspect` leads
    with rule `precision-narrowing-lead`."""
    snippet = r"""
import AIRLean.Verdict.PrecisionLint

open Lean AIRLean.Verdict.PrecisionLint

private def sampleLL : String := "
declare half @air.exp2.f16(half)

define void @k_bad(float %x, half addrspace(1)* %out) {
entry:
  %h = fptrunc float %x to half
  %e = call half @air.exp2.f16(half %h)
  store half %e, half addrspace(1)* %out
  ret void
}
"

private def checkAnswer : Bool :=
  let req := Json.mkObj [("text", .str sampleLL), ("kernel", .str "k_bad")]
  match answer req with
  | .ok resp =>
    let s := resp.compress
    AIRLean.Verdict.contains s "\"tier\":\"suspect\"" &&
    AIRLean.Verdict.contains s "\"rule\":\"precision-narrowing-lead\"" &&
    AIRLean.Verdict.contains s "\"pattern\":\"narrow-exp-input\"" &&
    !(AIRLean.Verdict.contains s "\"definite\"") &&
    !(AIRLean.Verdict.contains s "\"confirmed\"")
  | .error _ => false

#eval checkAnswer
"""
    out = _run_lean_stdin(snippet)
    assert "true" in out, out
