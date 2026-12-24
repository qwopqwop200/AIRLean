"""Wave 4B regression tests for:
- Indexed exact integer `Fold` reductions and `OutputFamily` (`Prove/Fold.lean`, Item 3.3),
- Strictly separated opt-in `ideal_real` algebraic equivalence (`Prove/IdealReal.lean`, Item 3.3).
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


def test_fold_i8xi8_to_i32_k16_tiled_4x4_all_9_ops():
    """An `i8×i8→i32` dot product with `K = 16` split into `4 × 4` tiles (and 2-way splits at
    k=8 and k=5, plus reversed order) evaluates bit-for-bit identically to naive `K = 16`
    unrolled reduction across all 9 `IntRedOp`s (`add`, `mul`, `and`, `or`, `xor`, `umin`,
    `umax`, `smin`, `smax`), including negative `i8` boundary values (`-128`, `-1`, `127`)."""
    snippet = """
import AIRLean.Prove.Fold

open AIRLean.Prove AIRLean.Symb AIRLean.Sem.Group

private def allIntOps : List IntRedOp :=
  [.add, .mul, .and, .or, .xor, .umin, .umax, .smin, .smax]

private def checkI8xI8toI32K16 : Bool := Id.run do
  let mut d : Dag := {}
  let mut terms : List Arg := []
  -- Build 16 symbolic i8×i8→i32 product terms: sext8->32(a[k]) * sext8->32(b[k])
  for k in List.range 16 do
    let (d1, aByte) := d.inputByte ⟨1, 0, k⟩
    let (d2, bByte) := d1.inputByte ⟨1, 1, k⟩
    let (d3, a32) := d2.sext 8 32 aByte
    let (d4, b32) := d3.sext 8 32 bByte
    let (d5, prod) := d4.bin .mul 32 a32 b32
    d := d5
    terms := terms ++ [prod]

  let chunks4 := chunkList 4 terms
  if chunks4.length != 4 then return false
  if chunks4.any (fun ch => ch.length != 4) then return false
  if chunks4.flatten != terms then return false

  let mut ok := true
  for op in allIntOps do
    let init : Arg := .imm 0xFFFFFFFD -- -3 signed i32 / 2^32 - 3 unsigned
    let f : IntFold := { width := 32, op, init, terms }
    let (d1, rNaive) := evalIntFold d f
    let (d2, rTiled4x4) := evalChunksFold d1 32 op init chunks4
    let (d3, rSplit8) := evalSplitFold d2 f 8
    let (d4, rSplit5) := evalSplitFold d3 f 5
    let (d5, rRev) := evalIntFold d4 { f with terms := terms.reverse }
    if !d5.wfB then ok := false

    -- Evaluate under 3 distinct signed/unsigned i8 byte patterns (incl. -128, -1, 127, 0)
    for seed in ([0, 1, 2] : List Nat) do
      let m0 : Loc → UInt8 := fun l =>
        if l.alloc == 0 then
          let k := l.off
          if seed == 0 then
            -- Mix -128 (0x80), 127 (0x7F), -1 (0xFF), 0, and varied signed bytes
            match k % 4 with
            | 0 => 0x80
            | 1 => 0x7F
            | 2 => 0xFF
            | _ => UInt8.ofNat (k * 7 + 3)
          else if seed == 1 then
            UInt8.ofNat ((256 - (k * 13 + 5) % 256) % 256)
          else
            UInt8.ofNat ((k * 31 + 17) % 256)
        else if l.alloc == 1 then
          let k := l.off
          if seed == 0 then
            match k % 4 with
            | 0 => 0x7F
            | 1 => 0x80
            | 2 => 0xFE
            | _ => UInt8.ofNat (255 - k * 5)
          else if seed == 1 then
            UInt8.ofNat ((k * 19 + 1) % 256)
          else
            UInt8.ofNat ((128 + k * 9) % 256)
        else 0
      let V := d5.evalV m0 m0
      let vNaive := rNaive.val V 32
      let vTiled := rTiled4x4.val V 32
      let vSplit8 := rSplit8.val V 32
      let vSplit5 := rSplit5.val V 32
      let vRev := rRev.val V 32
      let vRef := foldBV op (init.val V 32) (evalFoldTerms V 32 terms)
      if vNaive != vTiled || vNaive != vSplit8 || vNaive != vSplit5 ||
         vNaive != vRev || vNaive != vRef then
        ok := false
  return ok

private def checkIdentAllWidths : Bool := Id.run do
  let mut ok := true
  for op in allIntOps do
    -- width 0
    let x0 : BitVec 0 := 0#0
    if op.eval (op.ident 0) x0 != x0 || op.eval x0 (op.ident 0) != x0 then ok := false
    -- width 8
    for v in ([0, 1, 127, 128, 255] : List Nat) do
      let x8 : BitVec 8 := BitVec.ofNat 8 v
      if op.eval (op.ident 8) x8 != x8 || op.eval x8 (op.ident 8) != x8 then ok := false
    -- width 32
    for v in ([0, 1, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF] : List Nat) do
      let x32 : BitVec 32 := BitVec.ofNat 32 v
      if op.eval (op.ident 32) x32 != x32 || op.eval x32 (op.ident 32) != x32 then ok := false
    -- width 64
    for v in ([0, 1, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF] : List Nat) do
      let x64 : BitVec 64 := BitVec.ofNat 64 v
      if op.eval (op.ident 64) x64 != x64 || op.eval x64 (op.ident 64) != x64 then ok := false
  return ok

#eval (checkI8xI8toI32K16, checkIdentAllWidths)
"""
    out = _run_lean_stdin(snippet)
    assert "(true, true)" in out, out


def test_fold_output_family_bounds_and_disjoint():
    """`OutputFamily` accurately checks multi-dimensional coordinate bounds, affine byte offsets,
    intra-family element disjointness, and inter-family byte-region disjointness."""
    snippet = """
import AIRLean.Prove.Fold

open AIRLean.Prove

private def famA : OutputFamily :=
  { rank := 2, extents := [4, 8], strides := [8, 1], base := 0, elemBytes := 4 }

private def famB : OutputFamily :=
  { rank := 2, extents := [4, 8], strides := [8, 1], base := 128, elemBytes := 4 }

private def famOverlap : OutputFamily :=
  { rank := 2, extents := [4, 8], strides := [8, 1], base := 124, elemBytes := 4 }

private def famEmpty : OutputFamily :=
  { rank := 2, extents := [0, 8], strides := [8, 1], base := 64, elemBytes := 4 }

private def checkOutputFamily : Bool :=
  famA.inBounds [0, 0] &&
  famA.inBounds [3, 7] &&
  !famA.inBounds [4, 0] &&
  !famA.inBounds [0, 8] &&
  !famA.inBounds [0] &&
  !famA.inBounds [0, 0, 0] &&
  famA.byteOffset [0, 0] == 0 &&
  famA.byteOffset [2, 5] == (2 * 8 + 5) * 4 &&
  famA.endByte == 128 &&
  famA.disjoint famB &&
  famB.disjoint famA &&
  !(famA.disjoint famOverlap) &&
  !(famOverlap.disjoint famA) &&
  famA.disjoint famEmpty &&
  famA.elemDisjoint [1, 2] [1, 3] &&
  !(famA.elemDisjoint [1, 2] [1, 2])

#eval checkOutputFamily
"""
    out = _run_lean_stdin(snippet)
    assert "true" in out, out


def test_ideal_real_tiled_gemm_fma_and_split_k():
    """Opt-in `ideal_real` proves tiled GEMM sum reassociation, FMA chain equivalence, `foldSum`,
    split-K equivalence, distributivity, and rational constant folding, while staying strictly
    separated from `EquivTier.bitExact`."""
    snippet = """
import AIRLean.Prove.IdealReal

open AIRLean.Prove

private def v (i : Nat) : RealExpr := .var i

private def checkTierSeparation : Bool :=
  EquivTier.idealReal != EquivTier.bitExact &&
  EquivTier.bitExact.label == "bit-exact" &&
  EquivTier.idealReal.label ==
    "ideal-real (algebraic over Q/R; ignores IEEE-754 rounding/NaN/overflow)"

private def checkTiledGemm4 : Bool :=
  let a0 := v 0; let a1 := v 1; let a2 := v 2; let a3 := v 3
  let b0 := v 10; let b1 := v 11; let b2 := v 12; let b3 := v 13
  let eTiled :=
    RealExpr.add
      (.add (.mul a0 b0) (.mul a1 b1))
      (.add (.mul a2 b2) (.mul a3 b3))
  let eFma :=
    RealExpr.fma a3 b3 (.fma a2 b2 (.fma a1 b1 (.mul a0 b0)))
  let eFold :=
    RealExpr.foldSum [.mul a0 b0, .mul a1 b1, .mul a2 b2, .mul a3 b3]
  let eReordered :=
    RealExpr.foldSum [.mul b3 a3, .mul b1 a1, .mul b2 a2, .mul b0 a0]
  idealRealEquivB eTiled eFma &&
  idealRealEquivB eTiled eFold &&
  idealRealEquivB eFma eFold &&
  idealRealEquivB eTiled eReordered

private def checkSplitK16 : Bool :=
  let prod (k : Nat) : RealExpr := .mul (v k) (v (100 + k))
  let eNaive := RealExpr.foldSum ((List.range 16).map prod)
  let tile (start : Nat) : RealExpr :=
    RealExpr.fma (v (start + 3)) (v (100 + start + 3))
      (.fma (v (start + 2)) (v (100 + start + 2))
        (.fma (v (start + 1)) (v (100 + start + 1))
          (.mul (v start) (v (100 + start)))))
  let eSplitK :=
    RealExpr.add (.add (tile 0) (tile 4)) (.add (tile 8) (tile 12))
  let eCancelled :=
    RealExpr.sub (.add eSplitK (.mul (v 500) (v 501))) (.mul (v 501) (v 500))
  let eDist1 := RealExpr.foldProd [.add (v 1) (v 2), .add (v 3) (v 4)]
  let eDist2 := RealExpr.foldSum [.mul (v 1) (v 3), .mul (v 1) (v 4),
                                  .mul (v 2) (v 3), .mul (v 2) (v 4)]
  let eRat1 := RealExpr.mul (.add (.const (1 / 3)) (.const (1 / 6))) (v 7)
  let eRat2 := RealExpr.mul (.const (1 / 2)) (v 7)
  let eZero := RealExpr.sub (v 9) (v 9)
  idealRealEquivB eNaive eSplitK &&
  idealRealEquivB eNaive eCancelled &&
  idealRealEquivB eDist1 eDist2 &&
  idealRealEquivB eRat1 eRat2 &&
  idealRealEquivB eZero (.const 0)

#eval (checkTierSeparation, checkTiledGemm4, checkSplitK16)
"""
    out = _run_lean_stdin(snippet)
    assert "(true, true, true)" in out, out


def test_ideal_real_negative_cases():
    """`idealRealEquivB` rejects non-equivalent algebraic expressions: wrong term, wrong sign,
    missing product, extra constant bias, wrong coefficient, and non-commutative subtraction."""
    snippet = """
import AIRLean.Prove.IdealReal

open AIRLean.Prove

private def v (i : Nat) : RealExpr := .var i

private def checkNegatives : Bool :=
  let a0 := v 0; let a1 := v 1; let a2 := v 2; let a3 := v 3
  let b0 := v 10; let b1 := v 11; let b2 := v 12; let b3 := v 13
  let ref := RealExpr.foldSum [.mul a0 b0, .mul a1 b1, .mul a2 b2, .mul a3 b3]
  -- 1. Wrong term (a3*b0 instead of a3*b3)
  let wrongTerm :=
    RealExpr.add
      (.add (.mul a0 b0) (.mul a1 b1))
      (.add (.mul a2 b2) (.mul a3 b0))
  -- 2. Wrong sign (subtraction instead of addition)
  let wrongSign :=
    RealExpr.sub (.add (.mul a0 b0) (.mul a1 b1)) (.add (.mul a2 b2) (.mul a3 b3))
  -- 3. Missing product (only 3 of 4 terms)
  let missingProd :=
    RealExpr.foldSum [.mul a0 b0, .mul a1 b1, .mul a2 b2]
  -- 4. Extra constant bias
  let extraBias := RealExpr.fma a0 b0 (.const 1)
  -- 5. Wrong coefficient (2*a0*b0 vs a0*b0)
  let doubled := RealExpr.add (.mul a0 b0) (.mul a0 b0)
  -- 6. Reversed subtraction (a0 - b0 vs b0 - a0)
  let subAB := RealExpr.sub a0 b0
  let subBA := RealExpr.sub b0 a0
  !(idealRealEquivB ref wrongTerm) &&
  !(idealRealEquivB ref wrongSign) &&
  !(idealRealEquivB ref missingProd) &&
  !(idealRealEquivB extraBias (.mul a0 b0)) &&
  !(idealRealEquivB doubled (.mul a0 b0)) &&
  !(idealRealEquivB subAB subBA)

#eval checkNegatives
"""
    out = _run_lean_stdin(snippet)
    assert "true" in out, out
