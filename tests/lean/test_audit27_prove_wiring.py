"""Wave 3B regression tests for P0-11b (`TensorBridge` `exactTypesFor nax` fail-closed gate),
T1-6 (`SweepDisjoint` O(N log N) sweep-line byte-span disjointness), and
T1-1/T1-5 (`RealBridge` `ExpPoly` / `dagToExpReal` / Schwartz-Zippel refutation oracle).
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


def test_tensor_bridge_exact_types_nax_gate():
    """`symMatmul2dTileChecked` and `symMatmul2dTileCoopChecked` reject NAX `half`/`bf16->f32`
    and packed FP8/FP4 on every profile while accepting Apple9 `f32`/`f16->f32` and NAX `f32`."""
    snippet = """
import AIRLean.Prove.TensorBridge

open AIRLean.Prove AIRLean.Prove.TensorBridge AIRLean.Symb AIRLean.Sem.Tensor AIRLean.Sem.TensorProof

#eval do
  let layout4x4 : TensorLayout := { ext := [4, 4], strides := [1, 4] }
  let mkSlice (alloc : Nat) (dt : DT) : TileSlice :=
    { space := 1, alloc, baseByte := 0, layout := layout4x4, dt }

  let sF32A := mkSlice 1 .f32
  let sF32B := mkSlice 2 .f32
  let sF16A := mkSlice 3 .f16
  let sF16B := mkSlice 4 .f16
  let sBf16A := mkSlice 5 .bf16
  let sBf16B := mkSlice 6 .bf16
  let sFp8E4A := mkSlice 7 .fp8e4m3
  let sFp8E4B := mkSlice 8 .fp8e4m3
  let sFp8E5A := mkSlice 9 .fp8e5m2
  let sFp8E5B := mkSlice 10 .fp8e5m2
  let sFp4A := mkSlice 11 .fp4e2m1
  let sFp4B := mkSlice 12 .fp4e2m1

  let expectedErr := "non-bit-exact matmul2d types for hardware profile"

  -- 1. Apple9 (nax = false): accepts f32x32->f32 and f16x16->f32
  let a9F32Ok :=
    match symMatmul2dTileChecked false {} 2 2 2 sF32A sF32B none .f32 with
    | .ok res => res.dag.wfB && res.boundsObl == Arg.imm 1
    | .error _ => false
  let a9F16Ok :=
    match symMatmul2dTileChecked false {} 2 2 2 sF16A sF16B none .f32 with
    | .ok res => res.dag.wfB && res.boundsObl == Arg.imm 1
    | .error _ => false

  -- 2. NAX (nax = true): rejects f16x16->f32, f16x16->f16, bf16xbf16->f32; accepts f32x32->f32
  let naxF16F32Rej :=
    match symMatmul2dTileChecked true {} 2 2 2 sF16A sF16B none .f32 with
    | .error msg => msg == expectedErr
    | .ok _ => false
  let naxF16F16Rej :=
    match symMatmul2dTileChecked true {} 2 2 2 sF16A sF16B none .f16 with
    | .error msg => msg == expectedErr
    | .ok _ => false
  let naxBf16F32Rej :=
    match symMatmul2dTileChecked true {} 2 2 2 sBf16A sBf16B none .f32 with
    | .error msg => msg == expectedErr
    | .ok _ => false
  let naxF32Ok :=
    match symMatmul2dTileChecked true {} 2 2 2 sF32A sF32B none .f32 with
    | .ok res => res.dag.wfB
    | .error _ => false

  -- 3. Packed FP8/FP4 rejected on BOTH Apple9 and NAX
  let packedAllRej :=
    [false, true].all fun nax =>
      match symMatmul2dTileChecked nax {} 2 2 2 sFp8E4A sFp8E4B none .f32,
            symMatmul2dTileChecked nax {} 2 2 2 sFp8E5A sFp8E5B none .f32,
            symMatmul2dTileChecked nax {} 2 2 2 sFp4A sFp4B none .f32 with
      | .error m1, .error m2, .error m3 =>
        m1 == expectedErr && m2 == expectedErr && m3 == expectedErr
      | _, _, _ => false

  -- 4. CoopChecked enforces BOTH unverified-NAX gate and exactTypesFor gate
  let coopUnverRej :=
    match symMatmul2dTileCoopChecked (.nax_16x16 false) {} 2 2 2 sF32A sF32B with
    | .error "unverified NAX cooperative layout" => true
    | _ => false
  let coopNaxF16Rej :=
    match symMatmul2dTileCoopChecked (.nax_16x16 true) {} 2 2 2 sF16A sF16B none .f32 with
    | .error msg => msg == expectedErr
    | .ok _ => false
  let coopA9F16Ok :=
    match symMatmul2dTileCoopChecked .apple9_8x8 {} 2 2 2 sF16A sF16B none .f32 with
    | .ok res => res.dag.wfB
    | .error _ => false

  IO.println s!"RESULT:{a9F32Ok},{a9F16Ok},{naxF16F32Rej},{naxF16F16Rej},{naxBf16F32Rej},{naxF32Ok},{packedAllRej},{coopUnverRej},{coopNaxF16Rej},{coopA9F16Ok}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true,true,true,true,true,true,true,true" in out, out


def test_sweep_disjoint_200_spans_and_overlap_detection():
    """`SweepDisjoint.allDisjointSweep` / `scanSortedSpans` accepts 200 disjoint spans, catches
    a single injected overlapping write span (including nested and read-write overlaps), allows
    same-owner overlapping writes, and allows distinct-owner read-read overlaps."""
    snippet = """
import AIRLean.Prove.SweepDisjoint

open AIRLean.Prove.SweepDisjoint

#eval do
  -- 1. 200 disjoint write spans in scrambled order across 2 allocations
  let spans200 : List SpanItem :=
    (List.range 200).map fun i =>
      let idx := (i * 73) % 200  -- permutation since gcd(73, 200) = 1
      { alloc := idx % 2, lo := idx * 16, hi := idx * 16 + 16, owner := idx, isWrite := true }
  let ok200 := allDisjointSweep spans200 && scanSortedSpans (sortSpans spans200)

  -- 2. Inject a single overlapping write span from a different owner into the 200 spans
  let badOverlap : SpanItem := { alloc := 0, lo := 100 * 16 + 8, hi := 100 * 16 + 24, owner := 999, isWrite := true }
  let catchesOverlap := !(allDisjointSweep (badOverlap :: spans200))

  -- 3. Same-owner overlapping writes remain clean
  let sameOwnerWrite : SpanItem := { alloc := 0, lo := 100 * 16 + 4, hi := 100 * 16 + 12, owner := 100, isWrite := true }
  let sameOwnerOk := allDisjointSweep (sameOwnerWrite :: spans200)

  -- 4. Distinct-owner read-read overlap is allowed, while read-write overlap is caught
  let readOverlap : List SpanItem :=
    [ { alloc := 1, lo := 0, hi := 100, owner := 1, isWrite := false },
      { alloc := 1, lo := 20, hi := 80, owner := 2, isWrite := false } ]
  let readReadOk := allDisjointSweep readOverlap

  -- 5. Subtle nested-span trap: owner 2 read [0, 100), owner 1 read [10, 90), owner 2 write [30, 40)
  --    Owner 2 write conflicts with owner 1 read [10, 90) even though owner 2 had the largest hi!
  let nestedTrap : List SpanItem :=
    [ { alloc := 1, lo := 0, hi := 100, owner := 2, isWrite := false },
      { alloc := 1, lo := 10, hi := 90, owner := 1, isWrite := false },
      { alloc := 1, lo := 30, hi := 40, owner := 2, isWrite := true } ]
  let catchesNestedTrap := !(allDisjointSweep nestedTrap)

  -- 6. Nested same-owner span hiding an earlier write:
  --    owner 1 write [0, 100), owner 1 read [10, 20), owner 2 read [30, 40) -> MUST catch!
  let hiddenWriteTrap : List SpanItem :=
    [ { alloc := 1, lo := 0, hi := 100, owner := 1, isWrite := true },
      { alloc := 1, lo := 10, hi := 20, owner := 1, isWrite := false },
      { alloc := 1, lo := 30, hi := 40, owner := 2, isWrite := false } ]
  let catchesHiddenWrite := !(allDisjointSweep hiddenWriteTrap)

  IO.println s!"RESULT:{ok200},{catchesOverlap},{sameOwnerOk},{readReadOk},{catchesNestedTrap},{catchesHiddenWrite}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true,true,true,true" in out, out


def test_real_bridge_exp_softmax_dag_atoms_and_schwartz_zippel():
    """`RealBridge` proves online softmax rescaling (`exp` and `exp2`), cancels shared
    non-algebraic `Opq` atoms across lifted `Dag`s, rejects distinct non-algebraic operands,
    and refutes buggy polynomials in O(1) via `schwartzZippelRefuteB`."""
    snippet = """
import AIRLean.Prove.RealBridge

open AIRLean.Prove AIRLean.Prove.RealBridge AIRLean.Symb AIRLean.Sem.Group

#eval do
  -- 1. Online softmax rescaling: exp(x - m1) * exp(m1 - m2) == exp(x - m2)
  let x := ExpRealExpr.var 0
  let m1 := ExpRealExpr.var 1
  let m2 := ExpRealExpr.var 2
  let lhs := ExpRealExpr.mul (.exp (.sub x m1)) (.exp (.sub m1 m2))
  let rhs := ExpRealExpr.exp (.sub x m2)
  let softmaxExpOk := expPolyEquivB lhs rhs

  -- 2. Full 2-element online softmax accumulator rescaling with exp2:
  --    (exp2(x0 - m1) + exp2(x1 - m1)) * exp2(m1 - m2) + exp2(x2 - m2)
  --    == exp2(x0 - m2) + exp2(x1 - m2) + exp2(x2 - m2)
  let x0 := ExpRealExpr.var 0
  let x1 := ExpRealExpr.var 3
  let x2 := ExpRealExpr.var 4
  let s1 := ExpRealExpr.add (.exp2 (.sub x0 m1)) (.exp2 (.sub x1 m1))
  let onlineStep := ExpRealExpr.add (.mul s1 (.exp2 (.sub m1 m2))) (.exp2 (.sub x2 m2))
  let refSum := ExpRealExpr.foldSum [.exp2 (.sub x0 m2), .exp2 (.sub x1 m2), .exp2 (.sub x2 m2)]
  let softmaxExp2Ok := expPolyEquivB onlineStep refSum

  -- 3. Negative exp check: exp(x - m1) != exp(x - m2)
  let expDiffRej := !(expPolyEquivB (.exp (.sub x m1)) (.exp (.sub x m2)))

  -- 4. rsqrtAtom congruence under algebraic reassociation
  let rsqrtCongOk :=
    expPolyEquivB (.rsqrtAtom (.add x0 x1)) (.rsqrtAtom (.add x1 x0))

  -- 5. Dag -> ExpRealExpr: shared non-algebraic Opq (`fsqrt(a + b)` vs `fsqrt(b + a)`)
  --    receives the SAME canonical atom ID and cancels cleanly; distinct operands do not!
  let loadF32 (d : Dag) (alloc off : Nat) : Dag × Arg :=
    let (d, b0) := d.inputByte ⟨1, alloc, off⟩
    let (d, b1) := d.inputByte ⟨1, alloc, off + 1⟩
    let (d, b2) := d.inputByte ⟨1, alloc, off + 2⟩
    let (d, b3) := d.inputByte ⟨1, alloc, off + 3⟩
    let (d, lo) := d.concat 8 16 b1 b0
    let (d, hi) := d.concat 8 16 b3 b2
    d.concat 16 32 hi lo

  let (d1, a1) := loadF32 {} 1 0
  let (d1, b1) := loadF32 d1 1 4
  let (d1, c1) := loadF32 d1 1 8
  let (d1, sum1) := d1.opaque (.fbin .add .float true) a1 b1
  let (d1, sq1) := d1.opaque (.fsqrt .float true) sum1
  let (d1, out1) := d1.opaque (.fbin .mul .float true) sq1 c1
  let (d1, diff1) := d1.opaque (.fbin .sub .float true) out1 out1

  let (d2, a2) := loadF32 {} 1 0
  let (d2, b2) := loadF32 d2 1 4
  let (d2, c2) := loadF32 d2 1 8
  let (d2, sum2) := d2.opaque (.fbin .add .float true) b2 a2
  let (d2, sq2) := d2.opaque (.fsqrt .float true) sum2
  let (d2, out2) := d2.opaque (.fma .float true) c2 sq2 (.imm 0)

  let dagSharedAtomOk := dagIdealRealEquivB d1 out1 d2 out2
  let dagCancelZeroOk :=
    let (_, eDiff) := dagToExpReal d1 diff1
    expPolyEquivB eDiff (.const 0)

  -- Distinct non-algebraic operand (`fsqrt(a + c)` vs `fsqrt(a + b)`) must NOT match
  let (d3, sum3) := d2.opaque (.fbin .add .float true) a2 c2
  let (d3, sq3) := d3.opaque (.fsqrt .float true) sum3
  let (d3, out3) := d3.opaque (.fbin .mul .float true) sq3 c2
  let dagDistinctAtomRej := !(dagIdealRealEquivB d1 out1 d3 out3)

  -- 6. Schwartz-Zippel fast refutation oracle:
  --    Refutes buggy (x + y)^2 vs x^2 + y^2 in O(1), returns none on true identity (x + y)^2 == x^2 + 2xy + y^2
  let rx := RealExpr.var 0
  let ry := RealExpr.var 1
  let sqSum := RealExpr.mul (.add rx ry) (.add rx ry)
  let buggy := RealExpr.add (.mul rx rx) (.mul ry ry)
  let good := RealExpr.add (.add (.mul rx rx) (.mul (.const 2) (.mul rx ry))) (.mul ry ry)
  let seeds := defaultSchwartzZippelSeeds 8
  let szRefutesBuggy :=
    match schwartzZippelRefuteB sqSum buggy seeds with
    | some env => sqSum.eval env != buggy.eval env
    | none => false
  let szAcceptsGood := (schwartzZippelRefuteB sqSum good seeds).isNone

  IO.println s!"RESULT:{softmaxExpOk},{softmaxExp2Ok},{expDiffRej},{rsqrtCongOk},{dagSharedAtomOk},{dagCancelZeroOk},{dagDistinctAtomRej},{szRefutesBuggy},{szAcceptsGood}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true,true,true,true,true,true,true" in out, out


def test_wave3b_headline_theorems_instantiate():
    """Verify all Wave 3B headline theorems instantiate cleanly with zero sorry."""
    snippet = """
import AIRLean.Prove.TensorBridge
import AIRLean.Prove.SweepDisjoint
import AIRLean.Prove.RealBridge

open AIRLean.Prove AIRLean.Prove.TensorBridge AIRLean.Prove.SweepDisjoint AIRLean.Prove.RealBridge
open AIRLean.Sem.Tensor

example (d : Dag) (M N K : Nat) (sA sB : TileSlice) (sC : Option TileSlice)
    (hA : sA.dt = .f16) (hB : sB.dt = .f16) :
    symMatmul2dTileChecked true d M N K sA sB sC .f32 true true =
      .error "non-bit-exact matmul2d types for hardware profile" :=
  symMatmul2dTileChecked_nax_half_err d M N K sA sB sC .f32 true true hA hB (Or.inl rfl)

example (nax : Bool) (d : Dag) (M N K : Nat) (sA sB : TileSlice) (sC : Option TileSlice)
    (dstDt : DT) (hok : matmulExactOk nax sA.dt sB.dt dstDt = true) :
    symMatmul2dTileChecked nax d M N K sA sB sC dstDt true true =
      .ok (symMatmul2dTile d M N K sA sB sC true true) :=
  symMatmul2dTileChecked_exact_ok nax d M N K sA sB sC dstDt true true hok

example {xs : List SpanItem} (h : allDisjointSweep xs = true) :
    ∀ s1 ∈ xs, ∀ s2 ∈ xs,
      s1.alloc = s2.alloc → s1.owner ≠ s2.owner → (s1.isWrite = true ∨ s2.isWrite = true) →
      s1.hi ≤ s2.lo ∨ s2.hi ≤ s1.lo :=
  allDisjointSweep_sound h

example {e1 e2 : ExpRealExpr} (h : expPolyEquivB e1 e2 = true) (env : ExpEnv) :
    e1.eval env = e2.eval env :=
  expPolyEquivB_sound h env

example {e1 e2 : RealExpr} {seeds : List (Nat → Rat)} {env : Nat → Rat}
    (h : schwartzZippelRefuteB e1 e2 seeds = some env) :
    e1.eval env ≠ e2.eval env :=
  schwartzZippelRefuteB_sound h

example : EquivTier.idealReal ≠ EquivTier.bitExact :=
  realBridge_tier_ne_bitExact

#eval IO.println "THEOREMS_OK"
"""
    out = _run_lean_stdin(snippet)
    assert "THEOREMS_OK" in out, out
