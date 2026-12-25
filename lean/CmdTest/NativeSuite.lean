import Lean.Data.Json
import AIRLean.IR.Parse
import AIRLean.Overflow.ShiftAlignCheck
import AIRLean.Prove.AtomicCellDefs
import AIRLean.Prove.AtomicSlotAxioms
import AIRLean.Prove.BenignWriteDefs
import AIRLean.Prove.Dag
import AIRLean.Prove.Equiv
import AIRLean.Prove.FastDivmodDefs
import AIRLean.Prove.Fold
import AIRLean.Prove.FoldExt
import AIRLean.Prove.FpCertDefs
import AIRLean.Prove.IdealRealDefs
import AIRLean.Prove.LoopSummary
import AIRLean.Prove.PackedDecode
import AIRLean.Prove.PrecisionGate
import AIRLean.Prove.RealBridgeDefs
import AIRLean.Prove.RedundantBarrierDefs
import AIRLean.Prove.RelSim
import AIRLean.Prove.RelSimCheck
import AIRLean.Prove.RoundoffDefs
import AIRLean.Prove.RoundoffBridge
import AIRLean.Prove.RoundoffExtDefs
import AIRLean.Prove.SegmentCensus
import AIRLean.Prove.Spec
import AIRLean.Prove.SweepDisjoint
import AIRLean.Prove.TensorBridge
import AIRLean.Prove.UniversalSafetyDefs
import AIRLean.Prove.VerifiedRewritesDefs
import AIRLean.Sem.AffineRun
import AIRLean.Sem.ReplayPrefix
import AIRLean.Symb.Congruence
import AIRLean.Symb.DiffBound
import AIRLean.Symb.WrappedInterval
import AIRLean.Verdict.Assumptions
import AIRLean.Verdict.DiffCheck
import AIRLean.Verdict.FeatureCheck
import AIRLean.Verdict.Guards
import AIRLean.Verdict.OptGate
import AIRLean.Verdict.PrecisionLint
import AIRLean.Verdict.ReportLint
import AIRLean.Verdict.Seal
import AIRLean.Verdict.Trust
import Cmd.ProveCheck
import CmdTest.NativeSuiteWaves

namespace AIRLean.Cmd.NativeSuite

/-!
`lake exe airlean-test native-suite [SUBSET ...]` (`CmdTest.NativeSuite`): compiled native Lean 4
test harness running 37 suites total — the 20 core prove/verdict suites defined here (covering
`RelSim`, `FpCert`, `UniversalSafety`, `VerifiedRewrites`, `ReportLint`, `DiffCheck`, `OptGate`,
and core prove/abstract-domain checks) plus the 17 `waveAndCoreSuites` from
`CmdTest.NativeSuiteWaves`.

Prints `PASS <name>` or `FAIL <name>` per suite, followed by `native-suite: <passed>/<total> passed`,
and exits `0` when all selected suites pass (or `1` on failure, `2` if a filter matches no suite).
-/

-- ============================================================================
-- 1. RelSim & Loop Equivalence (`test_relsim_loop_equiv.py`)
-- ============================================================================
namespace SRelSim
open AIRLean.Prove
open AIRLean.Prove.RelSim
open AIRLean.Prove.LoopSummary
open AIRLean.Prove.SweepDisjoint

private def mkFrame (writes : List ((Nat × Nat) × Nat)) : MapFrame (Nat × Nat) Nat :=
  ⟨writes⟩

def check (_ : Unit) : Bool :=
  let base : (Nat × Nat) → Nat := fun (al, off) => al * 100 + off
  let f1 := mkFrame [((0, 0), 11), ((0, 1), 22)]
  let f2 := mkFrame [((0, 4), 33), ((0, 5), 44)]
  let m12 := rebaseMem f2 (rebaseMem f1 base)
  let m21 := rebaseMem f1 (rebaseMem f2 base)
  let commOk := (List.range 8).all fun off => m12 (0, off) == m21 (0, off)
  let readOk := m12 (0, 2) == base (0, 2) && m12 (0, 7) == base (0, 7)
  let spans : List SpanItem :=
    [ { alloc := 0, lo := 0, hi := 2, owner := 1, isWrite := true }
    , { alloc := 0, lo := 4, hi := 6, owner := 2, isWrite := true } ]
  let sweepOk := allDisjointSweep spans

  -- Cyclic permutation on Fin 5: rank i = (i + 2) % 5, inv j = (j + 3) % 5
  let π : IterBijection 5 :=
    { rank := fun i => ⟨(i.val + 2) % 5, Nat.mod_lt _ (by omega)⟩
      inv := fun j => ⟨(j.val + 3) % 5, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by apply Fin.ext; dsimp only; omega
      right_inv := fun j => by apply Fin.ext; dsimp only; omega }

  let terms : Fin 5 → BitVec 32 := fun i => BitVec.ofNat 32 ((i.val + 1) * 0x10001)
  let r1 := reduceFin (bvSemiringOps 32) terms 0x00000007#32
  let r2 := reduceFin (bvSemiringOps 32) (fun i => terms (π.rank i)) 0x00000007#32

  let frames : Fin 5 → MapFrame Nat Nat := fun i => ⟨[(i.val, (i.val + 1) * 9)]⟩
  let mf1 := runFin (fun i mem => rebaseMem (frames i) mem) (fun x => x)
  let mf2 := runFin (fun i mem => rebaseMem (frames (π.rank i)) mem) (fun x => x)
  let mapPermOk := (List.range 8).all fun x => mf1 x == mf2 x

  commOk && readOk && sweepOk && (r1 == r2) && mapPermOk
end SRelSim

def checkRelSim (_ : Unit) : Bool := SRelSim.check ()

-- ============================================================================
-- 2. FpCert & RelSimCheck (`test_fpcert_and_relsim_check.py`)
-- ============================================================================
namespace SFpCert
open AIRLean.IR
open AIRLean.Prove
open AIRLean.Prove.FpCert
open AIRLean.Prove.RelSim
open AIRLean.Prove.LoopSummary
open AIRLean.Prove.SweepDisjoint
open AIRLean.Prove.RelSimCheck
open Lean (Json)

private def iv (lo hi : Int) : DyInterval := ⟨Dy.ofInt lo, Dy.ofInt hi⟩

private def fp16FmaCert (atol rtol : Rat) : FpErrorCert :=
  { format := .half
    ftz := false
    appleBfloatFma := true
    useSterbenz := true
    refIsExact := false
    inputs := [("a", iv 1 2), ("b", iv 1 2), ("c", iv 1 2)]
    ref := .add (.mul (.var "a") (.var "b")) (.var "c")
    opt := .fma (.var "a") (.var "b") (.var "c")
    atol := atol
    rtol := rtol
    subdivDepth := 0 }

private def bf16FmaCert (appleViaF32 : Bool) (atol rtol : Rat) : FpErrorCert :=
  { format := .bfloat
    ftz := true
    appleBfloatFma := appleViaF32
    useSterbenz := true
    refIsExact := true
    inputs := [("a", iv 1 2), ("b", iv 1 2), ("c", iv 1 2)]
    ref := .add (.mul (.var "a") (.var "b")) (.var "c")
    opt := .fma (.var "a") (.var "b") (.var "c")
    atol := atol
    rtol := rtol
    subdivDepth := 0 }

private def sterbenzCert (useSt : Bool) : FpErrorCert :=
  { format := .half
    ftz := false
    useSterbenz := useSt
    refIsExact := true
    inputs := [("x", iv 1 2), ("y", iv 1 2)]
    ref := .sub (.var "x") (.var "y")
    opt := .sub (.var "x") (.var "y")
    atol := 0
    rtol := 0
    subdivDepth := 0 }

private def affineCancelCert : FpErrorCert :=
  { format := .float
    ftz := false
    refIsExact := true
    inputs := [("x", iv 0 10)]
    ref := .const (Dy.ofInt 1)
    opt := .sub (.add (.var "x") (.const (Dy.ofInt 1))) (.var "x")
    atol := mkRat 1 100000
    rtol := mkRat 1 100000
    subdivDepth := 0 }

private def subdivCert (depth : Nat) : FpErrorCert :=
  { format := .float
    ftz := false
    refIsExact := true
    inputs := [("x", iv 0 1)]
    ref := .mul (.var "x") (.var "x")
    opt := .mul (.var "x") (.add (.var "x") (.const (Dy.pow2 (-12))))
    atol := mkRat 1 100
    rtol := mkRat 1 100
    subdivDepth := depth }

private def overflowCert : FpErrorCert :=
  { format := .half
    refIsExact := true
    inputs := []
    ref := .add (.const (Dy.ofInt 60000)) (.const (Dy.ofInt 60000))
    opt := .add (.const (Dy.ofInt 60000)) (.const (Dy.ofInt 60000))
    atol := 1
    rtol := 1 }

private def divZeroCert : FpErrorCert :=
  { format := .float
    refIsExact := true
    inputs := [("x", iv 1 2), ("y", iv (-1) 1)]
    ref := .div (.var "x") (.var "y")
    opt := .div (.var "x") (.var "y")
    atol := 1
    rtol := 1 }

private def divSafeCert : FpErrorCert :=
  { format := .float
    refIsExact := true
    inputs := [("x", iv 1 2), ("y", iv 1 2)]
    ref := .div (.var "x") (.var "y")
    opt := .div (.var "x") (.var "y")
    atol := mkRat 1 1000000
    rtol := mkRat 1 1000000 }

private def sqrtNegCert : FpErrorCert :=
  { format := .float
    refIsExact := true
    inputs := [("x", iv (-1) 4)]
    ref := .sqrt (.var "x")
    opt := .sqrt (.var "x")
    atol := 1
    rtol := 1 }

private def sqrtSafeCert : FpErrorCert :=
  { format := .float
    refIsExact := true
    inputs := [("x", iv 1 4)]
    ref := .sqrt (.var "x")
    opt := .sqrt (.var "x")
    atol := mkRat 1 1000000
    rtol := mkRat 1 1000000 }

private def negTolCert : FpErrorCert :=
  { format := .float
    refIsExact := true
    inputs := [("x", iv 1 2)]
    ref := .var "x"
    opt := .var "x"
    atol := mkRat (-1) 1000
    rtol := 0 }

private def dupVarCert : FpErrorCert :=
  { format := .float
    refIsExact := true
    inputs := [("x", iv 1 2), ("x", iv 1 2)]
    ref := .var "x"
    opt := .var "x"
    atol := 1
    rtol := 1 }

private def runAllFpCertChecks (_ : Unit) : Bool :=
  let c1Pass := checkFpErrorCert (fp16FmaCert (mkRat 1 100) (mkRat 1 100))
  let c1Fail := !(checkFpErrorCert (fp16FmaCert (mkRat 1 100000) (mkRat 1 100000)))
  let inferOk := match inferTightestBound (fp16FmaCert 0 0) with
    | some (a, r) => checkFpErrorCert (fp16FmaCert a r)
    | none => false
  let bfAppleBound := inferTightestBound (bf16FmaCert true 0 0)
  let bfSingleBound := inferTightestBound (bf16FmaCert false 0 0)
  let bfDoubleRoundStrict := match bfAppleBound, bfSingleBound with
    | some (_, rApple), some (_, rSingle) => decide (rSingle < rApple)
    | _, _ => false
  let bfPass := checkFpErrorCert (bf16FmaCert true (mkRat 1 100) (mkRat 1 100))
  let bfFail := !(checkFpErrorCert (bf16FmaCert true (mkRat 1 10000) (mkRat 1 10000)))
  let sterbPass := checkFpErrorCert (sterbenzCert true)
  let sterbNoFail := !(checkFpErrorCert (sterbenzCert false))
  let affPass := checkFpErrorCert affineCancelCert
  let sub0Fail := !(checkFpErrorCert (subdivCert 0))
  let sub4Pass := checkFpErrorCert (subdivCert 4)
  let ovfFail := !(checkFpErrorCert overflowCert) && (inferTightestBound overflowCert).isNone
  let div0Fail := !(checkFpErrorCert divZeroCert)
  let divOk := checkFpErrorCert divSafeCert
  let sqNegFail := !(checkFpErrorCert sqrtNegCert)
  let sqOk := checkFpErrorCert sqrtSafeCert
  let negFail := !(checkFpErrorCert negTolCert)
  let dupFail := !(checkFpErrorCert dupVarCert)
  let rtCert := fp16FmaCert (mkRat 1 100) (mkRat 3 1000)
  let jsonRt := match FpErrorCert.parseJson? rtCert.toJson.compress with
    | .ok parsed => parsed == rtCert
    | .error _ => false
  let jsonVerifyOk := match (verifyFpCertJson rtCert.toJson).getObjValAs? Bool "ok" with
    | .ok true => true
    | _ => false
  let jsonVerifyRej := match (verifyFpCertJson (fp16FmaCert 0 0).toJson).getObjValAs? Bool "ok" with
    | .ok false => true
    | _ => false
  c1Pass && c1Fail && inferOk && bfDoubleRoundStrict && bfPass && bfFail &&
  sterbPass && sterbNoFail && affPass && sub0Fail && sub4Pass &&
  ovfFail && div0Fail && divOk && sqNegFail && sqOk && negFail && dupFail &&
  jsonRt && jsonVerifyOk && jsonVerifyRej

private def disjointSpans : List SpanItem :=
  [ { alloc := 0, lo := 0, hi := 64, owner := 0, isWrite := true }
  , { alloc := 0, lo := 64, hi := 128, owner := 1, isWrite := true }
  , { alloc := 0, lo := 128, hi := 192, owner := 2, isWrite := true } ]

private def overlappingSpans : List SpanItem :=
  [ { alloc := 0, lo := 0, hi := 80, owner := 0, isWrite := true }
  , { alloc := 0, lo := 64, hi := 128, owner := 1, isWrite := true } ]

private def stageDisjointSpans : List SpanItem :=
  [ { alloc := 1, lo := 0, hi := 1024, owner := 0, isWrite := false }
  , { alloc := 1, lo := 1024, hi := 2048, owner := 1, isWrite := true } ]

private def runAllRelSimCheckTests (_ : Unit) : Bool :=
  let uRat := checkParamNCert (.unroll 4 .rat)
  let uBv := checkParamNCert (.unroll 8 (.bv 32))
  let uTrop := checkParamNCert (.unroll 2 .tropMax)
  let iOk := checkParamNCert (.interchange 8 16 .int disjointSpans)
  let tOk := checkParamNCert (.tile 32 (.bv 32) disjointSpans)
  let pp1Ok := checkParamNCert (.pingPong false 2 stageDisjointSpans)
  let pp2Ok := checkParamNCert (.pingPong true 2 stageDisjointSpans)
  let uZeroFail := !(checkParamNCert (.unroll 0 .rat))
  let uBv0Fail := !(checkParamNCert (.unroll 4 (.bv 0)))
  let iZeroOuterFail := !(checkParamNCert (.interchange 0 16 .int []))
  let iZeroInnerFail := !(checkParamNCert (.interchange 8 0 .int []))
  let iOverlapFail := !(checkParamNCert (.interchange 8 16 .int overlappingSpans))
  let tZeroFail := !(checkParamNCert (.tile 0 .int []))
  let tOverlapFail := !(checkParamNCert (.tile 16 .int overlappingSpans))
  let ppBadSlotsFail := !(checkParamNCert (.pingPong false 3 []))
  let ppOverlapFail := !(checkParamNCert (.pingPong true 2 overlappingSpans))
  let πTrans := transposeBijection 3 5
  let transBijOk := (List.finRange 15).all fun i =>
    πTrans.inv (πTrans.rank i) == i && πTrans.rank (πTrans.inv i) == i
  let πTile := tileOrderBijection 13 4 (by omega)
  let tileBijOk := (List.finRange 13).all fun i =>
    πTile.inv (πTile.rank i) == i && πTile.rank (πTile.inv i) == i
  let chunks := AIRLean.Prove.RelSimCheck.chunkList 4 (List.range 13)
  let chunkOk := chunks.flatten == List.range 13 && chunks.length == 4
  let certs : List ParamNCert :=
    [ .unroll 4 .rat
    , .interchange 8 16 (.bv 32) disjointSpans
    , .tile 32 .tropMax disjointSpans
    , .pingPong true 2 stageDisjointSpans ]
  let jsonRt := certs.all fun c =>
    match ParamNCert.parseJson? c.toJson.compress with
    | .ok c' => c' == c
    | .error _ => false
  let verifyPos := match (verifyParamNCertJson (ParamNCert.unroll 4 .rat).toJson).getObjValAs? Bool "ok" with
    | .ok true => true
    | _ => false
  let verifyNeg := match (verifyParamNCertJson (ParamNCert.unroll 0 .rat).toJson).getObjValAs? Bool "ok" with
    | .ok false => true
    | _ => false
  uRat && uBv && uTrop && iOk && tOk && pp1Ok && pp2Ok &&
  uZeroFail && uBv0Fail && iZeroOuterFail && iZeroInnerFail && iOverlapFail &&
  tZeroFail && tOverlapFail && ppBadSlotsFail && ppOverlapFail &&
  transBijOk && tileBijOk && chunkOk && jsonRt && verifyPos && verifyNeg

def check (_ : Unit) : Bool := runAllFpCertChecks () && runAllRelSimCheckTests ()
end SFpCert

def checkFpCert (_ : Unit) : Bool := SFpCert.check ()

-- ============================================================================
-- 3. Universal Safety (`test_universal_safety.py`)
-- ============================================================================
namespace SUniversalSafety
open Lean (Json)
open AIRLean
open AIRLean.IR
open AIRLean.Symb
open AIRLean.Prove.UniversalSafety

private def testPart1 (_ : Unit) : Bool :=
  let safe1d : AffineAccess :=
    { bufSlot := 0, base := 0, strideTid := 4, strideIter := 0, offset := 0,
      elemBytes := 4, bufBytes := 4096, isWrite := true, alignBytes := 4 }
  let safe2d : AffineAccess :=
    { bufSlot := 0, base := 0, strideTid := 64, strideIter := 4, offset := 0,
      elemBytes := 4, bufBytes := 65536, isWrite := true, alignBytes := 4 }
  let safeHuge : AffineAccess :=
    { bufSlot := 0, base := 0, strideTid := 4, strideIter := 0, offset := 0,
      elemBytes := 4, bufBytes := 4000000000, isWrite := true, alignBytes := 4 }
  let oobBy1 : AffineAccess :=
    { bufSlot := 0, base := 0, strideTid := 4, strideIter := 0, offset := 0,
      elemBytes := 4, bufBytes := 4095, isWrite := true, alignBytes := 4 }
  let misalign : AffineAccess :=
    { bufSlot := 0, base := 0, strideTid := 4, strideIter := 0, offset := 2,
      elemBytes := 4, bufBytes := 8192, isWrite := true, alignBytes := 4 }
  let dbSafe : DiffBoundOobCert :=
    { guardCs := #[{ lhs := 0, rhs := 1, bound := 0 }, { lhs := 1, rhs := 2, bound := 0 }]
      addrVar := 0, boundVar := 2, cycle := [0, 1, 2] }
  let dbBad : DiffBoundOobCert :=
    { guardCs := #[{ lhs := 0, rhs := 1, bound := 4 }, { lhs := 1, rhs := 2, bound := 0 }]
      addrVar := 0, boundVar := 2, cycle := [0, 1, 2] }
  checkAffineBoundsB 1024 1 safe1d &&
  checkAffineBoundsB 1024 16 safe2d &&
  checkAffineBoundsB 1000000000 1 safeHuge &&
  !checkAffineBoundsB 1024 1 oobBy1 &&
  checkAffineAlignB safe1d &&
  !checkAffineAlignB misalign &&
  checkDiffBoundOobB dbSafe &&
  !checkDiffBoundOobB dbBad

private def testPart2 (_ : Unit) : Bool :=
  let wDisjoint : List ThreadWriteSpec :=
    [{ alloc := 0, base := 0, strideTid := 4, spanBytes := 4, isWrite := true }]
  let wAoS : List ThreadWriteSpec :=
    [ { alloc := 0, base := 0, strideTid := 8, spanBytes := 4, isWrite := true }
    , { alloc := 0, base := 4, strideTid := 8, spanBytes := 4, isWrite := true } ]
  let wInPlace : List ThreadWriteSpec :=
    [ { alloc := 0, base := 0, strideTid := 4, spanBytes := 4, isWrite := false }
    , { alloc := 0, base := 0, strideTid := 4, spanBytes := 4, isWrite := true } ]
  let wOverlapRace : List ThreadWriteSpec :=
    [{ alloc := 0, base := 0, strideTid := 2, spanBytes := 4, isWrite := true }]
  let wShiftRace : List ThreadWriteSpec :=
    [ { alloc := 0, base := 0, strideTid := 4, spanBytes := 4, isWrite := true }
    , { alloc := 0, base := 4, strideTid := 4, spanBytes := 4, isWrite := true } ]
  let wBroadcastRace : List ThreadWriteSpec :=
    [{ alloc := 0, base := 0, strideTid := 0, spanBytes := 4, isWrite := true }]
  let rBroadcastSafe : List ThreadWriteSpec :=
    [ { alloc := 1, base := 0, strideTid := 0, spanBytes := 4, isWrite := false }
    , { alloc := 0, base := 0, strideTid := 4, spanBytes := 4, isWrite := true } ]
  let wIrregularSafe : List ThreadWriteSpec :=
    [ { alloc := 0, base := 0, strideTid := 16, spanBytes := 4, isWrite := true }
    , { alloc := 0, base := 8, strideTid := 4, spanBytes := 4, isWrite := true } ]
  let wEpochPair : List ThreadWriteSpec :=
    [ { alloc := 3, addrSpace := 3, base := 0, strideTid := 4, spanBytes := 4, isWrite := true, epoch := 0 }
    , { alloc := 3, addrSpace := 3, base := 0, strideTid := 0, spanBytes := 16, isWrite := false, epoch := 1 } ]
  let tgBarGood : List BarrierEpochSpec := [{ epoch := 0, memFlags := 2 }]
  let tgBarWrong : List BarrierEpochSpec := [{ epoch := 0, memFlags := 1 }]
  checkUniversalDrfB 1000000 wDisjoint &&
  checkUniversalDrfB 1000000 wAoS &&
  checkUniversalDrfB 1024 wInPlace &&
  !checkUniversalDrfB 16 wOverlapRace &&
  !checkUniversalDrfB 16 wShiftRace &&
  !checkUniversalDrfB 4 wBroadcastRace &&
  checkUniversalDrfB 1024 rBroadcastSafe &&
  !checkAffineDrfB 2 wIrregularSafe &&
  checkSweepDrfB 2 wIrregularSafe &&
  checkUniversalDrfB 2 wIrregularSafe &&
  checkEpochDrfB 32 wEpochPair tgBarGood &&
  !checkEpochDrfB 32 wEpochPair tgBarWrong

private def testPart3 (_ : Unit) : Bool :=
  let ascSafe : LoopMeasureCert :=
    { loopName := "asc", dir := .ascending, initBound := 0, stepDelta := 4, exitBound := 64, bitWidth := 64 }
  let descSafe : LoopMeasureCert :=
    { loopName := "desc", dir := .descending, initBound := 100, stepDelta := 3, exitBound := 0, bitWidth := 64 }
  let zeroStep : LoopMeasureCert :=
    { loopName := "inf0", dir := .ascending, initBound := 0, stepDelta := 0, exitBound := 64, bitWidth := 64 }
  let negStep : LoopMeasureCert :=
    { loopName := "infNeg", dir := .ascending, initBound := 0, stepDelta := -1, exitBound := 64, bitWidth := 64 }
  let i32Wrap : LoopMeasureCert :=
    { loopName := "liger1573", dir := .ascending, initBound := 0, stepDelta := 4,
      exitBound := 2147483647, bitWidth := 32 }
  let i32Safe : LoopMeasureCert :=
    { loopName := "i32ok", dir := .ascending, initBound := 0, stepDelta := 4,
      exitBound := 1024, bitWidth := 32 }
  checkLoopTerminatesB ascSafe &&
  (ascSafe.maxSteps == 16) &&
  checkLoopTerminatesB descSafe &&
  (descSafe.maxSteps == 34) &&
  !checkLoopTerminatesB zeroStep &&
  !checkLoopTerminatesB negStep &&
  !checkLoopTerminatesB i32Wrap &&
  checkLoopTerminatesB i32Safe

private def mkSafeVecAddModule : IR.Module :=
  let f32 := Ty.float .float
  let ptrF32 := Ty.ptr f32 1
  let i32 := Ty.int 32
  let entry : Block :=
    { label := "entry"
      instrs := #[
        { res := some "pa", ty := ptrF32, op := .gep f32 (.local "a" ptrF32) [.local "tid" i32], line := 1 },
        { res := some "va", ty := f32, op := .load f32 (.local "pa" ptrF32) (some 4), line := 2 },
        { res := some "pb", ty := ptrF32, op := .gep f32 (.local "b" ptrF32) [.local "tid" i32], line := 3 },
        { res := some "vb", ty := f32, op := .load f32 (.local "pb" ptrF32) (some 4), line := 4 },
        { res := some "sum", ty := f32, op := .bin .fadd (.local "va" f32) (.local "vb" f32), line := 5 },
        { res := some "po", ty := ptrF32, op := .gep f32 (.local "out" ptrF32) [.local "tid" i32], line := 6 },
        { res := none, ty := .void, op := .store (.local "sum" f32) (.local "po" ptrF32) (some 4), line := 7 },
        { res := none, ty := .void, op := .ret none, line := 8 }
      ] }
  let fn : IR.Function :=
    { name := "vec_add"
      ret := .void
      params := [
        { ty := ptrF32, name := "a" },
        { ty := ptrF32, name := "b" },
        { ty := ptrF32, name := "out" },
        { ty := i32, name := "tid" }
      ]
      blocks := #[entry] }
  let kinfo : KernelInfo :=
    { name := "vec_add"
      args := [
        { index := 0, kind := .buffer, location := some 0, addressSpace := some 1 },
        { index := 1, kind := .buffer, location := some 1, addressSpace := some 1 },
        { index := 2, kind := .buffer, location := some 2, addressSpace := some 1 },
        { index := 3, kind := .builtin, builtin := some "air.thread_position_in_grid" }
      ]
      maxWorkGroupSize := some 256 }
  { functions := [fn], kernels := [kinfo] }

private def mkSafeLoopModule (stepDelta : Int) : IR.Module :=
  let f32 := Ty.float .float
  let ptrF32 := Ty.ptr f32 1
  let i32 := Ty.int 32
  let pre : Block :=
    { label := "entry"
      instrs := #[
        { res := some "baseIdx", ty := i32, op := .bin .mul (.local "tid" i32) (.int i32 4), line := 1 },
        { res := none, ty := .void, op := .br "loop", line := 2 }
      ] }
  let loopBlk : Block :=
    { label := "loop"
      instrs := #[
        { res := some "i", ty := i32, op := .phi [(.int i32 0, "entry"), (.local "inext" i32, "loop")], line := 3 },
        { res := some "idx", ty := i32, op := .bin .add (.local "baseIdx" i32) (.local "i" i32), line := 4 },
        { res := some "pi", ty := ptrF32, op := .gep f32 (.local "inp" ptrF32) [.local "idx" i32], line := 5 },
        { res := some "v", ty := f32, op := .load f32 (.local "pi" ptrF32) (some 4), line := 6 },
        { res := some "po", ty := ptrF32, op := .gep f32 (.local "out" ptrF32) [.local "idx" i32], line := 7 },
        { res := none, ty := .void, op := .store (.local "v" f32) (.local "po" ptrF32) (some 4), line := 8 },
        { res := some "inext", ty := i32, op := .bin .add (.local "i" i32) (.int i32 stepDelta), line := 9 },
        { res := some "cmp", ty := .int 1, op := .icmp .ult (.local "inext" i32) (.int i32 4), line := 10 },
        { res := none, ty := .void, op := .condbr (.local "cmp" (.int 1)) "loop" "exit", line := 11 }
      ] }
  let exitBlk : Block :=
    { label := "exit"
      instrs := #[{ res := none, ty := .void, op := .ret none, line := 12 }] }
  let fn : IR.Function :=
    { name := "copy4"
      ret := .void
      params := [
        { ty := ptrF32, name := "inp" },
        { ty := ptrF32, name := "out" },
        { ty := i32, name := "tid" }
      ]
      blocks := #[pre, loopBlk, exitBlk] }
  let kinfo : KernelInfo :=
    { name := "copy4"
      args := [
        { index := 0, kind := .buffer, location := some 0, addressSpace := some 1 },
        { index := 1, kind := .buffer, location := some 1, addressSpace := some 1 },
        { index := 2, kind := .builtin, builtin := some "air.thread_position_in_grid" }
      ] }
  { functions := [fn], kernels := [kinfo] }

private def mkRacyWriteModule : IR.Module :=
  let f32 := Ty.float .float
  let ptrF32 := Ty.ptr f32 1
  let i32 := Ty.int 32
  let entry : Block :=
    { label := "entry"
      instrs := #[
        { res := some "po", ty := ptrF32, op := .gep f32 (.local "out" ptrF32) [.int i32 0], line := 1 },
        { res := none, ty := .void, op := .store (.float f32 0) (.local "po" ptrF32) (some 4), line := 2 },
        { res := none, ty := .void, op := .ret none, line := 3 }
      ] }
  let fn : IR.Function :=
    { name := "racy_store"
      ret := .void
      params := [{ ty := ptrF32, name := "out" }, { ty := i32, name := "tid" }]
      blocks := #[entry] }
  let kinfo : KernelInfo :=
    { name := "racy_store"
      args := [
        { index := 0, kind := .buffer, location := some 0, addressSpace := some 1 },
        { index := 1, kind := .builtin, builtin := some "air.thread_position_in_grid" }
      ] }
  { functions := [fn], kernels := [kinfo] }

private def mkDeclOnlyModule : IR.Module :=
  { functions := [{ name := "ext_k", ret := .void, params := [], blocks := #[] }] }

private def testPart4 (_ : Unit) : Bool :=
  let safeCert : UniversalSafetyCert :=
    { kernel := "vec_add"
      gridDim := 1024
      maxIter := 4
      accesses := [{ bufSlot := 0, base := 0, strideTid := 16, strideIter := 4, elemBytes := 4, bufBytes := 16384, isWrite := true }]
      diffBounds := [{ guardCs := #[{ lhs := 0, rhs := 1, bound := 0 }], addrVar := 0, boundVar := 1, cycle := [0, 1] }]
      writes := [{ alloc := 0, base := 0, strideTid := 16, spanBytes := 16, isWrite := true }]
      loops := [{ loopName := "L0", dir := .ascending, initBound := 0, stepDelta := 1, exitBound := 4, bitWidth := 32 }] }
  let badOobCert := { safeCert with accesses := [{ bufSlot := 0, base := 0, strideTid := 16, strideIter := 4, elemBytes := 4, bufBytes := 16380, isWrite := true }] }
  let badDrfCert := { safeCert with writes := [{ alloc := 0, base := 0, strideTid := 8, spanBytes := 16, isWrite := true }] }
  let badLoopCert := { safeCert with loops := [{ loopName := "L0", dir := .ascending, initBound := 0, stepDelta := 0, exitBound := 4, bitWidth := 32 }] }
  let jsonRtOk := match UniversalSafetyCert.ofJson? safeCert.toJson with
    | .ok c => c == safeCert
    | .error _ => false
  let vecMod := mkSafeVecAddModule
  let rVecSafe := analyzeModuleUniversalSafety vecMod "vec_add" 1024 [(0, 4096), (1, 4096), (2, 4096)]
  let rVecOob := analyzeModuleUniversalSafety vecMod "vec_add" 1024 [(0, 4096), (1, 4096), (2, 4092)]
  let loopSafeMod := mkSafeLoopModule 1
  let rLoopSafe := analyzeModuleUniversalSafety loopSafeMod "copy4" 64 [(0, 1024), (1, 1024)]
  let rLoopOob := analyzeModuleUniversalSafety loopSafeMod "copy4" 64 [(0, 1024), (1, 1020)]
  let loopInfMod := mkSafeLoopModule 0
  let rLoopInf := analyzeModuleUniversalSafety loopInfMod "copy4" 64 [(0, 1024), (1, 1024)]
  let racyMod := mkRacyWriteModule
  let rRacy := analyzeModuleUniversalSafety racyMod "racy_store" 64 [(0, 256)]
  let declMod := mkDeclOnlyModule
  let rDecl := analyzeModuleUniversalSafety declMod "ext_k" 64 []
  let repJsonOk := !rVecSafe.toJson.compress.isEmpty
  checkUniversalSafetyB safeCert &&
  !checkUniversalSafetyB badOobCert &&
  !checkUniversalSafetyB badDrfCert &&
  !checkUniversalSafetyB badLoopCert &&
  jsonRtOk &&
  rVecSafe.safe && rVecSafe.oobProved && rVecSafe.drfProved && rVecSafe.terminationProved && rVecSafe.acyclicCfg &&
  !rVecOob.safe && !rVecOob.oobProved &&
  rLoopSafe.safe && rLoopSafe.oobProved && rLoopSafe.drfProved && rLoopSafe.terminationProved &&
    !rLoopSafe.acyclicCfg && (rLoopSafe.loopCount == 1) && (rLoopSafe.maxIter == 4) &&
  !rLoopOob.safe && !rLoopOob.oobProved &&
  !rLoopInf.safe && !rLoopInf.terminationProved &&
  !rRacy.safe && !rRacy.drfProved &&
  !rDecl.safe &&
  repJsonOk

def check (_ : Unit) : Bool := testPart1 () && testPart2 () && testPart3 () && testPart4 ()
end SUniversalSafety

def checkUniversalSafety (_ : Unit) : Bool := SUniversalSafety.check ()

-- ============================================================================
-- 4. Verified Rewrites (`test_verified_rewrites.py`)
-- ============================================================================
namespace SVerifiedRewrites
open AIRLean.IR
open AIRLean.Prove
open AIRLean.Prove.RedundantBarrier
open AIRLean.Prove.VerifiedRewrites
open AIRLean.Sem.Group (Loc)

private def tgE1Disjoint : IntervalFp :=
  #[ { reads := [], writes := [{ space := 3, alloc := 0, off := 0 }] }
   , { reads := [], writes := [{ space := 3, alloc := 0, off := 4 }] } ]

private def tgE2Disjoint : IntervalFp :=
  #[ { reads := [{ space := 3, alloc := 0, off := 0 }], writes := [] }
   , { reads := [{ space := 3, alloc := 0, off := 4 }], writes := [] } ]

private def tgE2Hazard : IntervalFp :=
  #[ { reads := [{ space := 3, alloc := 0, off := 4 }], writes := [] }
   , { reads := [{ space := 3, alloc := 0, off := 0 }], writes := [] } ]

private def sampleLoopSteps : List (OptBvExpr × OptBvExpr) :=
  [ (.const 32 3, .const 32 1)
  , (.const 32 5, .const 32 2)
  , (.const 32 7, .const 32 3)
  , (.const 32 11, .const 32 4)
  , (.const 32 13, .const 32 5)
  , (.const 32 17, .const 32 6)
  , (.const 32 19, .const 32 7) ]

private def reduceElems : List OptBvExpr :=
  [.var "x0" 32, .var "x1" 32, .var "x2" 32, .var "x3" 32, .var "x4" 32]

private def sMulSrc : OptStmt := .bvAssign "idx" 32 (.mul 32 (.var "tid" 32) (.const 32 8))
private def sMulDst : OptStmt := .bvAssign "idx" 32 (.shl 32 (.var "tid" 32) 3)
private def sDiv2Src : OptStmt := .bvAssign "tile" 32 (.udiv 32 (.var "idx" 32) (.const 32 16))
private def sDiv2Dst : OptStmt := .bvAssign "tile" 32 (.lshr 32 (.var "idx" 32) 4)
private def sRem2Src : OptStmt := .bvAssign "lane" 32 (.urem 32 (.var "idx" 32) (.const 32 16))
private def sRem2Dst : OptStmt := .bvAssign "lane" 32 (.band 32 (.var "idx" 32) (.const 32 15))
private def sFastDivSrc : OptStmt := .bvAssign "q3" 32 (.udiv 32 (.var "idx" 32) (.const 32 3))
private def sFastDivDst : OptStmt :=
  .bvAssign "q3" 32
    (.trunc 64 32 (.lshr 64 (.mul 64 (.zext 32 64 (.var "idx" 32)) (.const 64 0xaaaaaaab)) 33))
private def sDead1 : OptStmt := .store (.base 0 0) (.var "q3" 32)
private def sOtherStore : OptStmt := .store (.base 0 4) (.var "lane" 32)
private def sOtherLoad : OptStmt := .load "tmp" (.base 1 0)
private def sLive2 : OptStmt := .store (.base 0 0) (.add 32 (.var "q3" 32) (.const 32 1))
private def sRedSeq : OptStmt := .reduceAssign "sum" .bvAdd (.const 32 0) reduceElems .seq
private def sRedTree : OptStmt := .reduceAssign "sum" .bvAdd (.const 32 0) reduceElems .tree
private def sRedShuf : OptStmt := .reduceAssign "sum" .bvAdd (.const 32 0) reduceElems .simdShuffle
private def sBarSrc : OptStmt := .barrierRegion tgE1Disjoint true tgE2Disjoint
private def sBarDst : OptStmt := .barrierRegion tgE1Disjoint false tgE2Disjoint
private def sLoopSrc : OptStmt := .affineLoop "acc" (.const 32 1) sampleLoopSteps 1
private def sLoopDst : OptStmt := .affineLoop "acc" (.const 32 1) sampleLoopSteps 4

private def p0 : OptStmt := .block [sMulSrc, sDiv2Src, sRem2Src, sFastDivSrc, sDead1, sOtherStore, sOtherLoad, sLive2, sRedSeq, sBarSrc, sLoopSrc]
private def p1 : OptStmt := .block [sMulDst, sDiv2Src, sRem2Src, sFastDivSrc, sDead1, sOtherStore, sOtherLoad, sLive2, sRedSeq, sBarSrc, sLoopSrc]
private def p2 : OptStmt := .block [sMulDst, sDiv2Dst, sRem2Src, sFastDivSrc, sDead1, sOtherStore, sOtherLoad, sLive2, sRedSeq, sBarSrc, sLoopSrc]
private def p3 : OptStmt := .block [sMulDst, sDiv2Dst, sRem2Dst, sFastDivSrc, sDead1, sOtherStore, sOtherLoad, sLive2, sRedSeq, sBarSrc, sLoopSrc]
private def p4 : OptStmt := .block [sMulDst, sDiv2Dst, sRem2Dst, sFastDivDst, sDead1, sOtherStore, sOtherLoad, sLive2, sRedSeq, sBarSrc, sLoopSrc]
private def p5 : OptStmt := .block [sMulDst, sDiv2Dst, sRem2Dst, sFastDivDst, sOtherStore, sOtherLoad, sLive2, sRedSeq, sBarSrc, sLoopSrc]
private def p6 : OptStmt := .block [sMulDst, sDiv2Dst, sRem2Dst, sFastDivDst, sOtherStore, sOtherLoad, sLive2, sRedTree, sBarSrc, sLoopSrc]
private def p7 : OptStmt := .block [sMulDst, sDiv2Dst, sRem2Dst, sFastDivDst, sOtherStore, sOtherLoad, sLive2, sRedShuf, sBarSrc, sLoopSrc]
private def p8 : OptStmt := .block [sMulDst, sDiv2Dst, sRem2Dst, sFastDivDst, sOtherStore, sOtherLoad, sLive2, sRedShuf, sBarDst, sLoopSrc]
private def p9 : OptStmt := .block [sMulDst, sDiv2Dst, sRem2Dst, sFastDivDst, sOtherStore, sOtherLoad, sLive2, sRedShuf, sBarDst, sLoopDst]

private def exactChainCert : RewriteCert :=
  { fpBounds := []
    src := p0
    dst := p9
    steps :=
      [ { rule := .mulPow2ToShl, witness := .shiftPow2 3, src := p0, dst := p1 }
      , { rule := .udivPow2ToLshr, witness := .shiftPow2 4, src := p1, dst := p2 }
      , { rule := .uremPow2ToAnd, witness := .shiftPow2 4, src := p2, dst := p3 }
      , { rule := .fastDivmod32, witness := .fastDiv32 3 0xaaaaaaab 1, src := p3, dst := p4 }
      , { rule := .deadStoreElim, witness := .none, src := p4, dst := p5 }
      , { rule := .treeReductionReassoc, witness := .none, src := p5, dst := p6 }
      , { rule := .treeReductionReassoc, witness := .none, src := p6, dst := p7 }
      , { rule := .redundantBarrierElim, witness := .none, src := p7, dst := p8 }
      , { rule := .loopUnrollK, witness := .unrollFactor 4, src := p8, dst := p9 } ] }

private def fpBoundsSample : FpVarBounds :=
  [ ("a", Dy.ofInt (-2), Dy.ofInt 2)
  , ("b", Dy.ofInt (-2), Dy.ofInt 2)
  , ("c", Dy.ofInt (-4), Dy.ofInt 4) ]

private def sFma32Src : OptStmt :=
  .fpAssign "y32" (.fadd .float false (.fmul .float false (.fvar "a") (.fvar "b")) (.fvar "c"))
private def sFma32Dst : OptStmt :=
  .fpAssign "y32" (.ffma .float false (.fvar "a") (.fvar "b") (.fvar "c"))
private def sFmaBfSrc : OptStmt :=
  .fpAssign "ybf" (.fadd .bfloat true (.fmul .bfloat true (.fvar "a") (.fvar "b")) (.fvar "c"))
private def sFmaBfDst : OptStmt :=
  .fpAssign "ybf" (.ffma .bfloat true (.fvar "a") (.fvar "b") (.fvar "c"))

private def eps32 : Dy := Dy.pow2 (-18)
private def epsBf : Dy := Dy.pow2 (-3)
private def f0 : OptStmt := .block [sMulSrc, sFma32Src, sFmaBfSrc]
private def f1 : OptStmt := .block [sMulDst, sFma32Src, sFmaBfSrc]
private def f2 : OptStmt := .block [sMulDst, sFma32Dst, sFmaBfSrc]
private def f3 : OptStmt := .block [sMulDst, sFma32Dst, sFmaBfDst]

private def fmaChainCert : RewriteCert :=
  { fpBounds := fpBoundsSample
    src := f0
    dst := f3
    steps :=
      [ { rule := .mulPow2ToShl, witness := .shiftPow2 3, src := f0, dst := f1 }
      , { rule := .fmaContraction, witness := .fmaEps eps32, src := f1, dst := f2 }
      , { rule := .fmaContraction, witness := .fmaEps epsBf, src := f2, dst := f3 } ] }

private def badWrongShift : RewriteStep :=
  { rule := .mulPow2ToShl, witness := .shiftPow2 4
    src := .bvAssign "x" 32 (.mul 32 (.var "tid" 32) (.const 32 8))
    dst := .bvAssign "x" 32 (.shl 32 (.var "tid" 32) 4) }

private def badNonPow2 : RewriteStep :=
  { rule := .mulPow2ToShl, witness := .shiftPow2 2
    src := .bvAssign "x" 32 (.mul 32 (.var "tid" 32) (.const 32 6))
    dst := .bvAssign "x" 32 (.shl 32 (.var "tid" 32) 2) }

private def badShiftGeWidth : RewriteStep :=
  { rule := .udivPow2ToLshr, witness := .shiftPow2 32
    src := .bvAssign "x" 32 (.udiv 32 (.var "tid" 32) (.const 32 (2 ^ 32)))
    dst := .bvAssign "x" 32 (.lshr 32 (.var "tid" 32) 32) }

private def badRemMask : RewriteStep :=
  { rule := .uremPow2ToAnd, witness := .shiftPow2 4
    src := .bvAssign "x" 32 (.urem 32 (.var "tid" 32) (.const 32 16))
    dst := .bvAssign "x" 32 (.band 32 (.var "tid" 32) (.const 32 16)) }

private def badFastDivMagic : RewriteStep :=
  { rule := .fastDivmod32, witness := .fastDiv32 3 0xaaaaaaaa 1
    src := .bvAssign "q" 32 (.udiv 32 (.var "tid" 32) (.const 32 3))
    dst := .bvAssign "q" 32
      (.trunc 64 32 (.lshr 64 (.mul 64 (.zext 32 64 (.var "tid" 32)) (.const 64 0xaaaaaaaa)) 33)) }

private def badFmaZeroEps : RewriteStep :=
  { rule := .fmaContraction, witness := .fmaEps Dy.zero, src := sFma32Src, dst := sFma32Dst }

private def badNonAssocReduce : RewriteStep :=
  { rule := .treeReductionReassoc, witness := .none
    src := .reduceAssign "diff" .bvSub (.const 32 10) reduceElems .seq
    dst := .reduceAssign "diff" .bvSub (.const 32 10) reduceElems .tree }

private def badBarrierHazard : RewriteStep :=
  { rule := .redundantBarrierElim, witness := .none
    src := .barrierRegion tgE1Disjoint true tgE2Hazard
    dst := .barrierRegion tgE1Disjoint false tgE2Hazard }

private def badDseAliasingStore : RewriteStep :=
  { rule := .deadStoreElim, witness := .none
    src := .block [sDead1, .store (.dynamic 0 "tid") (.const 32 99), sLive2]
    dst := .block [.store (.dynamic 0 "tid") (.const 32 99), sLive2] }

private def badDseInterveningLoad : RewriteStep :=
  { rule := .deadStoreElim, witness := .none
    src := .block [sDead1, .load "r" (.base 0 0), sLive2]
    dst := .block [.load "r" (.base 0 0), sLive2] }

private def badDseInterveningBarrier : RewriteStep :=
  { rule := .deadStoreElim, witness := .none
    src := .block [sDead1, sBarSrc, sLive2]
    dst := .block [sBarSrc, sLive2] }

private def badLoopUnrollZero : RewriteStep :=
  { rule := .loopUnrollK, witness := .unrollFactor 0
    src := sLoopSrc
    dst := .affineLoop "acc" (.const 32 1) sampleLoopSteps 0 }

private def badBrokenChainCert : RewriteCert :=
  { fpBounds := [], src := p0, dst := p2
    steps :=
      [ { rule := .mulPow2ToShl, witness := .shiftPow2 3, src := p0, dst := p1 }
      , { rule := .uremPow2ToAnd, witness := .shiftPow2 4, src := p2, dst := p3 } ] }

private def checkJsonRoundtrip (c : RewriteCert) : Bool :=
  match Lean.Json.parse (RewriteCert.toJson c).compress with
  | .error _ => false
  | .ok j =>
    match RewriteCert.ofJson? j with
    | .error _ => false
    | .ok c' => c == c' && checkRewriteCertB c'

def check (_ : Unit) : Bool :=
  let okExact := checkRewriteCertB exactChainCert
  let okExactZeroErr := totalErrorBound exactChainCert == Dy.zero
  let okFma := checkRewriteCertB fmaChainCert
  let okFmaErr := (totalErrorBound fmaChainCert).toRat == (eps32.add epsBf).toRat
  let okJson1 := checkJsonRoundtrip exactChainCert
  let okJson2 := checkJsonRoundtrip fmaChainCert
  let negs : List Bool :=
    [ checkRewriteStepB [] badWrongShift
    , checkRewriteStepB [] badNonPow2
    , checkRewriteStepB [] badShiftGeWidth
    , checkRewriteStepB [] badRemMask
    , checkRewriteStepB [] badFastDivMagic
    , checkRewriteStepB fpBoundsSample badFmaZeroEps
    , checkRewriteStepB [] badNonAssocReduce
    , checkRewriteStepB [] badBarrierHazard
    , checkRewriteStepB [] badDseAliasingStore
    , checkRewriteStepB [] badDseInterveningLoad
    , checkRewriteStepB [] badDseInterveningBarrier
    , checkRewriteStepB [] badLoopUnrollZero
    , checkRewriteCertB badBrokenChainCert ]
  let allNegRejected := negs.all (fun b => !b)
  okExact && okExactZeroErr && okFma && okFmaErr && okJson1 && okJson2 && allNegRejected
end SVerifiedRewrites

def checkVerifiedRewrites (_ : Unit) : Bool := SVerifiedRewrites.check ()

-- ============================================================================
-- 5. ReportLint & DiffCheck (`Verdict/ReportLint.lean`, `Verdict/DiffCheck.lean`)
-- ============================================================================
namespace SReportLintDiff
open Lean (Json)
open AIRLean.Verdict.ReportLint
open AIRLean.Verdict.DiffCheck

private def sha64a : String := String.ofList (List.replicate 64 'a')
private def sha64b : String := String.ofList (List.replicate 64 'b')

private def checkReportLint (_ : Unit) : Bool :=
  let findingsDoc : Json := Json.mkObj [
    ("schema", .str "airlean-findings"),
    ("schema_version", .num 1),
    ("exit_code", .num 1),
    ("coverage", Json.mkObj [("launches", .num 4), ("full", .num 3)]),
    ("findings", .arr #[
      Json.mkObj [("tier", .str "definite"), ("kind", .str "oob"), ("kernel", .str "k_add"), ("group", .num 1)],
      Json.mkObj [("tier", .str "suspect"), ("kind", .str "race"), ("kernel", .str "k_red"), ("group", .num 2)]
    ])
  ]
  let gtOk := match extractGroundTruth findingsDoc with
    | .ok gt =>
      gt.confirmed == 0 && gt.definite == 1 && gt.suspect == 1 &&
      gt.launches == 4 && gt.full == 3 && gt.exitCode == 1 &&
      !gt.hasUntestedHardware
    | .error _ => false
  -- Clean report passes with zero lint errors; fenced code block containing fake A-BOGUS is ignored
  let cleanReport :=
    "Summary: 0 CONFIRMED, 1 DEFINITE, 1 SUSPECT. Coverage: 3/4 launches. Exit code 1. Relies on A-LLVM14.\n```text\nA-FAKE-CODE-BLOCK\n```\n"
  let cleanOk := match checkReport cleanReport findingsDoc with
    | .ok errs => errs.isEmpty
    | .error _ => false
  -- Unknown assumption ID outside fenced block is caught
  let badAssumpOk := match checkReport "Relies on A-NOT-A-REAL-ASSUMPTION." findingsDoc with
    | .ok errs => errs.any (·.code == "unknown-assumption-id")
    | .error _ => false
  -- Tier count mismatch caught
  let badTierOk := match checkReport "Summary: 5 CONFIRMED, 0 DEFINITE." findingsDoc with
    | .ok errs => errs.any (·.code == "tier-count-mismatch")
    | .error _ => false
  -- Untested hardware caveat missing caught
  let untestedDoc : Json := Json.mkObj [
    ("schema", .str "airlean-findings"),
    ("schema_version", .num 1),
    ("untested_hardware", .bool true),
    ("findings", .arr #[])
  ]
  let untestedCaught := match checkReport "Clean run, no issues." untestedDoc with
    | .ok errs => errs.any (·.code == "missing-untested-hardware-caveat")
    | .error _ => false

  -- Opt receipt verifier: valid [OK], valid [FAIL], and invalid/tampered rejections
  let okReceipt : Json := Json.mkObj [
    ("schema", .str "airlean-verify-opt"),
    ("schema_version", .num 1),
    ("verdict", .str "accept"),
    ("accepted", .bool true),
    ("exit_code", .num 0),
    ("tainted", .bool false),
    ("assurance_badge", .str "[OK]"),
    ("disclosed_gaps", .arr #[]),
    ("assumptions", .arr #[.str "A-LLVM14", .str "A-MEM", .str "A-IEEE754"]),
    ("baseline_sha256", .str sha64a),
    ("candidate_sha256", .str sha64b),
    ("spec_sha256", .str sha64a)
  ]
  let failReceipt : Json := Json.mkObj [
    ("schema", .str "airlean-verify-opt"),
    ("schema_version", .num 1),
    ("verdict", .str "reject"),
    ("accepted", .bool false),
    ("exit_code", .num 1),
    ("tainted", .bool false),
    ("assurance_badge", .str "[FAIL]"),
    ("disclosed_gaps", .arr #[]),
    ("assumptions", .arr #[.str "A-LLVM14"])
  ]
  let badTaintedOk : Json := Json.mkObj [
    ("schema", .str "airlean-verify-opt"),
    ("schema_version", .num 1),
    ("verdict", .str "accept"),
    ("accepted", .bool true),
    ("exit_code", .num 0),
    ("tainted", .bool true),
    ("assurance_badge", .str "[OK]"),
    ("disclosed_gaps", .arr #[.str "skip-prove"]),
    ("assumptions", .arr #[.str "A-LLVM14"])
  ]
  let badAssumpReceipt : Json := Json.mkObj [
    ("schema", .str "airlean-verify-opt"),
    ("schema_version", .num 1),
    ("verdict", .str "accept"),
    ("accepted", .bool true),
    ("exit_code", .num 0),
    ("tainted", .bool false),
    ("assurance_badge", .str "[OK]"),
    ("disclosed_gaps", .arr #[]),
    ("assumptions", .arr #[.str "A-BOGUS-ID"])
  ]
  let badSpecMismatch : Json := Json.mkObj [
    ("schema", .str "airlean-verify-opt"),
    ("schema_version", .num 1),
    ("verdict", .str "accept"),
    ("accepted", .bool true),
    ("exit_code", .num 0),
    ("tainted", .bool false),
    ("assurance_badge", .str "[OK]"),
    ("disclosed_gaps", .arr #[]),
    ("assumptions", .arr #[.str "A-LLVM14"]),
    ("spec_sha256", .str sha64a),
    ("expected_spec_sha256", .str sha64b)
  ]
  let badDigestReceipt : Json := Json.mkObj [
    ("schema", .str "airlean-verify-opt"),
    ("schema_version", .num 1),
    ("verdict", .str "accept"),
    ("accepted", .bool true),
    ("exit_code", .num 0),
    ("tainted", .bool false),
    ("assurance_badge", .str "[OK]"),
    ("disclosed_gaps", .arr #[]),
    ("assumptions", .arr #[.str "A-LLVM14"]),
    ("baseline_sha256", .str "not-a-sha256")
  ]
  let recOk :=
    (verifyOptReceipt okReceipt).isOk &&
    (verifyOptReceipt failReceipt).isOk &&
    !(verifyOptReceipt badTaintedOk).isOk &&
    !(verifyOptReceipt badAssumpReceipt).isOk &&
    !(verifyOptReceipt badSpecMismatch).isOk &&
    !(verifyOptReceipt badDigestReceipt).isOk

  gtOk && cleanOk && badAssumpOk && badTierOk && untestedCaught && recOk

private def checkDiffCheck (_ : Unit) : Bool :=
  let fSuspect : FindingEntry :=
    { fingerprint := "fp1", tier := .suspect, kind := "race", kernel := "k1", line := 10 }
  let fDefinite : FindingEntry :=
    { fingerprint := "fp1", tier := .definite, kind := "race", kernel := "k1", line := 10 }
  let fAddedConf : FindingEntry :=
    { fingerprint := "fp2", tier := .confirmed, kind := "oob", kernel := "k2", line := 20 }
  let fSuppressed : FindingEntry :=
    { fingerprint := "fp3", tier := .confirmed, kind := "oob", kernel := "k3", line := 30, suppressed := "known issue" }
  let covFull : CoverageSummary := { launches := 10, full := 10 }
  let covDrop : CoverageSummary := { launches := 10, full := 8 }

  let baseDoc : FindingsDoc := { findings := [fSuspect], coverage := covFull }
  -- 1. Identical docs: zero regressions, exit 0
  let dSame := diffDocs baseDoc baseDoc
  let sameOk :=
    dSame.added.isEmpty && dSame.resolved.isEmpty && dSame.escalated.isEmpty &&
    dSame.demoted.isEmpty && dSame.unchanged.length == 1 && !dSame.coverageDrop &&
    decideDiffExit defaultFailOnTiers true dSame == 0
  -- 2. Added confirmed finding -> exit 1
  let dAdded := diffDocs baseDoc { findings := [fSuspect, fAddedConf], coverage := covFull }
  let addedOk :=
    dAdded.added.length == 1 && decideDiffExit defaultFailOnTiers true dAdded == 1
  -- 3. Escalated suspect -> definite -> exit 1
  let dEsc := diffDocs baseDoc { findings := [fDefinite], coverage := covFull }
  let escOk :=
    dEsc.escalated.length == 1 && decideDiffExit defaultFailOnTiers true dEsc == 1
  -- 4. User-suppressed finding ignored by default -> exit 0
  let dSup := diffDocs baseDoc { findings := [fSuspect, fSuppressed], coverage := covFull }
  let supOk :=
    dSup.added.isEmpty && decideDiffExit defaultFailOnTiers true dSup == 0
  -- 5. Coverage drop with no new findings -> exit 3 when enabled, 0 when disabled
  let dCov := diffDocs baseDoc { findings := [fSuspect], coverage := covDrop }
  let covOk :=
    dCov.coverageDrop &&
    decideDiffExit defaultFailOnTiers true dCov == 3 &&
    decideDiffExit defaultFailOnTiers false dCov == 0
  -- 6. Resolved finding -> exit 0
  let dRes := diffDocs baseDoc { findings := [], coverage := covFull }
  let resOk :=
    dRes.resolved.length == 1 && decideDiffExit defaultFailOnTiers true dRes == 0
  -- 7. JSON parse validation (good vs wrong schema)
  let goodJson : Json := Json.mkObj [
    ("schema", .str "airlean-findings"),
    ("schema_version", .num 1),
    ("findings", .arr #[Json.mkObj [("tier", .str "confirmed"), ("kind", .str "oob"), ("kernel", .str "k1")]]),
    ("coverage", Json.mkObj [("launches", .num 2), ("full", .num 2)])
  ]
  let badSchemaJson : Json := Json.mkObj [("schema", .str "wrong-schema")]
  let jsonOk := (FindingsDoc.ofJson goodJson).isOk && !(FindingsDoc.ofJson badSchemaJson).isOk

  sameOk && addedOk && escOk && supOk && covOk && resOk && jsonOk

def check (_ : Unit) : Bool := checkReportLint () && checkDiffCheck ()
end SReportLintDiff

def checkReportLintDiff (_ : Unit) : Bool := SReportLintDiff.check ()

-- ============================================================================
-- 6. OptGate (`Verdict/OptGate.lean`)
-- ============================================================================
namespace SOptGate
open Lean (Json)
open AIRLean.Verdict.OptGate

private def cleanBaseReq : OptGateReq :=
  { compileOk := true
    strongSafety := 0
    suspectSafety := 0
    diffMismatch := false
    equivStatus := .proved
    equivTier := .bitExact
    precisionLeads := 0
    strict := true }

def check (_ : Unit) : Bool :=
  -- 1. Clean strict bit-exact proved -> accept, [OK], exit 0, untainted
  let rClean := decide cleanBaseReq
  let cleanOk :=
    rClean.verdict == .accept && rClean.verdict.exitCode == 0 &&
    rClean.badge == .ok && !rClean.tainted && rClean.reasons.isEmpty &&
    rClean.disclosedGaps.isEmpty

  -- 2. Hard rejections: compile fail, safety bug, diff mismatch, equiv refuted, spec digest mismatch
  let rComp := decide { cleanBaseReq with compileOk := false }
  let rSafe := decide { cleanBaseReq with strongSafety := 1 }
  let rDiff := decide { cleanBaseReq with diffMismatch := true }
  let rRef := decide { cleanBaseReq with equivStatus := .refuted }
  let rSpec := decide { cleanBaseReq with specSha256Mismatch := true }
  let hardRejOk :=
    rComp.verdict == .reject && rComp.badge == .fail && rComp.reasons.contains .compileFailed &&
    rSafe.verdict == .reject && rSafe.reasons.contains .safetyBug &&
    rDiff.verdict == .reject && rDiff.reasons.contains .diffMismatch &&
    rRef.verdict == .reject && rRef.reasons.contains .equivRefuted &&
    rSpec.verdict == .reject && rSpec.reasons.contains .specDigestMismatch

  -- 3. Equivalence tier gating: idealReal rejected unless allowIdealReal = true (then [SCOPED])
  let rIdealRej := decide { cleanBaseReq with equivTier := .idealReal, allowIdealReal := false }
  let rIdealOk := decide { cleanBaseReq with equivTier := .idealReal, allowIdealReal := true }
  let tierOk :=
    rIdealRej.verdict == .reject && rIdealRej.reasons.contains .equivTierDisallowed &&
    rIdealOk.verdict == .accept && rIdealOk.badge == .scoped &&
    rIdealOk.assumptions.contains "A-IDEAL-REAL" &&
    rIdealOk.disclosedGaps.contains "equiv-tier:ideal-real"

  -- 4. Strict vs fast mode on unproved equivalence
  let rStrictUnp := decide { cleanBaseReq with equivStatus := .unknown, strict := true }
  let rFastUnp := decide { cleanBaseReq with equivStatus := .unknown, strict := false }
  let modeOk :=
    rStrictUnp.verdict == .reject && rStrictUnp.reasons == [.unprovedInStrictMode] &&
    rFastUnp.verdict == .unverified && rFastUnp.verdict.exitCode == 3 &&
    rFastUnp.tainted && rFastUnp.badge == .tainted

  -- 5. Precision leads / suspect safety: [WARN] by default, reject when policy flags enabled
  let rWarn := decide { cleanBaseReq with precisionLeads := 1 }
  let rPrecRej := decide { cleanBaseReq with precisionLeads := 1, rejectPrecisionRisk := true }
  let rSuspRej := decide { cleanBaseReq with suspectSafety := 1, rejectSuspect := true }
  let warnOk :=
    rWarn.verdict == .accept && rWarn.badge == .warn &&
    rPrecRej.verdict == .reject && rPrecRej.reasons.contains .precisionRisk &&
    rSuspRej.verdict == .reject && rSuspRej.reasons.contains .suspectSafety

  -- 6. JSON answerGate + answerLint
  let gateReqJson := Json.mkObj [
    ("compile_ok", .bool true),
    ("strong_safety", .num 0),
    ("equiv_status", .str "proved"),
    ("equiv_tier", .str "bit_exact"),
    ("strict", .bool true)
  ]
  let gateJsonOk := match answerGate gateReqJson with
    | .ok j =>
      match j.getObjValAs? String "verdict", j.getObjValAs? String "assurance_badge" with
      | .ok "accept", .ok "[OK]" => true
      | _, _ => false
    | .error _ => false
  let badGateJson := !(answerGate (Json.mkObj [("compile_ok", .bool true), ("equiv_status", .str "bogus")])).isOk
  let sampleLL := "define void @k_ok(float addrspace(1)* %out) {\nentry:\n  store float 0.0, float addrspace(1)* %out\n  ret void\n}\n"
  let lintJsonOk := match answerLint (Json.mkObj [("text", .str sampleLL), ("kernel", .str "k_ok")]) with
    | .ok j =>
      match j.getObjVal? "features" with
      | .ok feat =>
        match feat.getObjValAs? Bool "all_supported" with
        | .ok true => true
        | _ => false
      | .error _ => false
    | .error _ => false

  cleanOk && hardRejOk && tierOk && modeOk && warnOk && gateJsonOk && badGateJson && lintJsonOk
end SOptGate

def checkOptGate (_ : Unit) : Bool := SOptGate.check ()

-- ============================================================================
-- 7. DAG Packing & PackedDecode (`test_wave2_dag_packing.py`)
-- ============================================================================
namespace SDagPacking
open AIRLean.Prove AIRLean.Prove.PackedDecode AIRLean.Symb AIRLean.IR AIRLean.Sem

private def checkCommFloatHashCons (_ : Unit) : Bool :=
  let d : Dag := {}
  let (d, a0) := d.inputByte ⟨1, 0, 0⟩
  let (d, b0) := d.inputByte ⟨1, 0, 4⟩
  let (d, c0) := d.inputByte ⟨1, 0, 8⟩
  let (d, x) := d.zext 8 32 a0
  let (d, y) := d.zext 8 32 b0
  let (d, z) := d.zext 8 32 c0
  let (d, add1) := d.opaque (.fbin .add .float true) x y
  let (d, add2) := d.opaque (.fbin .add .float true) y x
  let (d, addH1) := d.opaque (.fbin .add .half false) x y
  let (d, addH2) := d.opaque (.fbin .add .half false) y x
  let (d, mul1) := d.opaque (.fbin .mul .float true) x y
  let (d, mul2) := d.opaque (.fbin .mul .float true) y x
  let (d, fma1) := d.opaque (.fma .float true) x y z
  let (d, fma2) := d.opaque (.fma .float true) y x z
  let (d, fmaB1) := d.opaque (.fma .bfloat true) x y z
  let (d, fmaB2) := d.opaque (.fma .bfloat true) y x z
  let (d, oeq1) := d.opaque (.fcmp .oeq .float true) x y
  let (d, oeq2) := d.opaque (.fcmp .oeq .float true) y x
  let (d, one1) := d.opaque (.fcmp .one .float true) x y
  let (d, one2) := d.opaque (.fcmp .one .float true) y x
  let (d, ueq1) := d.opaque (.fcmp .ueq .float true) x y
  let (d, ueq2) := d.opaque (.fcmp .ueq .float true) y x
  let (d, une1) := d.opaque (.fcmp .une .float true) x y
  let (d, une2) := d.opaque (.fcmp .une .float true) y x
  let (d, ord1) := d.opaque (.fcmp .ord .float true) x y
  let (d, ord2) := d.opaque (.fcmp .ord .float true) y x
  let (d, uno1) := d.opaque (.fcmp .uno .float true) x y
  let (d, uno2) := d.opaque (.fcmp .uno .float true) y x
  let commOk :=
    add1 == add2 && addH1 == addH2 && mul1 == mul2 &&
    fma1 == fma2 && fmaB1 == fmaB2 &&
    oeq1 == oeq2 && one1 == one2 && ueq1 == ueq2 &&
    une1 == une2 && ord1 == ord2 && uno1 == uno2
  let (d, sub1) := d.opaque (.fbin .sub .float true) x y
  let (d, sub2) := d.opaque (.fbin .sub .float true) y x
  let (d, div1) := d.opaque (.fbin .div .float true) x y
  let (d, div2) := d.opaque (.fbin .div .float true) y x
  let (d, mm1) := d.opaque (.fminmax true .float true) x y
  let (d, mm2) := d.opaque (.fminmax true .float true) y x
  let (d, pk1) := d.opaque (.fpick true true .float) x y
  let (d, pk2) := d.opaque (.fpick true true .float) y x
  let (d, mma1) := d.opaque (.mmaFma32 true) x y z
  let (d, mma2) := d.opaque (.mmaFma32 true) y x z
  let (d, olt1) := d.opaque (.fcmp .olt .float true) x y
  let (d, olt2) := d.opaque (.fcmp .olt .float true) y x
  let nonCommOk :=
    sub1 != sub2 && div1 != div2 && mm1 != mm2 &&
    pk1 != pk2 && mma1 != mma2 && olt1 != olt2
  commOk && nonCommOk && d.wfB

private def checkBitPackingConcat (_ : Unit) : Bool :=
  let d : Dag := {}
  let (d, b0) := d.inputByte ⟨1, 0, 0⟩
  let (d, b1) := d.inputByte ⟨1, 0, 1⟩
  let (d, b2) := d.inputByte ⟨1, 0, 2⟩
  let (d, b3) := d.inputByte ⟨1, 0, 3⟩
  let (d, lo) := d.concat 8 16 b1 b0
  let (d, hi) := d.concat 8 16 b3 b2
  let (d, zhi) := d.zext 16 32 hi
  let (d, zlo) := d.zext 16 32 lo
  let (d, shHi) := d.bin .shl 32 zhi (.imm 16)
  let (d, refCat) := d.concat 16 32 hi lo
  let (d, or1) := d.bin .or 32 shHi zlo
  let (d, or2) := d.bin .or 32 zlo shHi
  let (d, add1) := d.bin .add 32 shHi zlo
  let (d, add2) := d.bin .add 32 zlo shHi
  let sameCat := or1 == refCat && or2 == refCat && add1 == refCat && add2 == refCat
  let (d, uHiOr) := d.extract 32 16 16 or1
  let (d, uLoOr) := d.extract 32 0 16 or1
  let (d, uHiAdd) := d.extract 32 16 16 add2
  let (d, uLoAdd) := d.extract 32 0 16 add2
  let roundtrip16 := uHiOr == hi && uLoOr == lo && uHiAdd == hi && uLoAdd == lo
  let (d, loNib) := d.extract 8 0 4 b0
  let (d, hiNib) := d.extract 8 0 4 b1
  let (d, zHiNib) := d.zext 4 8 hiNib
  let (d, zLoNib) := d.zext 4 8 loNib
  let (d, shNib) := d.bin .shl 8 zHiNib (.imm 4)
  let (d, packNib) := d.bin .or 8 shNib zLoNib
  let (d, refNib) := d.concat 4 8 hiNib loNib
  let (d, extHiNib) := d.extract 8 4 4 packNib
  let (d, extLoNib) := d.extract 8 0 4 packNib
  let roundtrip4 := packNib == refNib && extHiNib == hiNib && extLoNib == loNib
  sameCat && roundtrip16 && roundtrip4 && d.wfB

private def checkBf16Promo (_ : Unit) : Bool :=
  let d : Dag := {}
  let (d, b0) := d.inputByte ⟨1, 0, 0⟩
  let (d, b1) := d.inputByte ⟨1, 0, 1⟩
  let (d, x) := d.concat 8 16 b1 b0
  let (d, zx) := d.zext 16 32 x
  let (d, bf32) := d.bin .shl 32 zx (.imm 16)
  let (d, hi16) := d.extract 32 16 16 bf32
  let (d, lo16) := d.extract 32 0 16 bf32
  let extractOk := hi16 == x && lo16 == Arg.imm 0
  let (d, m1) := d.bin .and 32 bf32 (.imm 0xFFFF0000)
  let (d, m2) := d.bin .and 32 (.imm 0xFFFF0000) bf32
  let (d, m3) := d.bin .and 32 bf32 (.imm 0xFFFF1234)
  let maskAbsorbOk := m1 == bf32 && m2 == bf32 && m3 == bf32
  let (d, mNeg) := d.bin .and 32 bf32 (.imm 0x7FFF0000)
  let nonCoverPreserved := mNeg != bf32
  extractOk && maskAbsorbOk && nonCoverPreserved && d.wfB

private def checkPackedDecode (_ : Unit) : Bool :=
  let d : Dag := { nodes := #[{ op := .var, w := 4 }] }
  let x : Arg := .node 0
  let (d, zx1) := d.zext 4 32 x
  let (d, shl1) := d.bin .shl 32 zx1 (.imm 28)
  let (d, implShift) := d.bin .ashr 32 shl1 (.imm 28)
  let (d, zx2) := d.zext 4 32 x
  let (d, xored) := d.bin .xor 32 zx2 (.imm 8)
  let (d, implXorSub) := d.bin .sub 32 xored (.imm 8)
  let (d, implSext) := d.sext 4 32 x
  let (d, badXor) := d.bin .xor 32 zx2 (.imm 7)
  let (d, implBad) := d.bin .sub 32 badXor (.imm 7)
  let eqInt4 :=
    tablesEq4 d 0 implShift implXorSub 32 &&
    tablesEq4 d 0 implShift implSext 32 &&
    matchesTable d 0 implShift 4 32 (int4SignedTable 32) &&
    matchesTable d 0 implXorSub 4 32 (int4SignedTable 32) &&
    !tablesEq4 d 0 implShift implBad 32
  let (d, otherByte) := d.inputByte ⟨1, 0, 0⟩
  let (d, other32) := d.zext 8 32 otherByte
  let (d, twoVar) := d.bin .add 32 implShift other32
  let rejectTwoVar := !SingleVarOnly d 0 4 twoVar && !tablesEq4 d 0 twoVar twoVar 32
  let (d, opqArg) := d.opaque (.fbin .add .float true) implShift implShift
  let rejectOpq := !SingleVarOnly d 0 4 opqArg && !tablesEq4 d 0 opqArg opqArg 32
  let (d, b8) := d.inputByte ⟨1, 0, 1⟩
  let b8Idx := match b8 with | .node i => i | .imm _ => 999
  let (d, z8) := d.zext 8 32 b8
  let rejectWiderVar := !SingleVarOnly d b8Idx 4 z8 && !tablesEq4 d b8Idx z8 z8 32
  let (d, shl8) := d.bin .shl 32 z8 (.imm 24)
  let (d, int8Shift) := d.bin .ashr 32 shl8 (.imm 24)
  let (d, xor8) := d.bin .xor 32 z8 (.imm 128)
  let (d, int8XorSub) := d.bin .sub 32 xor8 (.imm 128)
  let eqInt8 := tablesEq8 d b8Idx int8Shift int8XorSub 32
  let refTablesOk :=
    fp4E2M1F32Table.size == 16 &&
    fp4E2M1F32Table[0]! == 0x00000000 &&
    fp4E2M1F32Table[2]! == 0x3f800000 &&
    fp4E2M1F32Table[15]! == 0xc0c00000 &&
    fp8E4M3F32Table.size == 256 &&
    fp8E4M3F32Table[0x7f]! == PackedFloat.qnan32.toNat &&
    fp8E5M2F32Table.size == 256 &&
    fp8E5M2F32Table[0x7c]! == 0x7f800000
  eqInt4 && rejectTwoVar && rejectOpq && rejectWiderVar && eqInt8 && refTablesOk

def check (_ : Unit) : Bool :=
  checkCommFloatHashCons () && checkBitPackingConcat () && checkBf16Promo () && checkPackedDecode ()
end SDagPacking

def checkDagPacking (_ : Unit) : Bool := SDagPacking.check ()

-- ============================================================================
-- 8. AtomicCell & BenignWrite (`test_wave3_atomic_benign.py`)
-- ============================================================================
namespace SAtomicBenign
open AIRLean.Prove AIRLean.Symb AIRLean.Sem.Group

private def allOps : List AtomicRedOp :=
  [.add, .and, .or, .xor, .umin, .umax, .smin, .smax]

private def checkWidth32 (_ : Unit) : Bool := Id.run do
  let d : Dag := {}
  let (d, b0) := d.inputByte ⟨1, 0, 0⟩
  let (d, b1) := d.inputByte ⟨1, 0, 1⟩
  let (d, b2) := d.inputByte ⟨1, 0, 2⟩
  let (d, b3) := d.inputByte ⟨1, 0, 3⟩
  let (d, gByte) := d.inputByte ⟨1, 0, 4⟩
  let (d, w01) := d.concat 8 16 b1 b0
  let (d, w23) := d.concat 8 16 b3 b2
  let (d, symVal) := d.concat 16 32 w23 w01
  let (d, symGuard) := d.cmp .ult 8 gByte (.imm 128)
  let c0 : AtomicContrib := { cond := .imm 1, val := .imm 0x80000000 }
  let c1 : AtomicContrib := { cond := .imm 1, val := .imm 0x7FFFFFFF }
  let c2 : AtomicContrib := { cond := .imm 1, val := .imm 0xFFFFFFFF }
  let c3 : AtomicContrib := { cond := .imm 0, val := .imm 0x12345678 }
  let c4 : AtomicContrib := { cond := symGuard, val := symVal }
  let orig := [c0, c1, c2, c3, c4]
  let rev := orig.reverse
  let shuf := [c2, c4, c0, c3, c1]
  let mut ok := true
  for op in allOps do
    let base : Arg := .imm 0xFFFFFFFE
    let (d1, rOrig) := evalReducedCell d { width := 32, op, base, contribs := orig }
    let (d2, rRev) := evalReducedCell d1 { width := 32, op, base, contribs := rev }
    let (d3, rShuf) := evalReducedCell d2 { width := 32, op, base, contribs := shuf }
    if !d3.wfB then ok := false
    for (v3, g) in ([(0x80, 10), (0x00, 200), (0xFF, 42), (0x7F, 127)] : List (UInt8 × UInt8)) do
      let m0 : Loc → UInt8 := fun l =>
        if l == ⟨1, 0, 0⟩ then 0x05
        else if l == ⟨1, 0, 1⟩ then 0x00
        else if l == ⟨1, 0, 2⟩ then 0x00
        else if l == ⟨1, 0, 3⟩ then v3
        else if l == ⟨1, 0, 4⟩ then g
        else 0
      let V := d3.evalV m0 m0
      let vo := rOrig.val V 32
      let vr := rRev.val V 32
      let vs := rShuf.val V 32
      let vRef := foldRed op (base.val V 32) (evalContribs V 32 orig)
      if vo != vr || vo != vs || vo != vRef then ok := false
  return ok

private def checkWidth64 (_ : Unit) : Bool := Id.run do
  let d : Dag := {}
  let (d, b0) := d.inputByte ⟨1, 0, 0⟩
  let (d, b7) := d.inputByte ⟨1, 0, 7⟩
  let (d, gByte) := d.inputByte ⟨1, 0, 8⟩
  let (d, z0) := d.zext 8 64 b0
  let (d, z7) := d.zext 8 64 b7
  let (d, hi) := d.bin .shl 64 z7 (.imm 56)
  let (d, symVal) := d.bin .or 64 hi z0
  let (d, symGuard) := d.cmp .ult 8 gByte (.imm 64)
  let c0 : AtomicContrib := { cond := .imm 1, val := .imm 0x8000000000000000 }
  let c1 : AtomicContrib := { cond := .imm 1, val := .imm 0x7FFFFFFFFFFFFFFF }
  let c2 : AtomicContrib := { cond := .imm 1, val := .imm 0xFFFFFFFFFFFFFFFF }
  let c3 : AtomicContrib := { cond := .imm 0, val := .imm 0xDEADBEEFCAFEBABE }
  let c4 : AtomicContrib := { cond := symGuard, val := symVal }
  let orig := [c0, c1, c2, c3, c4]
  let rev := orig.reverse
  let shuf := [c4, c1, c3, c2, c0]
  let mut ok := true
  for op in allOps do
    let base : Arg := .imm 0xFFFFFFFFFFFFFFFB
    let (d1, rOrig) := evalReducedCell d { width := 64, op, base, contribs := orig }
    let (d2, rRev) := evalReducedCell d1 { width := 64, op, base, contribs := rev }
    let (d3, rShuf) := evalReducedCell d2 { width := 64, op, base, contribs := shuf }
    if !d3.wfB then ok := false
    for (v7, g) in ([(0x80, 1), (0x7F, 100), (0xFF, 63), (0x00, 0)] : List (UInt8 × UInt8)) do
      let m0 : Loc → UInt8 := fun l =>
        if l == ⟨1, 0, 0⟩ then 0x07
        else if l == ⟨1, 0, 7⟩ then v7
        else if l == ⟨1, 0, 8⟩ then g
        else 0
      let V := d3.evalV m0 m0
      let vo := rOrig.val V 64
      let vr := rRev.val V 64
      let vs := rShuf.val V 64
      let vRef := foldRed op (base.val V 64) (evalContribs V 64 orig)
      if vo != vr || vo != vs || vo != vRef then ok := false
  return ok

private def checkSignedUnsignedAndIdent (_ : Unit) : Bool := Id.run do
  let neg1_32 : BitVec 32 := BitVec.ofNat 32 0xFFFFFFFF
  let pos1_32 : BitVec 32 := BitVec.ofNat 32 1
  let imin_32 : BitVec 32 := BitVec.ofNat 32 0x80000000
  let imax_32 : BitVec 32 := BitVec.ofNat 32 0x7FFFFFFF
  let neg1_64 : BitVec 64 := BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF
  let pos1_64 : BitVec 64 := BitVec.ofNat 64 1
  let imin_64 : BitVec 64 := BitVec.ofNat 64 0x8000000000000000
  let imax_64 : BitVec 64 := BitVec.ofNat 64 0x7FFFFFFFFFFFFFFF
  let signOk :=
    AtomicRedOp.smin.eval neg1_32 pos1_32 == neg1_32 &&
    AtomicRedOp.umin.eval neg1_32 pos1_32 == pos1_32 &&
    AtomicRedOp.smax.eval imin_32 imax_32 == imax_32 &&
    AtomicRedOp.umax.eval imin_32 imax_32 == imin_32 &&
    AtomicRedOp.smin.eval neg1_64 pos1_64 == neg1_64 &&
    AtomicRedOp.umin.eval neg1_64 pos1_64 == pos1_64 &&
    AtomicRedOp.smax.eval imin_64 imax_64 == imax_64 &&
    AtomicRedOp.umax.eval imin_64 imax_64 == imin_64
  let mut idOk := true
  for op in allOps do
    let z0 : BitVec 0 := 0#0
    if op.eval (AtomicRedOp.ident 0 op) z0 != z0 || op.eval z0 (AtomicRedOp.ident 0 op) != z0 then
      idOk := false
    for x in [0#32, pos1_32, neg1_32, imin_32, imax_32] do
      if op.eval (AtomicRedOp.ident 32 op) x != x || op.eval x (AtomicRedOp.ident 32 op) != x then
        idOk := false
    for x in [0#64, pos1_64, neg1_64, imin_64, imax_64] do
      if op.eval (AtomicRedOp.ident 64 op) x != x || op.eval x (AtomicRedOp.ident 64 op) != x then
        idOk := false
  return signOk && idOk

private def checkBenignObl (_ : Unit) : Bool := Id.run do
  let d : Dag := {}
  let (d, g1Byte) := d.inputByte ⟨1, 0, 0⟩
  let (d, g2Byte) := d.inputByte ⟨1, 0, 1⟩
  let (d, v1) := d.inputByte ⟨1, 0, 2⟩
  let (d, v2) := d.inputByte ⟨1, 0, 3⟩
  let (d, wc1) := d.cmp .ult 8 g1Byte (.imm 1)
  let (d, wc2) := d.cmp .ult 8 g2Byte (.imm 1)
  let (d, v1Plus) := d.bin .add 8 v1 (.imm 7)
  let (d, v1PlusAgain) := d.bin .add 8 v1 (.imm 7)
  let nBefore := d.nodes.size
  let (dFast, oblFast) := benignWriteObl d wc1 wc2 v1Plus v1PlusAgain
  let fastOk := v1Plus == v1PlusAgain && oblFast == Arg.imm 1 && dFast.nodes.size == nBefore
  let (dGen, oblGen) := benignWriteObl dFast wc1 wc2 v1 v2
  let mut truthTableOk := oblGen != Arg.imm 1 && oblGen != Arg.imm 0 && dGen.wfB
  for g1 in [(0 : UInt8), 1] do
    for g2 in [(0 : UInt8), 1] do
      for (x1, x2) in ([(0x42, 0x42), (0x42, 0x43)] : List (UInt8 × UInt8)) do
        let m0 : Loc → UInt8 := fun l =>
          if l == (⟨1, 0, 0⟩ : Loc) then g1
          else if l == (⟨1, 0, 1⟩ : Loc) then g2
          else if l == (⟨1, 0, 2⟩ : Loc) then x1
          else if l == (⟨1, 0, 3⟩ : Loc) then x2
          else 0
        let V := dGen.evalV m0 m0
        let got := (oblGen.val V 1).getLsbD 0
        let expect := !((g1 == 0) && (g2 == 0)) || (x1 == x2)
        if got != expect then truthTableOk := false
  let (_, oblDiffImm) := benignWriteObl dGen (.imm 1) (.imm 1) (.imm 0xAA) (.imm 0xBB)
  let (_, oblSameMod8) := benignWriteObl dGen (.imm 1) (.imm 1) (.imm 0x1AA) (.imm 0xAA)
  let immOk := oblDiffImm == Arg.imm 0 && oblSameMod8 == Arg.imm 1
  return fastOk && truthTableOk && immOk

private def mkWriteSum (l : Loc) (wc : Arg) (val? : Option Arg) : TSum :=
  let writes := match val? with | some v => #[(l, v)] | none => #[]
  let wset := ({} : Std.HashSet Loc).insert l
  let wcond := ({} : Std.HashMap Loc Arg).insert l wc
  { endAt := .done, th := default, writes, reads := {}, wset, wcond, rcond := {},
    regions := #[], obls := #[] }

private def mkReadSum (l : Loc) (rc : Arg) : TSum :=
  let reads := ({} : Std.HashSet Loc).insert l
  let rcond := ({} : Std.HashMap Loc Arg).insert l rc
  { endAt := .done, th := default, writes := #[], reads, wset := {}, wcond := {}, rcond,
    regions := #[], obls := #[] }

private def mkRegionSum (as al : Nat) : TSum :=
  { endAt := .done, th := default, writes := #[], reads := {}, wset := {}, wcond := {},
    rcond := {}, regions := #[(as, al)], obls := #[] }

private def checkBenignRace (_ : Unit) : Bool :=
  let loc : Loc := ⟨1, 0, 4⟩
  let d : Dag := {}
  let (d, v1) := d.inputByte ⟨1, 0, 0⟩
  let (d, v2) := d.inputByte ⟨1, 0, 1⟩
  let (d, gByte) := d.inputByte ⟨1, 0, 2⟩
  let (d, g1) := d.cmp .ult 8 gByte (.imm 10)
  let (d, g2) := d.cmp .ult 8 gByte (.imm 20)
  let caseA := match (benignRaceCheck #[mkWriteSum loc (.imm 1) (some v1),
                                        mkWriteSum loc (.imm 1) (some v1)]).run d with
    | .ok (obls, _) => obls.size == 0
    | .error _ => false
  let caseB := match (benignRaceCheck #[mkWriteSum loc g1 (some v1),
                                        mkWriteSum loc g2 (some v2)]).run d with
    | .ok (obls, d') =>
      if obls.size == 1 && d'.wfB then
        let obl := obls[0]!.1
        let mEq : Loc → UInt8 := fun l =>
          if l == (⟨1, 0, 0⟩ : Loc) then 9
          else if l == (⟨1, 0, 1⟩ : Loc) then 9
          else if l == (⟨1, 0, 2⟩ : Loc) then 5
          else 0
        let mNe : Loc → UInt8 := fun l =>
          if l == (⟨1, 0, 0⟩ : Loc) then 9
          else if l == (⟨1, 0, 1⟩ : Loc) then 8
          else if l == (⟨1, 0, 2⟩ : Loc) then 5
          else 0
        let mOff : Loc → UInt8 := fun l =>
          if l == (⟨1, 0, 0⟩ : Loc) then 9
          else if l == (⟨1, 0, 1⟩ : Loc) then 8
          else if l == (⟨1, 0, 2⟩ : Loc) then 15
          else 0
        (obl.val (d'.evalV mEq mEq) 1).getLsbD 0 == true &&
        (obl.val (d'.evalV mNe mNe) 1).getLsbD 0 == false &&
        (obl.val (d'.evalV mOff mOff) 1).getLsbD 0 == true
      else false
    | .error _ => false
  let caseC := match (benignRaceCheck #[mkWriteSum loc (.imm 1) (some (.imm 1)),
                                        mkWriteSum loc (.imm 1) (some (.imm 2))]).run d with
    | .error _ => true
    | .ok _ => false
  let caseD := match (benignRaceCheck #[mkWriteSum loc (.imm 1) (some v1),
                                        mkWriteSum loc (.imm 1) none]).run d with
    | .error _ => true
    | .ok _ => false
  let caseE1 := match (benignRaceCheck #[mkWriteSum loc (.imm 1) (some v1),
                                         mkReadSum loc (.imm 1)]).run d with
    | .error _ => true
    | .ok _ => false
  let caseE2 := match (benignRaceCheck #[mkWriteSum loc g1 (some v1),
                                         mkReadSum loc g2]).run d with
    | .ok (obls, d') =>
      if obls.size == 1 && d'.wfB then
        let obl := obls[0]!.1
        let mBoth : Loc → UInt8 := fun l => if l == (⟨1, 0, 2⟩ : Loc) then 5 else 0
        let mOne : Loc → UInt8 := fun l => if l == (⟨1, 0, 2⟩ : Loc) then 15 else 0
        (obl.val (d'.evalV mBoth mBoth) 1).getLsbD 0 == false &&
        (obl.val (d'.evalV mOne mOne) 1).getLsbD 0 == true
      else false
    | .error _ => false
  let caseF := match (benignRaceCheck #[mkWriteSum loc (.imm 1) (some v1),
                                        mkRegionSum 1 0]).run d with
    | .error _ => true
    | .ok _ => false
  caseA && caseB && caseC && caseD && caseE1 && caseE2 && caseF

def check (_ : Unit) : Bool :=
  checkWidth32 () && checkWidth64 () && checkSignedUnsignedAndIdent () && checkBenignObl () && checkBenignRace ()
end SAtomicBenign

def checkAtomicBenign (_ : Unit) : Bool := SAtomicBenign.check ()

-- ============================================================================
-- 9. ReplayPrefix & AffineRun (`test_wave3_replay_affine.py`)
-- ============================================================================
namespace SReplayAffine
open Lean AIRLean.Sem AIRLean.Sem.ReplayPrefix AIRLean.Sem.RaceDet AIRLean.Sem.AffineRun AIRLean.Sem.Group

private def checkPrefixJson (_ : Unit) : Bool :=
  let pEmpty : ReplayPrefix := { targetTg := 0, witnessLine := 0, choices := [] }
  let pMixed : ReplayPrefix := {
    targetTg := 3, witnessLine := 42
    choices := [.run 0, .run 32, .fire 0, .run 1, .fire 1]
  }
  let pBuilt : ReplayPrefix := {
    targetTg := 7, witnessLine := 99
    choices := interleavePair 2 5 3 2 ++ alternatePair 0 1 3
  }
  let eqOk (r : Except String ReplayPrefix) (p : ReplayPrefix) : Bool :=
    match r with | .ok q => q == p | .error _ => false
  let rtEmpty := eqOk (ReplayPrefix.fromJson pEmpty.toJson) pEmpty
  let rtMixed := eqOk (ReplayPrefix.fromJson pMixed.toJson) pMixed
  let rtBuilt := eqOk (ReplayPrefix.fromJson pBuilt.toJson) pBuilt
  let wireStr := "{\"targetTg\":3,\"witnessLine\":42,\"choices\":[[\"run\",0],[\"run\",32],[\"fire\",0],[\"run\",1],[\"fire\",1]]}"
  let wireOk := match Json.parse wireStr with
    | .ok j => eqOk (ReplayPrefix.fromJson j) pMixed
    | .error _ => false
  let compressOk := match Json.parse pMixed.toJson.compress with
    | .ok j => eqOk (ReplayPrefix.fromJson j) pMixed
    | .error _ => false
  let badTag := match Json.parse "{\"targetTg\":0,\"witnessLine\":1,\"choices\":[[\"jump\",0]]}" with
    | .ok j => match ReplayPrefix.fromJson j with | .error _ => true | .ok _ => false
    | .error _ => false
  let badNeg := match Json.parse "{\"targetTg\":0,\"witnessLine\":1,\"choices\":[[\"run\",-1]]}" with
    | .ok j => match ReplayPrefix.fromJson j with | .error _ => true | .ok _ => false
    | .error _ => false
  let badMissing := match Json.parse "{\"targetTg\":0,\"witnessLine\":1}" with
    | .ok j => match ReplayPrefix.fromJson j with | .error _ => true | .ok _ => false
    | .error _ => false
  rtEmpty && rtMixed && rtBuilt && wireOk && compressOk && badTag && badNeg && badMissing

private def loc0 : Loc := ⟨3, 0, 0⟩
private def loc1 : Loc := ⟨3, 0, 1⟩
private def loc2 : Loc := ⟨3, 0, 2⟩
private def loc3 : Loc := ⟨3, 0, 3⟩

private def racyNext : (Nat × Nat) → Yield (Nat × Nat) (Loc → UInt8)
  | (0, 0) => .store loc0 (ByteArray.mk #[1]) 10 (0, 1)
  | (0, 1) => .store loc0 (ByteArray.mk #[2]) 11 (0, 2)
  | (1, 0) => .store loc0 (ByteArray.mk #[10]) 20 (1, 1)
  | (1, 1) => .store loc0 (ByteArray.mk #[20]) 21 (1, 2)
  | s => .done s

private def cleanNext : (Nat × Nat × UInt8) → Yield (Nat × Nat × UInt8) (Loc → UInt8)
  | (0, 0, v) => .store loc0 (ByteArray.mk #[7]) 10 (0, 1, v)
  | (0, 1, v) => .barrier 1 1 2 (0, 2, v)
  | (0, 2, _) => .load loc1 1 12 (0, 3, 0) (fun (_, _, _) bs => (0, 3, bs.get! 0))
  | (0, 3, v) => .store loc2 (ByteArray.mk #[v + 1]) 13 (0, 4, v)
  | (1, 0, v) => .store loc1 (ByteArray.mk #[9]) 20 (1, 1, v)
  | (1, 1, v) => .barrier 1 1 2 (1, 2, v)
  | (1, 2, _) => .load loc0 1 22 (1, 3, 0) (fun (_, _, _) bs => (1, 3, bs.get! 0))
  | (1, 3, v) => .store loc3 (ByteArray.mk #[v + 2]) 23 (1, 4, v)
  | s => .done s

private def checkPrefixLoop (_ : Unit) : Bool :=
  let mem0 : Loc → UInt8 := fun _ => 0
  let buildersOk :=
    interleavePair 1 0 2 2 == [Choice.run 1, .run 1, .run 0, .run 0] &&
    alternatePair 1 0 2 == [Choice.run 1, .run 0, .run 1, .run 0] &&
    alternatePair 0 1 2 == [Choice.run 0, .run 1, .run 0, .run 1]
  let racyStart := Group.start racyNext (fun t => (t, 0)) 2 0 mem0
  let rDef := match replayWithPrefix racyNext byteMem 32 racyStart ⟨0, 11, []⟩ with
    | .ok (st, true) => st.mem loc0 == 20
    | _ => false
  let rInterleave := match replayWithPrefix racyNext byteMem 32 racyStart ⟨0, 11, interleavePair 1 0 2 2⟩ with
    | .ok (st, true) => st.mem loc0 == 2
    | _ => false
  let rAlt10 := match replayWithPrefix racyNext byteMem 32 racyStart ⟨0, 11, alternatePair 1 0 2⟩ with
    | .ok (st, true) => st.mem loc0 == 2
    | _ => false
  let rAlt01 := match replayWithPrefix racyNext byteMem 32 racyStart ⟨0, 11, alternatePair 0 1 2⟩ with
    | .ok (st, true) => st.mem loc0 == 20
    | _ => false
  let cleanStart := Group.start cleanNext (fun t => (t, 0, 0)) 2 0 mem0
  let checkClean (cs : List Choice) : Bool :=
    match replayWithPrefix cleanNext byteMem 64 cleanStart ⟨0, 13, cs⟩ with
    | .ok (st, true) =>
      st.mem loc0 == 7 && st.mem loc1 == 9 && st.mem loc2 == 10 && st.mem loc3 == 9
    | _ => false
  let cleanAllMatch :=
    checkClean [] &&
    checkClean (interleavePair 1 0 1 1) &&
    checkClean (alternatePair 1 0 1)
  buildersOk && rDef && rInterleave && rAlt10 && rAlt01 && cleanAllMatch

private def recEq (a b : RaceDet.Rec) : Bool :=
  a.tg == b.tg && a.th == b.th &&
  dim3Eq a.wit.1 b.wit.1 && dim3Eq a.wit.2 b.wit.2 &&
  a.epoch == b.epoch && a.mask == b.mask &&
  a.write == b.write && a.atomic == b.atomic &&
  a.line == b.line && a.taint == b.taint &&
  a.phase == b.phase && a.snap == b.snap &&
  a.mep == b.mep && a.clk == b.clk &&
  a.off == b.off && a.size == b.size && a.scope == b.scope

private def evEq (a b : Group.Event) : Bool :=
  a.tg == b.tg && a.thread == b.thread && a.kind == b.kind &&
  a.loc == b.loc && a.read.data == b.read.data &&
  a.wrote.data == b.wrote.data && a.line == b.line

private def mkRec1 (th off : Nat) (wr at_ : Bool) (sz sc : Nat) : RaceDet.Rec :=
  { tg := 0, th, wit := (⟨0, 0, 0⟩, ⟨th, 0, 0⟩), epoch := 1, mask := 0xF,
    write := wr, atomic := at_, line := 42, taint := false, phase := 0,
    snap := 0x12345678, mep := 1, clk := 0, off, size := sz, scope := sc }

private def checkAffineCompression (_ : Unit) : Bool := Id.run do
  let mut slot512 : CompressedWordSlot := #[]
  let mut flat512 : Array RaceDet.Rec := #[]
  for th in [0:512] do
    let r := mkRec1 th 0 true false 4 2
    slot512 := pushRec slot512 r
    flat512 := flat512.push r
  let exp512 := slot512.expandSlot
  let mut match512 := slot512.size == 1 && slot512.totalRecords == 512 && exp512.size == 512
  for i in [0:512] do
    if !recEq exp512[i]! flat512[i]! then match512 := false
  let mut slotStride : CompressedWordSlot := #[]
  let mut flatStride : Array RaceDet.Rec := #[]
  for i in [0:512] do
    let r := mkRec1 (i * 2) (i * 4) true true 4 2
    slotStride := pushRec slotStride r
    flatStride := flatStride.push r
  let expStride := slotStride.expandSlot
  let mut matchStride := slotStride.size == 1 && expStride.size == 512
  for i in [0:512] do
    if !recEq expStride[i]! flatStride[i]! then matchStride := false
  let nonAffine : Array RaceDet.Rec := #[
    mkRec1 5 0 true false 4 2,
    mkRec1 3 0 true false 4 2,
    mkRec1 4 0 true false 4 2,
    mkRec1 5 0 true false 4 2,
    mkRec1 6 0 false false 4 2
  ]
  let slotNA := nonAffine.foldl pushRec #[]
  let expNA := slotNA.expandSlot
  let mut matchNA := slotNA.size == 3 && expNA.size == nonAffine.size
  for i in [0:nonAffine.size] do
    if !recEq expNA[i]! nonAffine[i]! then matchNA := false
  let mut evs : Array Group.Event := #[]
  for i in [0:512] do
    evs := evs.push {
      tg := 0, thread := some i, kind := .load, loc := ⟨1, 0, i * 4⟩,
      read := ByteArray.mk #[1, 2, 3, 4], wrote := .empty, line := 77
    }
  let cTr := compressTrace evs
  let expTr := expandTrace cTr
  let matchTr := cTr.size == 1 && expTr.size == 512 && (Array.zipWith evEq expTr evs).all id
  let bars : Array Group.Event := #[
    { tg := 0, thread := none, kind := .barrier, loc := default, read := .empty, wrote := .empty, line := 10 },
    { tg := 0, thread := none, kind := .barrier, loc := default, read := .empty, wrote := .empty, line := 10 }
  ]
  let cBars := compressTrace bars
  let expBars := expandTrace cBars
  let matchBars := cBars.size == 1 && expBars.size == 2 && (Array.zipWith evEq expBars bars).all id
  return match512 && matchStride && matchNA && matchTr && matchBars

private def mkRec2 (tg th off : Nat) (mask : UInt8) (wr at_ : Bool) (sz sc : Nat) : RaceDet.Rec :=
  { tg, th, wit := (⟨tg, 0, 0⟩, ⟨th, 0, 0⟩), epoch := 0, mask,
    write := wr, atomic := at_, line := 10, taint := false, phase := 0,
    snap := 0, mep := 0, clk := 0, off, size := sz, scope := sc }

private def mkAcc (th off : Nat) (wr at_ : Bool) (sz sc : Nat) : RaceDet.Access :=
  { th, wit := (⟨0, 0, 0⟩, ⟨th, 0, 0⟩), write := wr, atomic := at_,
    line := 20, taint := false, plain := !wr && !at_, off, size := sz, scope := sc }

private def checkPair (slot : CompressedWordSlot) (curTg : Nat) (a : RaceDet.Access)
    (mask : UInt8) (expected : Bool) : Bool :=
  let fast := slot.hasConflictWith curTg a mask
  let slow := slot.expandSlot.any (recConflicts curTg a mask)
  fast == expected && slow == expected

private def checkConflictMatrix (_ : Unit) : Bool := Id.run do
  let mut plainWr : CompressedWordSlot := #[]
  let mut plainRd : CompressedWordSlot := #[]
  let mut devAt4 : CompressedWordSlot := #[]
  let mut tgAt4 : CompressedWordSlot := #[]
  let mut thAt4 : CompressedWordSlot := #[]
  let mut lowMaskWr : CompressedWordSlot := #[]
  for th in [0:512] do
    plainWr := pushRec plainWr (mkRec2 0 th 0 0xF true false 4 2)
    plainRd := pushRec plainRd (mkRec2 0 th 0 0xF false false 4 2)
    devAt4 := pushRec devAt4 (mkRec2 0 th 0 0xF true true 4 2)
    tgAt4 := pushRec tgAt4 (mkRec2 0 th 0 0xF true true 4 1)
    thAt4 := pushRec thAt4 (mkRec2 0 th 0 0xF true true 4 0)
    lowMaskWr := pushRec lowMaskWr (mkRec2 0 th 0 0x3 true false 2 2)
  let allSingleRun :=
    plainWr.size == 1 && plainRd.size == 1 && devAt4.size == 1 &&
    tgAt4.size == 1 && thAt4.size == 1 && lowMaskWr.size == 1
  let singleTh : CompressedWordSlot := pushRec #[] (mkRec2 0 7 0 0xF true false 4 2)
  let plainOk :=
    checkPair plainWr 0 (mkAcc 0 0 false false 4 2) 0xF true &&
    checkPair plainWr 0 (mkAcc 600 0 false false 4 2) 0xF true &&
    checkPair singleTh 0 (mkAcc 7 0 true false 4 2) 0xF false &&
    checkPair singleTh 1 (mkAcc 7 0 true false 4 2) 0xF true &&
    checkPair plainRd 0 (mkAcc 5 0 false false 4 2) 0xF false &&
    checkPair plainRd 0 (mkAcc 5 0 true false 4 2) 0xF true &&
    checkPair lowMaskWr 0 (mkAcc 5 2 false false 2 2) 0xC false &&
    checkPair lowMaskWr 0 (mkAcc 5 1 false false 2 2) 0x6 true
  let atomicOk :=
    checkPair devAt4 0 (mkAcc 0 0 true true 4 2) 0xF false &&
    checkPair devAt4 1 (mkAcc 0 0 true true 4 2) 0xF false &&
    checkPair devAt4 0 (mkAcc 0 0 false false 4 2) 0xF true &&
    checkPair plainWr 0 (mkAcc 0 0 false true 4 2) 0xF true &&
    checkPair devAt4 0 (mkAcc 0 0 true true 8 2) 0xF true &&
    checkPair devAt4 1 (mkAcc 0 0 true true 8 2) 0xF true &&
    checkPair devAt4 0 (mkAcc 0 2 true true 4 2) 0xF true &&
    checkPair tgAt4 0 (mkAcc 0 0 true true 4 1) 0xF false &&
    checkPair tgAt4 1 (mkAcc 0 0 true true 4 1) 0xF true &&
    checkPair tgAt4 1 (mkAcc 0 0 true true 4 2) 0xF true &&
    checkPair thAt4 0 (mkAcc 0 0 true true 4 2) 0xF true &&
    checkPair devAt4 0 (mkAcc 0 0 true true 4 0) 0xF true
  let run2 := pushRec (pushRec #[] (mkRec2 0 0 0 0xF true true 4 2)) (mkRec2 0 1 4 0xF true true 4 2)
  let run3 := pushRec run2 (mkRec2 0 2 8 0xF true true 4 2)
  let simExclOk :=
    run2.size == 1 && run3.size == 1 &&
    checkPair run2 0 (mkAcc 0 4 true true 4 2) 0xF false &&
    checkPair run3 0 (mkAcc 0 4 true true 4 2) 0xF true
  let multiSlot := devAt4 ++ plainRd ++ tgAt4
  let multiOk :=
    multiSlot.size == 3 &&
    checkPair multiSlot 0 (mkAcc 0 0 false true 4 1) 0xF false &&
    checkPair multiSlot 1 (mkAcc 0 0 false true 4 1) 0xF true
  return allSingleRun && plainOk && atomicOk && simExclOk && multiOk

def check (_ : Unit) : Bool :=
  checkPrefixJson () && checkPrefixLoop () && checkAffineCompression () && checkConflictMatrix ()
end SReplayAffine

def checkReplayAffine (_ : Unit) : Bool := SReplayAffine.check ()

-- ============================================================================
-- 10. SegmentCensus & Spec property parsing (`test_wave3_segment_census.py`)
-- ============================================================================
namespace SSegmentCensus
open AIRLean.Prove AIRLean.Prove.SegmentCensus

def check (_ : Unit) : Bool :=
  let p0 : BoundedPtr := { alloc := 0, base := 0, extent := 16 }
  let p1 : BoundedPtr := { alloc := 0, base := 16, extent := 16 }
  let pGap : BoundedPtr := { alloc := 0, base := 24, extent := 16 }
  let pOther : BoundedPtr := { alloc := 1, base := 0, extent := 16 }
  let pEmpty : BoundedPtr := { alloc := 0, base := 8, extent := 0 }
  let pOverlap : BoundedPtr := { alloc := 0, base := 15, extent := 16 }
  let pNested : BoundedPtr := { alloc := 0, base := 4, extent := 4 }
  let ptrOk :=
    boundedPtrDisjointB p0 p1 && boundedPtrDisjointB p1 p0 &&
    boundedPtrDisjointB p0 pGap && boundedPtrDisjointB p0 pOther &&
    boundedPtrDisjointB p0 pEmpty && boundedPtrDisjointB pEmpty p0 &&
    !boundedPtrDisjointB p0 pOverlap && !boundedPtrDisjointB pOverlap p0 &&
    !boundedPtrDisjointB p0 pNested && !boundedPtrDisjointB p0 p0

  let lo : AffineDomain := { alloc := 0, base := 0, stride := 4, count := 8, elemBytes := 4 }
  let hi : AffineDomain := { alloc := 0, base := 32, stride := 4, count := 8, elemBytes := 4 }
  let diffAlloc : AffineDomain := { alloc := 1, base := 0, stride := 4, count := 8, elemBytes := 4 }
  let emptyDom : AffineDomain := { alloc := 0, base := 4, stride := 4, count := 0, elemBytes := 4 }
  let even1 : AffineDomain := { alloc := 0, base := 0, stride := 2, count := 64, elemBytes := 1 }
  let odd1 : AffineDomain := { alloc := 0, base := 1, stride := 2, count := 64, elemBytes := 1 }
  let bank0 : AffineDomain := { alloc := 0, base := 0, stride := 8, count := 32, elemBytes := 4 }
  let bank4 : AffineDomain := { alloc := 0, base := 4, stride := 8, count := 32, elemBytes := 4 }
  let bank2 : AffineDomain := { alloc := 0, base := 2, stride := 8, count := 32, elemBytes := 4 }
  let wrapA : AffineDomain := { alloc := 0, base := 6, stride := 8, count := 16, elemBytes := 4 }
  let wrapB : AffineDomain := { alloc := 0, base := 2, stride := 8, count := 16, elemBytes := 4 }
  let wrapBad : AffineDomain := { alloc := 0, base := 1, stride := 8, count := 16, elemBytes := 4 }
  let s12a : AffineDomain := { alloc := 0, base := 0, stride := 12, count := 10, elemBytes := 2 }
  let s8b : AffineDomain := { alloc := 0, base := 2, stride := 8, count := 10, elemBytes := 2 }
  let s12wide : AffineDomain := { alloc := 0, base := 0, stride := 12, count := 10, elemBytes := 3 }
  let z0 : AffineDomain := { alloc := 0, base := 0, stride := 0, count := 1, elemBytes := 4 }
  let z4 : AffineDomain := { alloc := 0, base := 4, stride := 0, count := 1, elemBytes := 4 }
  let z2 : AffineDomain := { alloc := 0, base := 2, stride := 0, count := 1, elemBytes := 4 }
  let hullOk :=
    hullDisjointB lo hi && hullDisjointB hi lo && hullDisjointB lo diffAlloc &&
    hullDisjointB lo emptyDom && !hullDisjointB bank0 bank4 &&
    hullDisjointB z0 z4 && !hullDisjointB z0 z2
  let gcdOk :=
    gcdDisjointB even1 odd1 && gcdDisjointB odd1 even1 &&
    gcdDisjointB bank0 bank4 && gcdDisjointB bank4 bank0 &&
    !gcdDisjointB bank0 bank2 && !gcdDisjointB bank2 bank0 &&
    gcdDisjointB wrapA wrapB && gcdDisjointB wrapB wrapA && !gcdDisjointB wrapA wrapBad &&
    gcdDisjointB s12a s8b && !gcdDisjointB s12wide s8b &&
    !gcdDisjointB lo diffAlloc && !gcdDisjointB z0 z4
  let censusOk :=
    censusDisjointB lo hi && censusDisjointB lo diffAlloc &&
    censusDisjointB bank0 bank4 && !censusDisjointB bank0 bank2 &&
    censusDisjointB z0 z4 && !censusDisjointB z0 z2

  let fInj : TensorPropertyFact := .injective 0
  let fRow : TensorPropertyFact := .injectiveWithinRows 0 8 4
  let fRowZero : TensorPropertyFact := .injectiveWithinRows 0 0 4
  let fBnd : TensorPropertyFact := .bounds 0 0 100
  let fPaged : TensorPropertyFact := .twoDigits 0 16 4 64
  let slotsOk :=
    slotsSeparatedB fInj 4 4 0 1 && slotsSeparatedB fInj 16 4 7 3 &&
    !slotsSeparatedB fInj 4 4 5 5 && !slotsSeparatedB fInj 4 8 0 1 &&
    slotsSeparatedB fRow 4 4 0 3 && slotsSeparatedB fRow 8 4 16 19 &&
    !slotsSeparatedB fRow 4 4 0 4 && !slotsSeparatedB fRow 4 4 16 20 &&
    !slotsSeparatedB fRow 4 4 1 9 && !slotsSeparatedB fRow 4 4 0 8 &&
    !slotsSeparatedB fRow 4 4 2 2 && !slotsSeparatedB fRowZero 4 4 0 1 &&
    !slotsSeparatedB fBnd 4 4 0 1 && slotsSeparatedB fPaged 64 64 0 1 &&
    !slotsSeparatedB fPaged 64 64 2 2

  let digitsOk :=
    digitsSeparatedB 16 32 512 3 7 9 7 && digitsSeparatedB 16 32 512 3 7 3 8 &&
    digitsSeparatedB 16 32 1024 0 15 1 0 &&
    !digitsSeparatedB 16 32 512 3 7 3 7 && !digitsSeparatedB 16 32 512 0 16 1 0 &&
    !digitsSeparatedB 16 32 512 0 0 1 16 && !digitsSeparatedB 16 32 500 0 15 1 0

  let validText := String.intercalate "\n" [
    "kernel kv_scatter", "grid 64", "threadgroup 32",
    "buffer 0 idx u32[64]", "buffer 1 pages u32[16]", "buffer 2 out f32[1024]",
    "property idx injective # global uniqueness",
    "property idx range 0 1023",
    "property idx injective_within_rows 16 8",
    "property pages paged_digits 16 32 512"
  ]
  let expected : Array (String × BufProp) := #[
    ("idx", .injective),
    ("idx", .range 0 1023),
    ("idx", .injectiveWithinRows 16 8),
    ("pages", .pagedDigits 16 32 512)
  ]
  let validOk := match Spec.parse validText with | .ok sp => sp.properties == expected | .error _ => false
  let compatOk := match Spec.parse "kernel noop\ngrid 1\n" with | .ok sp => sp.properties.isEmpty | .error _ => false
  let badLines : List String := [
    "property", "property idx", "property 123 injective", "property idx injective extra",
    "property idx unknown_prop", "property idx range 10 5", "property idx range -1 5",
    "property idx range 0", "property idx range 0 5 9", "property idx injective_within_rows 0 0",
    "property idx injective_within_rows 8 0", "property idx injective_within_rows 4 5",
    "property pages paged_digits 0 4 64", "property pages paged_digits 16 0 64",
    "property pages paged_digits 16 8 64", "property pages paged_digits 16 32 512 extra"
  ]
  let allBadRejected := badLines.all fun line =>
    match Spec.parse s!"kernel k\n{line}\n" with | .error _ => true | .ok _ => false

  ptrOk && hullOk && gcdOk && censusOk && slotsOk && digitsOk && validOk && compatOk && allBadRejected
end SSegmentCensus

def checkSegmentCensus (_ : Unit) : Bool := SSegmentCensus.check ()

-- ============================================================================
-- 11. Fold & IdealReal (`test_wave4_fold_ideal_real.py`)
-- ============================================================================
namespace SFoldIdealReal
open AIRLean.Prove AIRLean.Symb AIRLean.Sem.Group

private def allIntOps : List IntRedOp :=
  [.add, .mul, .and, .or, .xor, .umin, .umax, .smin, .smax]

private def checkI8xI8toI32K16 (_ : Unit) : Bool := Id.run do
  let mut d : Dag := {}
  let mut terms : List Arg := []
  for k in List.range 16 do
    let (d1, aByte) := d.inputByte ⟨1, 0, k⟩
    let (d2, bByte) := d1.inputByte ⟨1, 1, k⟩
    let (d3, a32) := d2.sext 8 32 aByte
    let (d4, b32) := d3.sext 8 32 bByte
    let (d5, prod) := d4.bin .mul 32 a32 b32
    d := d5
    terms := terms ++ [prod]
  let chunks4 := AIRLean.Prove.chunkList 4 terms
  if chunks4.length != 4 then return false
  if chunks4.any (fun ch => ch.length != 4) then return false
  if chunks4.flatten != terms then return false
  let mut ok := true
  for op in allIntOps do
    let init : Arg := .imm 0xFFFFFFFD
    let f : IntFold := { width := 32, op, init, terms }
    let (d1, rNaive) := evalIntFold d f
    let (d2, rTiled4x4) := evalChunksFold d1 32 op init chunks4
    let (d3, rSplit8) := evalSplitFold d2 f 8
    let (d4, rSplit5) := evalSplitFold d3 f 5
    let (d5, rRev) := evalIntFold d4 { f with terms := terms.reverse }
    if !d5.wfB then ok := false
    for seed in ([0, 1, 2] : List Nat) do
      let m0 : Loc → UInt8 := fun l =>
        if l.alloc == 0 then
          let k := l.off
          if seed == 0 then
            match k % 4 with | 0 => 0x80 | 1 => 0x7F | 2 => 0xFF | _ => UInt8.ofNat (k * 7 + 3)
          else if seed == 1 then UInt8.ofNat ((256 - (k * 13 + 5) % 256) % 256)
          else UInt8.ofNat ((k * 31 + 17) % 256)
        else if l.alloc == 1 then
          let k := l.off
          if seed == 0 then
            match k % 4 with | 0 => 0x7F | 1 => 0x80 | 2 => 0xFE | _ => UInt8.ofNat (255 - k * 5)
          else if seed == 1 then UInt8.ofNat ((k * 19 + 1) % 256)
          else UInt8.ofNat ((128 + k * 9) % 256)
        else 0
      let V := d5.evalV m0 m0
      let vNaive := rNaive.val V 32
      let vTiled := rTiled4x4.val V 32
      let vSplit8 := rSplit8.val V 32
      let vSplit5 := rSplit5.val V 32
      let vRev := rRev.val V 32
      let vRef := foldBV op (init.val V 32) (evalFoldTerms V 32 terms)
      if vNaive != vTiled || vNaive != vSplit8 || vNaive != vSplit5 ||
         vNaive != vRev || vNaive != vRef then ok := false
  return ok

private def checkIdentAllWidths (_ : Unit) : Bool := Id.run do
  let mut ok := true
  for op in allIntOps do
    let x0 : BitVec 0 := 0#0
    if op.eval (op.ident 0) x0 != x0 || op.eval x0 (op.ident 0) != x0 then ok := false
    for v in ([0, 1, 127, 128, 255] : List Nat) do
      let x8 : BitVec 8 := BitVec.ofNat 8 v
      if op.eval (op.ident 8) x8 != x8 || op.eval x8 (op.ident 8) != x8 then ok := false
    for v in ([0, 1, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF] : List Nat) do
      let x32 : BitVec 32 := BitVec.ofNat 32 v
      if op.eval (op.ident 32) x32 != x32 || op.eval x32 (op.ident 32) != x32 then ok := false
    for v in ([0, 1, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF] : List Nat) do
      let x64 : BitVec 64 := BitVec.ofNat 64 v
      if op.eval (op.ident 64) x64 != x64 || op.eval x64 (op.ident 64) != x64 then ok := false
  return ok

private def checkOutputFamily (_ : Unit) : Bool :=
  let famA : OutputFamily := { rank := 2, extents := [4, 8], strides := [8, 1], base := 0, elemBytes := 4 }
  let famB : OutputFamily := { rank := 2, extents := [4, 8], strides := [8, 1], base := 128, elemBytes := 4 }
  let famOverlap : OutputFamily := { rank := 2, extents := [4, 8], strides := [8, 1], base := 124, elemBytes := 4 }
  let famEmpty : OutputFamily := { rank := 2, extents := [0, 8], strides := [8, 1], base := 64, elemBytes := 4 }
  famA.inBounds [0, 0] && famA.inBounds [3, 7] &&
  !famA.inBounds [4, 0] && !famA.inBounds [0, 8] &&
  !famA.inBounds [0] && !famA.inBounds [0, 0, 0] &&
  famA.byteOffset [0, 0] == 0 && famA.byteOffset [2, 5] == (2 * 8 + 5) * 4 &&
  famA.endByte == 128 &&
  famA.disjoint famB && famB.disjoint famA &&
  !(famA.disjoint famOverlap) && !(famOverlap.disjoint famA) &&
  famA.disjoint famEmpty &&
  famA.elemDisjoint [1, 2] [1, 3] && !(famA.elemDisjoint [1, 2] [1, 2])

private def rv (i : Nat) : RealExpr := .var i

private def checkIdealReal (_ : Unit) : Bool :=
  let tierOk :=
    EquivTier.idealReal != EquivTier.bitExact &&
    EquivTier.bitExact.label == "bit-exact" &&
    EquivTier.idealReal.label ==
      "ideal-real (algebraic over Q/R; ignores IEEE-754 rounding/NaN/overflow)"
  let a0 := rv 0; let a1 := rv 1; let a2 := rv 2; let a3 := rv 3
  let b0 := rv 10; let b1 := rv 11; let b2 := rv 12; let b3 := rv 13
  let eTiled := RealExpr.add (.add (.mul a0 b0) (.mul a1 b1)) (.add (.mul a2 b2) (.mul a3 b3))
  let eFma := RealExpr.fma a3 b3 (.fma a2 b2 (.fma a1 b1 (.mul a0 b0)))
  let eFold := RealExpr.foldSum [.mul a0 b0, .mul a1 b1, .mul a2 b2, .mul a3 b3]
  let eReordered := RealExpr.foldSum [.mul b3 a3, .mul b1 a1, .mul b2 a2, .mul b0 a0]
  let gemmOk :=
    idealRealEquivB eTiled eFma && idealRealEquivB eTiled eFold &&
    idealRealEquivB eFma eFold && idealRealEquivB eTiled eReordered
  let prod (k : Nat) : RealExpr := .mul (rv k) (rv (100 + k))
  let eNaive := RealExpr.foldSum ((List.range 16).map prod)
  let tile (start : Nat) : RealExpr :=
    RealExpr.fma (rv (start + 3)) (rv (100 + start + 3))
      (.fma (rv (start + 2)) (rv (100 + start + 2))
        (.fma (rv (start + 1)) (rv (100 + start + 1))
          (.mul (rv start) (rv (100 + start)))))
  let eSplitK := RealExpr.add (.add (tile 0) (tile 4)) (.add (tile 8) (tile 12))
  let eCancelled := RealExpr.sub (.add eSplitK (.mul (rv 500) (rv 501))) (.mul (rv 501) (rv 500))
  let eDist1 := RealExpr.foldProd [.add (rv 1) (rv 2), .add (rv 3) (rv 4)]
  let eDist2 := RealExpr.foldSum [.mul (rv 1) (rv 3), .mul (rv 1) (rv 4), .mul (rv 2) (rv 3), .mul (rv 2) (rv 4)]
  let eRat1 := RealExpr.mul (.add (.const (1 / 3)) (.const (1 / 6))) (rv 7)
  let eRat2 := RealExpr.mul (.const (1 / 2)) (rv 7)
  let eZero := RealExpr.sub (rv 9) (rv 9)
  let splitKOk :=
    idealRealEquivB eNaive eSplitK && idealRealEquivB eNaive eCancelled &&
    idealRealEquivB eDist1 eDist2 && idealRealEquivB eRat1 eRat2 && idealRealEquivB eZero (.const 0)
  let wrongTerm := RealExpr.add (.add (.mul a0 b0) (.mul a1 b1)) (.add (.mul a2 b2) (.mul a3 b0))
  let wrongSign := RealExpr.sub (.add (.mul a0 b0) (.mul a1 b1)) (.add (.mul a2 b2) (.mul a3 b3))
  let missingProd := RealExpr.foldSum [.mul a0 b0, .mul a1 b1, .mul a2 b2]
  let extraBias := RealExpr.fma a0 b0 (.const 1)
  let doubled := RealExpr.add (.mul a0 b0) (.mul a0 b0)
  let negsOk :=
    !(idealRealEquivB eFold wrongTerm) && !(idealRealEquivB eFold wrongSign) &&
    !(idealRealEquivB eFold missingProd) && !(idealRealEquivB extraBias (.mul a0 b0)) &&
    !(idealRealEquivB doubled (.mul a0 b0)) && !(idealRealEquivB (RealExpr.sub a0 b0) (RealExpr.sub b0 a0))
  tierOk && gemmOk && splitKOk && negsOk

def check (_ : Unit) : Bool := checkI8xI8toI32K16 () && checkIdentAllWidths () && checkOutputFamily () && checkIdealReal ()
end SFoldIdealReal

def checkFoldIdealReal (_ : Unit) : Bool := SFoldIdealReal.check ()

-- ============================================================================
-- 12. RedundantBarrier (`test_wave4_redundant_barrier.py`)
-- ============================================================================
namespace SRedundantBarrier
open AIRLean.Sem.Group (Loc)
open AIRLean.Symb (Arg)
open AIRLean.Prove (Dag TSum dm)
open AIRLean.Prove.RedundantBarrier

private def mkLoc (sp al off : Nat) : Loc := { space := sp, alloc := al, off := off }

private def mkTSum (rs ws : List (Loc × Arg)) (regs : Array (Nat × Nat) := #[]) : TSum :=
  let rset := rs.foldl (fun (s : Std.HashSet Loc) (l, _) => s.insert l) {}
  let rcond := rs.foldl (fun (m : Std.HashMap Loc Arg) (l, g) => m.insert l g) {}
  let wset := ws.foldl (fun (s : Std.HashSet Loc) (l, _) => s.insert l) {}
  let wcond := ws.foldl (fun (m : Std.HashMap Loc Arg) (l, g) => m.insert l g) {}
  { endAt := .done, th := default, writes := #[], reads := rset, wset, wcond, rcond,
    regions := regs, obls := #[] }

def check (_ : Unit) : Bool :=
  let tids := #[0, 1, 2, 3]
  let e1Disjoint : IntervalFp := tids.map fun tid =>
    { reads := [mkLoc 1 0 (tid * 4)], writes := [mkLoc 3 0 (tid * 4)], regions := [] }
  let e2Disjoint : IntervalFp := tids.map fun tid =>
    { reads := [mkLoc 3 0 (tid * 4)], writes := [mkLoc 1 1 (tid * 4)], regions := [] }
  let eEmpty : IntervalFp := tids.map fun _ => { reads := [], writes := [], regions := [] }
  let e2Raw : IntervalFp := tids.map fun tid =>
    { reads := [mkLoc 3 0 ((tid ^^^ 1) * 4)], writes := [mkLoc 1 1 (tid * 4)], regions := [] }
  let e1War : IntervalFp := tids.map fun tid =>
    { reads := [mkLoc 3 0 ((tid ^^^ 1) * 4)], writes := [], regions := [] }
  let e2War : IntervalFp := tids.map fun tid =>
    { reads := [], writes := [mkLoc 3 0 (tid * 4)], regions := [] }
  let e1RegW : IntervalFp := #[
    { reads := [], writes := [mkLoc 3 0 0], regions := [] },
    { reads := [], writes := [], regions := [] }
  ]
  let e2RegR : IntervalFp := #[
    { reads := [], writes := [], regions := [] },
    { reads := [], writes := [], regions := [(3, 0)] }
  ]
  let e2RegOther : IntervalFp := #[
    { reads := [], writes := [], regions := [] },
    { reads := [], writes := [], regions := [(3, 1)] }
  ]
  let e2Waw : IntervalFp := #[
    { reads := [], writes := [], regions := [] },
    { reads := [], writes := [mkLoc 3 0 0], regions := [] }
  ]
  let e1Ro : IntervalFp := #[
    { reads := [mkLoc 3 0 0], writes := [], regions := [] },
    { reads := [mkLoc 3 0 0], writes := [], regions := [] }
  ]
  let concreteOk :=
    barrierRedundantB e1Disjoint e2Disjoint &&
    barrierRedundantB eEmpty eEmpty &&
    !barrierRedundantB e1Disjoint e2Raw &&
    !barrierRedundantB e1War e2War &&
    !barrierRedundantB e1RegW e2RegR &&
    barrierRedundantB e1RegW e2RegOther &&
    !barrierRedundantB e1RegW e2Waw &&
    !barrierRedundantB e1Disjoint e1RegW &&
    barrierRedundantB e1Ro e1Ro

  let d0 : Dag := default
  let ts1Disj : Array TSum := #[
    mkTSum [(mkLoc 1 0 0, .imm 1)] [(mkLoc 3 0 0, .imm 1)],
    mkTSum [(mkLoc 1 0 4, .imm 1)] [(mkLoc 3 0 4, .imm 1)]
  ]
  let ts2Disj : Array TSum := #[
    mkTSum [(mkLoc 3 0 0, .imm 1)] [(mkLoc 1 1 0, .imm 1)],
    mkTSum [(mkLoc 3 0 4, .imm 1)] [(mkLoc 1 1 4, .imm 1)]
  ]
  let okDisj := match (barrierRedundantObls ts1Disj ts2Disj).run d0 with
    | .ok (obls, _) => obls.isEmpty | .error _ => false
  let ts2Raw : Array TSum := #[
    mkTSum [(mkLoc 3 0 4, .imm 1)] [(mkLoc 1 1 0, .imm 1)],
    mkTSum [(mkLoc 3 0 0, .imm 1)] [(mkLoc 1 1 4, .imm 1)]
  ]
  let errRaw := match (barrierRedundantObls ts1Disj ts2Raw).run d0 with
    | .ok _ => false | .error _ => true
  let condOk := match (do
      let b0 ← dm (·.inputByte (mkLoc 1 9 0))
      let b1 ← dm (·.inputByte (mkLoc 1 9 1))
      let g0 ← dm (·.eq 8 b0 (.imm 1))
      let g1 ← dm (·.eq 8 b1 (.imm 1))
      let t1 : Array TSum := #[mkTSum [] [(mkLoc 3 0 0, g0)], mkTSum [] []]
      let t2 : Array TSum := #[mkTSum [] [], mkTSum [(mkLoc 3 0 0, g1)] []]
      barrierRedundantObls t1 t2).run d0 with
    | .ok (obls, _) => obls.size == 1 | .error _ => false
  let errMismatch := match (barrierRedundantObls ts1Disj #[ts2Disj[0]!]).run d0 with
    | .ok _ => false | .error _ => true

  concreteOk && okDisj && errRaw && condOk && errMismatch
end SRedundantBarrier

def checkRedundantBarrier (_ : Unit) : Bool := SRedundantBarrier.check ()

-- ============================================================================
-- 13. TensorBridge (`test_wave4_tensor_bridge.py`)
-- ============================================================================
namespace STensorBridge
open AIRLean.Prove AIRLean.Prove.TensorBridge AIRLean.Symb AIRLean.Sem.Group
open AIRLean.Sem.Tensor AIRLean.Sem.TensorProof

private def checkCoopCoords (_ : Unit) : Bool := Id.run do
  let mut a9Coords : List (Nat × Nat) := []
  let mut a9AllOk := true
  let mut a9InBounds := true
  for lane in [0:32] do
    for elem in [0:2] do
      match resolveCoopCoord .apple9_8x8 lane elem with
      | .ok (r, c) =>
        a9Coords := (r, c) :: a9Coords
        if !(r < 8 && c < 8) then a9InBounds := false
      | .error _ => a9AllOk := false
  let a9Distinct := a9Coords.eraseDups.length == 64
  let a9OobErr :=
    match resolveCoopCoord .apple9_8x8 32 0, resolveCoopCoord .apple9_8x8 0 2 with
    | .error _, .error _ => true | _, _ => false
  let mut naxCoords : List (Nat × Nat) := []
  let mut naxAllOk := true
  let mut naxInBounds := true
  for lane in [0:32] do
    for elem in [0:8] do
      match resolveCoopCoord (.nax_16x16 true) lane elem with
      | .ok (r, c) =>
        naxCoords := (r, c) :: naxCoords
        if !(r < 16 && c < 16) then naxInBounds := false
      | .error _ => naxAllOk := false
  let naxDistinct := naxCoords.eraseDups.length == 256
  let naxOobErr :=
    match resolveCoopCoord (.nax_16x16 true) 32 0, resolveCoopCoord (.nax_16x16 true) 0 8 with
    | .error _, .error _ => true | _, _ => false
  let mut unverifiedAllErr := true
  for lane in [0:32] do
    for elem in [0:8] do
      match resolveCoopCoord (.nax_16x16 false) lane elem with
      | .error "unverified NAX cooperative layout" => pure ()
      | _ => unverifiedAllErr := false
  let modeBridgeOk :=
    CoopMode.ofLayoutMode .tile8 == CoopMode.apple9_8x8 &&
    CoopMode.ofLayoutMode .tile16Nax == CoopMode.nax_16x16 true &&
    CoopMode.ofLayoutMode .unmeasuredNax == CoopMode.nax_16x16 false
  return a9AllOk && a9InBounds && a9Distinct && a9OobErr &&
    naxAllOk && naxInBounds && naxDistinct && naxOobErr && unverifiedAllErr && modeBridgeOk

private def checkScaleReplica (_ : Unit) : Bool :=
  let d0 : Dag := {}
  let (d0, s0) := d0.inputByte ⟨1, 7, 0⟩
  let (dFast, oblFast) := scaleReplicaObls d0 [s0, s0, s0, s0] 8
  let fastPathOk := dFast.nodes.size == d0.nodes.size && oblFast == Arg.imm 1 && dFast.wfB
  let (dEmpty, oblEmpty) := scaleReplicaObls d0 [] 8
  let (dSingle, oblSingle) := scaleReplicaObls d0 [s0] 8
  let trivialOk :=
    dEmpty.nodes.size == d0.nodes.size && oblEmpty == Arg.imm 1 &&
    dSingle.nodes.size == d0.nodes.size && oblSingle == Arg.imm 1
  let (_, oblConcMatch) := scaleReplicaObls d0 [.imm 0x7F, .imm 0x7F, .imm 0x7F, .imm 0x7F] 8
  let (_, oblConcDiff) := scaleReplicaObls d0 [.imm 0x7F, .imm 0x7F, .imm 0x80, .imm 0x7F] 8
  let concOk := oblConcMatch == Arg.imm 1 && oblConcDiff == Arg.imm 0
  let (dSym, s1) := d0.inputByte ⟨1, 7, 1⟩
  let (dSym, s2) := dSym.inputByte ⟨1, 7, 2⟩
  let (dSym, s3) := dSym.inputByte ⟨1, 7, 3⟩
  let (dSym, oblSym) := scaleReplicaObls dSym [s0, s1, s2, s3] 8
  let memSame : Loc → UInt8 := fun l => if l.space == 1 && l.alloc == 7 && l.off < 4 then 0x7F else 0
  let memDiff : Loc → UInt8 := fun l =>
    if l.space == 1 && l.alloc == 7 then (if l.off == 2 then 0x80 else 0x7F) else 0
  let vSame := dSym.evalV memSame memSame
  let vDiff := dSym.evalV memDiff memDiff
  let symOk := dSym.wfB && (oblSym.val vSame 1).getLsbD 0 == true && (oblSym.val vDiff 1).getLsbD 0 == false
  let decOk :=
    decodeUE8M0 127 == 0x3f800000 && decodeUE8M0 128 == 0x40000000 &&
    decodeUE8M0 255 == 0x7fc00000 && decodeFP4E2M1 0x3 == 0x3fc00000 &&
    decodeFP8E4M3 0x38 == 0x3f800000 && decodeFP8E5M2 0x3c == 0x3f800000
  let (dScaled, scaledArg) := symDecodeBlockScaled dSym .e2m1 0x3 128 true
  let scaledOk := dScaled.wfB && scaledArg == Arg.imm 0x40400000
  fastPathOk && trivialOk && concOk && symOk && decOk && scaledOk

private def putU32LE (baseOff : Nat) (word : UInt32) (off : Nat) : Option UInt8 :=
  if baseOff ≤ off && off < baseOff + 4 then
    let sh := (off - baseOff) * 8
    some (UInt8.ofNat ((word.toNat >>> sh) &&& 0xFF))
  else none

private def checkMatmulTile (_ : Unit) : Bool :=
  let layout4x4 : TensorLayout := { ext := [4, 4], strides := [1, 4] }
  let sliceA : TileSlice := { space := 1, alloc := 1, baseByte := 0, layout := layout4x4, dt := .f32 }
  let sliceB : TileSlice := { space := 1, alloc := 2, baseByte := 0, layout := layout4x4, dt := .f32 }
  let resF32 := symMatmul2dTile {} 4 4 4 sliceA sliceB none true true
  let f32Ok := resF32.dag.wfB && resF32.boundsObl == Arg.imm 1 &&
    resF32.out.size == 4 && resF32.out.all (fun row => row.size == 4)
  let sliceAf16 : TileSlice := { space := 1, alloc := 3, baseByte := 0, layout := layout4x4, dt := .f16 }
  let sliceBf16 : TileSlice := { space := 1, alloc := 4, baseByte := 0, layout := layout4x4, dt := .f16, trans := true }
  let sliceCf32 : TileSlice := { space := 1, alloc := 5, baseByte := 0, layout := layout4x4, dt := .f32 }
  let resF16 := symMatmul2dTile {} 2 2 2 sliceAf16 sliceBf16 (some sliceCf32) true false
  let f16Ok := resF16.dag.wfB && resF16.boundsObl == Arg.imm 1 &&
    resF16.out.size == 2 && resF16.out.all (fun row => row.size == 2)
  let oobSlice : TileSlice := { space := 1, alloc := 1, baseByte := 0, layout := layout4x4, dt := .f32, row0 := 2 }
  let resOob := symMatmul2dTile {} 4 4 4 oobSlice sliceB
  let oobOk := resOob.dag.wfB && resOob.boundsObl == Arg.imm 0
  let coopGateOk :=
    match symMatmul2dTileCoop (.nax_16x16 false) {} 2 2 2 sliceA sliceB,
          symMatmul2dTileCoop .apple9_8x8 {} 2 2 2 sliceA sliceB,
          symMatmul2dTileCoop (.nax_16x16 true) {} 2 2 2 sliceA sliceB with
    | .error "unverified NAX cooperative layout", .ok r1, .ok r2 => r1.dag.wfB && r2.dag.wfB
    | _, _, _ => false
  let layout2x2 : TensorLayout := { ext := [2, 2], strides := [1, 2] }
  let sA2 : TileSlice := { space := 1, alloc := 10, baseByte := 0, layout := layout2x2, dt := .f32 }
  let sB2 : TileSlice := { space := 1, alloc := 11, baseByte := 0, layout := layout2x2, dt := .f32 }
  let res2 := symMatmul2dTile {} 2 2 2 sA2 sB2 none true true
  let mem : Loc → UInt8 := fun l =>
    if l.space == 1 && l.alloc == 10 then
      (putU32LE 0 0x3f800000 l.off <|> putU32LE 4 0x40000000 l.off <|>
       putU32LE 8 0x40400000 l.off <|> putU32LE 12 0x40800000 l.off).getD 0
    else if l.space == 1 && l.alloc == 11 then
      (putU32LE 0 0x3f800000 l.off <|> putU32LE 4 0x00000000 l.off <|>
       putU32LE 8 0x00000000 l.off <|> putU32LE 12 0x40000000 l.off).getD 0
    else 0
  let V := res2.dag.evalV mem mem
  let evalOk :=
    res2.dag.wfB &&
    ((res2.out[0]!)[0]!.val V 32).toNat == 0x3f800000 &&
    ((res2.out[0]!)[1]!.val V 32).toNat == 0x40800000 &&
    ((res2.out[1]!)[0]!.val V 32).toNat == 0x40400000 &&
    ((res2.out[1]!)[1]!.val V 32).toNat == 0x41000000
  f32Ok && f16Ok && oobOk && coopGateOk && evalOk

def check (_ : Unit) : Bool := checkCoopCoords () && checkScaleReplica () && checkMatmulTile ()
end STensorBridge

def checkTensorBridge (_ : Unit) : Bool := STensorBridge.check ()

-- ============================================================================
-- 14. LoopSummary & FastDivmod (`test_audit27_loops_divmod.py`)
-- ============================================================================
namespace SLoopsDivmod
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Float AIRLean.Prove.LoopSummary AIRLean.Prove.FastDivmod

private def checkLoopSummary (_ : Unit) : Bool :=
  let ratSteps1 : List (Rat × Rat) := [((1 : Rat) / 2, (3 : Rat) / 4), ((2 : Rat) / 3, (-5 : Rat) / 6), ((5 : Rat) / 8, (7 : Rat) / 2)]
  let ratSteps2 : List (Rat × Rat) := [((3 : Rat) / 5, (1 : Rat) / 10), ((-1 : Rat) / 4, (9 : Rat) / 7), ((4 : Rat) / 3, (-2 : Rat) / 3)]
  let ratSteps3 : List (Rat × Rat) := [((7 : Rat) / 9, (11 : Rat) / 12), ((1 : Rat) / 1, (5 : Rat) / 8)]
  let allRat := ratSteps1 ++ ratSteps2 ++ ratSteps3
  let initRat : Rat := (13 : Rat) / 5
  let sAll := summarizeSteps ratSemiringOps allRat
  let s12 := summarizeSteps ratSemiringOps (ratSteps1 ++ ratSteps2)
  let sComp12 := composeStep ratSemiringOps (summarizeSteps ratSemiringOps ratSteps2) (summarizeSteps ratSemiringOps ratSteps1)
  let sChunks := [ratSteps1, ratSteps2, ratSteps3].foldl
    (fun acc ch => composeStep ratSemiringOps (summarizeSteps ratSemiringOps ch) acc)
    (ratSemiringOps.one, ratSemiringOps.zero)
  let cStepRat : Rat × Rat := ((3 : Rat) / 4, (1 : Rat) / 2)
  let ratOk :=
    runAffineLoop ratSemiringOps allRat initRat == ratSemiringOps.add (ratSemiringOps.mul sAll.1 initRat) sAll.2 &&
    s12 == sComp12 && sAll == sChunks &&
    ([0, 1, 2, 7, 16, 17] : List Nat).all fun n =>
      summarizePow ratSemiringOps cStepRat n == summarizeSteps ratSemiringOps (List.replicate n cStepRat)

  let bvSteps1 : List (BitVec 32 × BitVec 32) := [(0x00000003#32, 0xFFFFFFFF#32), (0x80000001#32, 0x12345678#32), (0x00000001#32, 0x80000000#32)]
  let bvSteps2 : List (BitVec 32 × BitVec 32) := [(0x00000005#32, 0xDEADBEEF#32), (0xFFFFFFFD#32, 0x00000007#32), (0x00000011#32, 0xCAFEBABE#32)]
  let bvOps := bvSemiringOps 32
  let allBv := bvSteps1 ++ bvSteps2
  let initBv : BitVec 32 := 0x7FFFFFFF#32
  let sBv := summarizeSteps bvOps allBv
  let sBvComp := composeStep bvOps (summarizeSteps bvOps bvSteps2) (summarizeSteps bvOps bvSteps1)
  let cStepBv : BitVec 32 × BitVec 32 := (0x00010001#32, 0x00000003#32)
  let bvOk :=
    runAffineLoop bvOps allBv initBv == bvOps.add (bvOps.mul sBv.1 initBv) sBv.2 &&
    sBv == sBvComp &&
    ([0, 1, 2, 5, 16, 33] : List Nat).all fun n =>
      summarizePow bvOps cStepBv n == summarizeSteps bvOps (List.replicate n cStepBv)

  let tropSteps1 : List (Option Int × Option Int) := [(some 0, some (-5)), (some 0, some 12), (some (-3), some 4)]
  let tropSteps2 : List (Option Int × Option Int) := [(some 2, some 10), (some 0, some 20)]
  let tropOps := tropMaxSemiringOps
  let allTrop := tropSteps1 ++ tropSteps2
  let sTrop := summarizeSteps tropOps allTrop
  let sTropComp := composeStep tropOps (summarizeSteps tropOps tropSteps2) (summarizeSteps tropOps tropSteps1)
  let tropOk :=
    ([none, some (-100), some 0, some 50] : List (Option Int)).all (fun init =>
      runAffineLoop tropOps allTrop init == tropOps.add (tropOps.mul sTrop.1 init) sTrop.2) &&
    sTrop == sTropComp

  let loadTile (k : Nat) : Nat := (k + 1) * 17 + 3
  let consume (acc t : Nat) : Nat := acc * 31 + t
  let ppOk :=
    ([0, 1, 2, 5, 16, 17] : List Nat).all (fun n =>
      let seq := runSequential loadTile consume 7 n
      let pp := runPingPong loadTile consume 7 n
      let pp2 := runPingPongUnrolled2 loadTile consume 7 n
      let traceRef := (List.range n).map (fun k => (k, k % 2))
      pp.acc == seq && pp2.acc == seq && pp == pp2 &&
      pingPongSlotTrace n == traceRef && pingPongUnrolled2SlotTrace n == traceRef) &&
    (List.range 64).all (fun k => k % 2 != (k + 1) % 2) &&
    (List.range 32).all (fun k =>
      let st := runSteadyLoop loadTile consume (pingPongPrologue loadTile 7) k
      pingPongSteadyStep loadTile consume st k == pingPongSteadyStepRev loadTile consume st k)

  ratOk && bvOk && tropOk && ppOk

private def checkFastDivmod (_ : Unit) : Bool :=
  let validBV32 : List (Nat × Nat × Nat) :=
    [(3, 2863311531, 1), (5, 3435973837, 2), (10, 3435973837, 3),
     (12, 2863311531, 3), (64, 67108864, 0), (128, 33554432, 0)]
  let bogusCases : List (Nat × Nat × Nat) :=
    [(0, 1, 0), (3, 2863311530, 1), (3, 2863311532, 1), (5, 3435973837, 1),
     (7, 2454267027, 2), (10, 3435973836, 3), (12, 2863311531, 2),
     (64, 67108863, 0), (128, 33554433, 0)]
  let testDividends : List Nat :=
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 63, 64, 65, 127, 128, 129,
     65535, 65536, 0x7FFFFFFF, 0x80000000, 0xFFFFFFF9, 0xFFFFFFFB, 0xFFFFFFFE, 0xFFFFFFFF]
  let stdOk := validBV32.all fun (d, m, s) =>
    fastDivCheckB d m s && fastDivBV32CheckB d m s &&
    testDividends.all fun xv =>
      let x := BitVec.ofNat 32 xv
      let dv := BitVec.ofNat 32 d
      fastDivBV32 m s x == x / dv && fastRemBV32 d m s x == x % dv
  let d7Ok :=
    fastDivCheckB 7 (2 ^ 32 + 0x24924925) 3 && fastDivBV32AddCheckB 7 0x24924925 3 &&
    testDividends.all fun xv =>
      let x := BitVec.ofNat 32 xv
      let dv := BitVec.ofNat 32 7
      let q := fastDivBV32Add 0x24924925 3 x
      q == x / dv && x - q * dv == x % dv
  let xBad : Nat := 2 ^ 32 - 5
  let bogusOk :=
    bogusCases.all (fun (d, m, s) => !fastDivCheckB d m s) &&
    (xBad * 2454267027) / 2 ^ 34 != xBad / 7

  let halfSamples : List UInt64 :=
    [0x0000, 0x8000, 0x0001, 0x03FF, 0x8001, 0x83FF, 0x0400, 0x3C00, 0xBC00, 0x7BFF, 0xFBFF,
     0x7C00, 0xFC00, 0x7E00, 0xFE01, 0x7C01]
  let bf16Samples : List UInt64 :=
    [0x0000, 0x8000, 0x0001, 0x007F, 0x8001, 0x807F, 0x0080, 0x3F80, 0xBF80, 0x7F7F, 0xFF7F,
     0x7F80, 0xFF80, 0x7FC0, 0xFFC1, 0x7F81]
  let f32Samples : List UInt64 :=
    [0x00000000, 0x80000000, 0x00000001, 0x007FFFFF, 0x80000001, 0x00800000, 0x80800000,
     0x3F800000, 0xBF800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000,
     0x7FC00000, 0xFFC01234, 0x7F800001]
  let f64Samples : List UInt64 :=
    [0x0000000000000000, 0x8000000000000000, 0x0000000000000001, 0x8000000000000001,
     0x0010000000000000, 0x3FF0000000000000, 0xBFF0000000000000, 0x7FEFFFFFFFFFFFFF,
     0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0xFFF8000000000042]
  let checkSignOps (k : FKind) (xs : List UInt64) : Bool :=
    xs.all fun x => fneg k (fneg k x) == x && fabs k (fabs k x) == fabs k x && fabs k (fneg k x) == fabs k x
  let bfRtOk :=
    (bf16Samples.filter fun x => !isNaN .bfloat x).all fun x =>
      ([false, true] : List Bool).all fun ftz =>
        let w := fpext .bfloat .float ftz x
        let ieeeRt := cvtR .float .bfloat (roundE .bfloat) w
        let appleRt := fptrunc .float .bfloat ftz w
        ieeeRt == x && appleRt == flush .bfloat x &&
        (if isSub .bfloat x then appleRt == (x &&& signBit .bfloat) else appleRt == x)
  let checkUnitOne (k : FKind) (xs : List UInt64) : Bool :=
    (xs.filter fun x => !isNaN k x).all fun x =>
      let specOk := FloatSpec.mul k x (one k) == x && FloatSpec.mul k (one k) x == x && FloatSpec.div k x (one k) == x
      let execOk :=
        if k == .double then true
        else mulR k (roundE k) x (one k) == x && mulR k (roundE k) (one k) x == x && divR k (roundE k) x (one k) == x
      let binopOk :=
        ([false, true] : List Bool).all fun ftz =>
          if ((ftz && k == .float) || k == .bfloat) && isSub k x then true
          else (binop .mul k ftz x (one k)).bits == x && (binop .div k ftz x (one k)).bits == x
      specOk && execOk && binopOk
  let fpOpsOk :=
    checkSignOps .half halfSamples && checkSignOps .bfloat bf16Samples &&
    checkSignOps .float f32Samples && checkSignOps .double f64Samples &&
    bfRtOk &&
    checkUnitOne .half halfSamples && checkUnitOne .bfloat bf16Samples &&
    checkUnitOne .float f32Samples && checkUnitOne .double f64Samples
  stdOk && d7Ok && bogusOk && fpOpsOk

def check (_ : Unit) : Bool := checkLoopSummary () && checkFastDivmod ()
end SLoopsDivmod

def checkLoopsDivmod (_ : Unit) : Bool := SLoopsDivmod.check ()

-- ============================================================================
-- 15. Prove Wiring: TensorBridge NAX gate, SweepDisjoint, RealBridge (`test_audit27_prove_wiring.py`)
-- ============================================================================
namespace SProveWiring
open AIRLean.Prove AIRLean.Prove.TensorBridge AIRLean.Prove.SweepDisjoint AIRLean.Prove.RealBridge
open AIRLean.Symb AIRLean.Sem.Tensor AIRLean.Sem.TensorProof AIRLean.Sem.Group

private def checkNaxGate (_ : Unit) : Bool :=
  let layout4x4 : TensorLayout := { ext := [4, 4], strides := [1, 4] }
  let mkSlice (alloc : Nat) (dt : DT) : TileSlice :=
    { space := 1, alloc, baseByte := 0, layout := layout4x4, dt }
  let sF32A := mkSlice 1 .f32; let sF32B := mkSlice 2 .f32
  let sF16A := mkSlice 3 .f16; let sF16B := mkSlice 4 .f16
  let sBf16A := mkSlice 5 .bf16; let sBf16B := mkSlice 6 .bf16
  let sFp8E4A := mkSlice 7 .fp8e4m3; let sFp8E4B := mkSlice 8 .fp8e4m3
  let sFp8E5A := mkSlice 9 .fp8e5m2; let sFp8E5B := mkSlice 10 .fp8e5m2
  let sFp4A := mkSlice 11 .fp4e2m1; let sFp4B := mkSlice 12 .fp4e2m1
  let expectedErr := "non-bit-exact matmul2d types for hardware profile"
  let a9F32Ok := match symMatmul2dTileChecked false {} 2 2 2 sF32A sF32B none .f32 with
    | .ok res => res.dag.wfB && res.boundsObl == Arg.imm 1 | .error _ => false
  let a9F16Ok := match symMatmul2dTileChecked false {} 2 2 2 sF16A sF16B none .f32 with
    | .ok res => res.dag.wfB && res.boundsObl == Arg.imm 1 | .error _ => false
  let naxF16F32Rej := match symMatmul2dTileChecked true {} 2 2 2 sF16A sF16B none .f32 with
    | .error msg => msg == expectedErr | .ok _ => false
  let naxF16F16Rej := match symMatmul2dTileChecked true {} 2 2 2 sF16A sF16B none .f16 with
    | .error msg => msg == expectedErr | .ok _ => false
  let naxBf16F32Rej := match symMatmul2dTileChecked true {} 2 2 2 sBf16A sBf16B none .f32 with
    | .error msg => msg == expectedErr | .ok _ => false
  let naxF32Ok := match symMatmul2dTileChecked true {} 2 2 2 sF32A sF32B none .f32 with
    | .ok res => res.dag.wfB | .error _ => false
  let packedAllRej := [false, true].all fun nax =>
    match symMatmul2dTileChecked nax {} 2 2 2 sFp8E4A sFp8E4B none .f32,
          symMatmul2dTileChecked nax {} 2 2 2 sFp8E5A sFp8E5B none .f32,
          symMatmul2dTileChecked nax {} 2 2 2 sFp4A sFp4B none .f32 with
    | .error m1, .error m2, .error m3 => m1 == expectedErr && m2 == expectedErr && m3 == expectedErr
    | _, _, _ => false
  let coopUnverRej := match symMatmul2dTileCoopChecked (.nax_16x16 false) {} 2 2 2 sF32A sF32B with
    | .error "unverified NAX cooperative layout" => true | _ => false
  let coopNaxF16Rej := match symMatmul2dTileCoopChecked (.nax_16x16 true) {} 2 2 2 sF16A sF16B none .f32 with
    | .error msg => msg == expectedErr | .ok _ => false
  let coopA9F16Ok := match symMatmul2dTileCoopChecked .apple9_8x8 {} 2 2 2 sF16A sF16B none .f32 with
    | .ok res => res.dag.wfB | .error _ => false
  a9F32Ok && a9F16Ok && naxF16F32Rej && naxF16F16Rej && naxBf16F32Rej &&
  naxF32Ok && packedAllRej && coopUnverRej && coopNaxF16Rej && coopA9F16Ok

private def checkSweep200 (_ : Unit) : Bool :=
  let spans200 : List SpanItem :=
    (List.range 200).map fun i =>
      let idx := (i * 73) % 200
      { alloc := idx % 2, lo := idx * 16, hi := idx * 16 + 16, owner := idx, isWrite := true }
  let ok200 := allDisjointSweep spans200 && scanSortedSpans (sortSpans spans200)
  let badOverlap : SpanItem := { alloc := 0, lo := 100 * 16 + 8, hi := 100 * 16 + 24, owner := 999, isWrite := true }
  let sameOwnerWrite : SpanItem := { alloc := 0, lo := 100 * 16 + 4, hi := 100 * 16 + 12, owner := 100, isWrite := true }
  let readOverlap : List SpanItem :=
    [ { alloc := 1, lo := 0, hi := 100, owner := 1, isWrite := false }
    , { alloc := 1, lo := 20, hi := 80, owner := 2, isWrite := false } ]
  let nestedTrap : List SpanItem :=
    [ { alloc := 1, lo := 0, hi := 100, owner := 2, isWrite := false }
    , { alloc := 1, lo := 10, hi := 90, owner := 1, isWrite := false }
    , { alloc := 1, lo := 30, hi := 40, owner := 2, isWrite := true } ]
  let hiddenWriteTrap : List SpanItem :=
    [ { alloc := 1, lo := 0, hi := 100, owner := 1, isWrite := true }
    , { alloc := 1, lo := 10, hi := 20, owner := 1, isWrite := false }
    , { alloc := 1, lo := 30, hi := 40, owner := 2, isWrite := false } ]
  ok200 && !(allDisjointSweep (badOverlap :: spans200)) &&
  allDisjointSweep (sameOwnerWrite :: spans200) && allDisjointSweep readOverlap &&
  !(allDisjointSweep nestedTrap) && !(allDisjointSweep hiddenWriteTrap)

private def checkRealBridge (_ : Unit) : Bool :=
  let x := ExpRealExpr.var 0; let m1 := ExpRealExpr.var 1; let m2 := ExpRealExpr.var 2
  let x0 := ExpRealExpr.var 0; let x1 := ExpRealExpr.var 3; let x2 := ExpRealExpr.var 4
  let softmaxExpOk := expPolyEquivB (.mul (.exp (.sub x m1)) (.exp (.sub m1 m2))) (.exp (.sub x m2))
  let s1 := ExpRealExpr.add (.exp2 (.sub x0 m1)) (.exp2 (.sub x1 m1))
  let onlineStep := ExpRealExpr.add (.mul s1 (.exp2 (.sub m1 m2))) (.exp2 (.sub x2 m2))
  let refSum := ExpRealExpr.foldSum [.exp2 (.sub x0 m2), .exp2 (.sub x1 m2), .exp2 (.sub x2 m2)]
  let softmaxExp2Ok := expPolyEquivB onlineStep refSum
  let expDiffRej := !(expPolyEquivB (.exp (.sub x m1)) (.exp (.sub x m2)))
  let rsqrtCongOk := expPolyEquivB (.rsqrtAtom (.add x0 x1)) (.rsqrtAtom (.add x1 x0))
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
  let (d3, sum3) := d2.opaque (.fbin .add .float true) a2 c2
  let (d3, sq3) := d3.opaque (.fsqrt .float true) sum3
  let (d3, out3) := d3.opaque (.fbin .mul .float true) sq3 c2
  let dagDistinctAtomRej := !(dagIdealRealEquivB d1 out1 d3 out3)
  let rx := RealExpr.var 0; let ry := RealExpr.var 1
  let sqSum := RealExpr.mul (.add rx ry) (.add rx ry)
  let buggy := RealExpr.add (.mul rx rx) (.mul ry ry)
  let good := RealExpr.add (.add (.mul rx rx) (.mul (.const 2) (.mul rx ry))) (.mul ry ry)
  let seeds := defaultSchwartzZippelSeeds 8
  let szRefutesBuggy := match schwartzZippelRefuteB sqSum buggy seeds with
    | some env => sqSum.eval env != buggy.eval env | none => false
  let szAcceptsGood := (schwartzZippelRefuteB sqSum good seeds).isNone
  softmaxExpOk && softmaxExp2Ok && expDiffRej && rsqrtCongOk &&
  dagSharedAtomOk && dagCancelZeroOk && dagDistinctAtomRej && szRefutesBuggy && szAcceptsGood

def check (_ : Unit) : Bool := checkNaxGate () && checkSweep200 () && checkRealBridge ()
end SProveWiring

def checkProveWiring (_ : Unit) : Bool := SProveWiring.check ()

-- ============================================================================
-- 16. Roundoff & PrecisionGate/PrecisionLint (`test_audit27_roundoff_precision.py`)
-- ============================================================================
namespace SRoundoffPrecision
open Lean AIRLean.IR AIRLean.Prove AIRLean.Verdict.PrecisionLint

private def checkDy (_ : Unit) : Bool :=
  let a : Dy := ⟨3, -2⟩
  let b : Dy := ⟨-5, -3⟩
  let c : Dy := ⟨7, 1⟩
  let rUpPos := (⟨13, -4⟩ : Dy).shiftRightRoundUp 2
  let rUpNeg := (⟨-13, -4⟩ : Dy).shiftRightRoundUp 2
  let rUpExact := (⟨12, -4⟩ : Dy).shiftRightRoundUp 2
  (a.add b).toRat == (1 / 8 : Rat) && (a.sub b).toRat == (11 / 8 : Rat) &&
  (a.mul c).toRat == (21 / 2 : Rat) && (a.mul Dy.zero).toRat == (0 : Rat) &&
  b.abs.toRat == (5 / 8 : Rat) && b.neg.toRat == (5 / 8 : Rat) &&
  b.leB a && !(a.leB b) && (a.max b).toRat == a.toRat && (a.min b).toRat == b.toRat &&
  (⟨13, -4⟩ : Dy).leB rUpPos && rUpPos.toRat == (1 : Rat) &&
  (⟨-13, -4⟩ : Dy).leB rUpNeg && rUpNeg.toRat == (-3 / 4 : Rat) && rUpExact.toRat == (3 / 4 : Rat)

private def checkRoundoffAndTol (_ : Unit) : Bool :=
  let x := DyEst.var (Dy.ofInt 1) (Dy.ofInt 4)
  let y := DyEst.var (Dy.ofInt 1) (Dy.ofInt 4)
  let z := DyEst.var (Dy.ofInt 1) (Dy.ofInt 4)
  let m := DyEst.var (Dy.ofInt (-2)) (Dy.ofInt 2)
  let fma32 := (DyEst.fma x y z).roundFmt .float false
  let sep32 := ((x.mul y).roundFmt .float false |>.add z).roundFmt .float false
  let fma32Ftz := (DyEst.fma x y z).roundFmt .float true
  let fma16 := (DyEst.fma x y z).roundFmt .half false
  let fmaBf16 := (DyEst.fma x y z).roundFmt .bfloat false
  let diffMixed := (x.roundFmt .float false).sub (m.roundFmt .float false)
  let fma32Comp := fma32.compressErr 2
  let tightAtol := Dy.pow2 (-140)
  let tightRtol := Dy.pow2 (-23)
  let sepRtol := Dy.pow2 (-22)
  let ftzAtol := Dy.pow2 (-125)
  let f16Tol := Dy.pow2 (-10)
  let mixedAtol := Dy.pow2 (-20)
  let b := BoundedEquivTier.boundedError (1 / 1000) (1 / 1000)
  fma32.withinTolB tightAtol tightRtol && sep32.withinTolB tightAtol sepRtol &&
  fma32Ftz.withinTolB ftzAtol tightRtol && fma16.withinTolB (Dy.pow2 (-24)) f16Tol &&
  diffMixed.withinTolB mixedAtol Dy.zero && fma32Comp.withinTolB (Dy.pow2 (-100)) (Dy.pow2 (-20)) &&
  !(sep32.withinTolB tightAtol (Dy.pow2 (-24))) && !(fma32Ftz.withinTolB tightAtol tightRtol) &&
  !(fma16.withinTolB tightAtol tightRtol) && !(fmaBf16.withinTolB (Dy.pow2 (-24)) f16Tol) &&
  !(diffMixed.withinTolB (Dy.pow2 (-25)) Dy.zero) &&
  b != BoundedEquivTier.bitExact && b != BoundedEquivTier.idealReal &&
  b.label != BoundedEquivTier.bitExact.label && b.label != BoundedEquivTier.idealReal.label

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

private def sampleBadLL : String := "
declare half @air.exp2.f16(half)

define void @k_bad(float %x, half addrspace(1)* %out) {
entry:
  %h = fptrunc float %x to half
  %e = call half @air.exp2.f16(half %h)
  store half %e, half addrspace(1)* %out
  ret void
}
"

private def checkPrecisionLint (_ : Unit) : Bool :=
  let buggyOk :=
    match Parse.parseModule buggyLoopDirectLL.toUTF8,
          Parse.parseModule buggyLoopTransitiveLL.toUTF8,
          Parse.parseModule buggySoftmaxLL.toUTF8 with
    | .ok m1, .ok m2, .ok m3 =>
      match m1.function? "buggy_half_accum",
            m2.function? "buggy_bf16_roundtrip",
            m3.function? "buggy_softmax" with
      | some f1, some f2, some f3 =>
        let l1 := ofFunction f1; let l2 := ofFunction f2; let l3 := ofFunction f3
        let allSuspect := (l1 ++ l2 ++ l3).all fun x =>
          x.tier == tierSuspect && x.tier != tierDefinite && x.tier != tierConfirmed &&
          x.kind == precisionKind && x.rule == precisionRule
        let mod1 := ofModule m1
        let mod1Ok := mod1.length == 1 && mod1.all fun (_, ls) => !ls.isEmpty && ls.all (·.tier == tierSuspect)
        !(precGateOk f1) && l1.any (fun x => x.pattern == .narrowLoopAccum && x.fkind == .half) &&
        !(precGateOk f2) && l2.any (fun x => x.pattern == .narrowLoopAccum && x.fkind == .bfloat) &&
        !(precGateOk f3) && l3.any (fun x => x.pattern == .narrowExpInput && x.fkind == .half) &&
        l3.length == 3 && allSuspect && mod1Ok
      | _, _, _ => false
    | _, _, _ => false
  let cleanOk :=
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
  let answerOk :=
    match answer (Json.mkObj [("text", .str sampleBadLL), ("kernel", .str "k_bad")]) with
    | .ok resp =>
      let s := resp.compress
      AIRLean.Verdict.contains s "\"tier\":\"suspect\"" &&
      AIRLean.Verdict.contains s "\"rule\":\"precision-narrowing-lead\"" &&
      AIRLean.Verdict.contains s "\"pattern\":\"narrow-exp-input\"" &&
      !(AIRLean.Verdict.contains s "\"definite\"") &&
      !(AIRLean.Verdict.contains s "\"confirmed\"")
    | .error _ => false
  buggyOk && cleanOk && answerOk

def check (_ : Unit) : Bool := checkDy () && checkRoundoffAndTol () && checkPrecisionLint ()
end SRoundoffPrecision

def checkRoundoffPrecision (_ : Unit) : Bool := SRoundoffPrecision.check ()

-- ============================================================================
-- 17. Abstract Domains (`test_audit256_abstract_domains.py`)
-- ============================================================================
namespace SAbstractDomains
open AIRLean.Symb

private def checkDiffBound (_ : Unit) : Bool :=
  let csSelf : Array DiffConstraint := #[⟨0, 0, -1⟩]
  let selfOk := checkNegCycleB csSelf [0] && (findNegCycle? csSelf == some [0])
  let csTri : Array DiffConstraint := #[⟨0, 1, 2⟩, ⟨1, 2, -5⟩, ⟨2, 0, 2⟩]
  let triCertOk :=
    checkNegCycleB csTri [0, 1, 2] && checkNegCycleB csTri [1, 2, 0] &&
    !(checkNegCycleB csTri []) && !(checkNegCycleB csTri [0, 1]) &&
    !(checkNegCycleB csTri [0, 2, 1]) && !(checkNegCycleB csTri [0, 1, 3])
  let triFound := match findNegCycle? csTri with | some cert => checkNegCycleB csTri cert | none => false
  let csZero : Array DiffConstraint := #[⟨0, 1, -2⟩, ⟨1, 2, 3⟩, ⟨2, 0, -1⟩]
  let zeroOk := !(checkNegCycleB csZero [0, 1, 2]) && (findNegCycle? csZero == none)
  let csDisc : Array DiffConstraint := #[⟨0, 1, 10⟩, ⟨1, 2, 10⟩, ⟨5, 9, 3⟩, ⟨9, 12, -7⟩, ⟨12, 5, 2⟩]
  let discOk := match findNegCycle? csDisc with | some cert => checkNegCycleB csDisc cert | none => false
  let emptyOk := findNegCycle? #[] == none
  selfOk && triCertOk && triFound && zeroOk && discOk && emptyOk

private def checkWIntOps (_ : Unit) : Bool :=
  let allBV4 : List (BitVec 4) := (List.range 16).map (BitVec.ofNat 4)
  let arcs : List (WInt 4) := [
    WInt.bot 4, WInt.top 4, WInt.const 0#4, WInt.const 15#4,
    WInt.mkArc 1#4 4#4, WInt.mkArc 14#4 2#4, WInt.mkArc 6#4 9#4,
    WInt.mkArc 10#4 5#4, WInt.mkArc 0#4 10#4, WInt.mkArc 8#4 2#4
  ]
  let pairChecks := arcs.all fun a => arcs.all fun b =>
    let addOk := allBV4.all fun x => allBV4.all fun y => !(a.memB x && b.memB y) || (a.add b).memB (x + y)
    let subOk := allBV4.all fun x => allBV4.all fun y => !(a.memB x && b.memB y) || (a.sub b).memB (x - y)
    let negOk := allBV4.all fun x => !(a.memB x) || a.neg.memB (-x)
    let joinOk := allBV4.all fun x => (!(a.memB x) || (a.join b).memB x) && (!(b.memB x) || (a.join b).memB x)
    let meetOk := allBV4.all fun x => !(a.memB x && b.memB x) || (a.meet b).memB x
    let exactMeetOk := allBV4.all fun x => ((a.exactMeet b).any fun iv => iv.memB x) == (a.memB x && b.memB x)
    let disjOk := if a.disjointB b then allBV4.all fun x => !(a.memB x && b.memB x) else true
    addOk && subOk && negOk && joinOk && meetOk && exactMeetOk && disjOk
  let a := WInt.mkArc 0#4 10#4; let b := WInt.mkArc 8#4 2#4
  let twoArcOk := (a.exactMeet b).length == 2 && (a.join b).isTop
  let disjTrue := (WInt.mkArc 1#4 4#4).disjointB (WInt.mkArc 6#4 9#4)
  let disjFalse := !((WInt.mkArc 14#4 2#4).disjointB (WInt.mkArc 1#4 4#4))
  let limitOk :=
    (WInt.mkArc 14#4 2#4).crossUnsignedLimitB && !((WInt.mkArc 14#4 2#4).crossSignedLimitB) &&
    (WInt.mkArc 6#4 9#4).crossSignedLimitB && !((WInt.mkArc 6#4 9#4).crossUnsignedLimitB) &&
    !((WInt.mkArc 8#4 7#4).crossSignedLimitB) && (WInt.mkArc 8#4 7#4).crossUnsignedLimitB
  let w8Add := (WInt.mkArc 250#8 255#8).add (WInt.mkArc 4#8 6#8)
  let w8Ok := !w8Add.isTop && w8Add.start == 254#8 && w8Add.stop == 5#8
  pairChecks && twoArcOk && disjTrue && disjFalse && limitOk && w8Ok

private def checkCongruence (_ : Unit) : Bool :=
  let c4_1 : Congruence := ⟨4, 1, false⟩
  let c4_3 : Congruence := ⟨4, 3, false⟩
  let c6_2 : Congruence := ⟨6, 2, false⟩
  let cSing3 : Congruence := Congruence.const 3
  let cSing5 : Congruence := Congruence.const 5
  let arithOk :=
    c4_1.add c4_3 == ⟨4, 0, false⟩ && c4_1.sub c4_3 == ⟨4, 2, false⟩ &&
    c4_1.add c6_2 == ⟨2, 1, false⟩ && c4_1.mul c4_3 == ⟨4, 3, false⟩ &&
    (⟨4, 2, false⟩ : Congruence).mul ⟨4, 2, false⟩ == ⟨8, 4, false⟩ &&
    cSing3.mul c4_1 == ⟨12, 3, false⟩ && cSing5.sub cSing3 == Congruence.const 2 &&
    cSing3.sub cSing5 == Congruence.top && c4_1.join c4_3 == ⟨2, 1, false⟩ &&
    cSing3.join (Congruence.const 7) == ⟨4, 3, false⟩
  let disjOk :=
    c4_1.disjointB c4_3 && c4_1.disjointB c6_2 && !(c4_1.disjointB ⟨6, 3, false⟩) &&
    cSing3.disjointB cSing5 && !(cSing3.disjointB cSing3)
  let r1 := ({ lo := 2, hi := 12, cong := ⟨4, 1, false⟩, isBot := false } : IntervalCongruence).reduce
  let rNeg := ({ lo := -6, hi := -2, cong := ⟨4, 1, false⟩, isBot := false } : IntervalCongruence).reduce
  let rSing := ({ lo := 4, hi := 7, cong := ⟨4, 1, false⟩, isBot := false } : IntervalCongruence).reduce
  let rUnsat := ({ lo := 2, hi := 4, cong := ⟨4, 1, false⟩, isBot := false } : IntervalCongruence).reduce
  let rSingUnsat := ({ lo := 10, hi := 20, cong := Congruence.const 5, isBot := false } : IntervalCongruence).reduce
  let grangerOk :=
    !r1.isBot && r1.lo == 5 && r1.hi == 9 &&
    !rNeg.isBot && rNeg.lo == -3 && rNeg.hi == -3 &&
    !rSing.isBot && rSing.lo == 5 && rSing.hi == 5 && rSing.cong == Congruence.const 5 &&
    rUnsat.isBot && rSingUnsat.isBot
  let pow2Set : List Nat := [1, 2, 4, 8, 16, 32, 64]
  let pow2Ok := (List.range 66).all fun n => isPow2B n == pow2Set.contains n
  let log2Ok := exactLog2? 0 == none && exactLog2? 1 == some 0 && exactLog2? 32 == some 5 && exactLog2? 48 == none
  let absOk :=
    Pow2Abs.ofNat 16 == Pow2Abs.exact 4 &&
    (Pow2Abs.exact 3).mul (Pow2Abs.exact 5) == Pow2Abs.exact 8 &&
    (Pow2Abs.exact 3).join (Pow2Abs.exact 5) == Pow2Abs.anyPow2 &&
    (Pow2Abs.exact 4).join (Pow2Abs.exact 4) == Pow2Abs.exact 4
  let strideOk :=
    (StrideMod.toCongruence 4 1).disjointB (StrideMod.toCongruence 8 3) &&
    !((StrideMod.toCongruence 4 1).disjointB (StrideMod.toCongruence 8 5))
  arithOk && disjOk && grangerOk && pow2Ok && log2Ok && absOk && strideOk

def check (_ : Unit) : Bool := checkDiffBound () && checkWIntOps () && checkCongruence ()
end SAbstractDomains

def checkAbstractDomains (_ : Unit) : Bool := SAbstractDomains.check ()

-- ============================================================================
-- 18. Checkers & Corollaries (`test_audit256_checkers_corollaries.py`)
-- ============================================================================
namespace SCheckersCorollaries
open AIRLean.IR AIRLean.Prove AIRLean.Overflow AIRLean.Verdict.FeatureCheck

private def allOps : List IntRedOp :=
  [.add, .mul, .and, .or, .xor, .umin, .umax, .smin, .smax]

private def sampleGrid (w : Nat) (i j : Nat) : BitVec w :=
  BitVec.ofNat w ((i * 37 + j * 13 + 7) ^^^ (i * j * 5))

private def checkMat {n : Nat} (T : (Fin n → Fin n → Nat) → (Fin n → Fin n → Nat)) : Bool :=
  let M : Fin n → Fin n → Nat := fun r c => r.val * 100 + c.val
  let MT := T M
  let MTT := T MT
  let idxs := List.finRange n
  idxs.all fun r => idxs.all fun c => MT r c == M c r && MTT r c == M r c

private def checkFoldExt (_ : Unit) : Bool :=
  let dblOk := ([8, 16, 32] : List Nat).all fun w => allOps.all fun op =>
    let f := sampleGrid w
    let lhs := doubleFoldBV op w 5 7 f
    let rhs := doubleFoldBV op w 7 5 (fun j i => f i j)
    let flat := foldBV op (op.ident w) ((List.range 5).flatMap fun i => (List.range 7).map fun j => f i j)
    let emptyOk := doubleFoldBV op w 0 4 f == op.ident w && doubleFoldBV op w 4 0 f == op.ident w
    lhs == rhs && lhs == flat && emptyOk
  let transOk :=
    checkMat (transpose4x4 (α := Nat)) && checkMat (transpose8x8 (α := Nat)) &&
    checkMat (transposeWxW 4 (α := Nat)) && checkMat (transposeWxW 8 (α := Nat)) &&
    checkMat (transposeWxW 5 (α := Nat))
  dblOk && transOk

private def checkAtomicSlots (_ : Unit) : Bool :=
  let init : BitVec 32 := 0xFFFFFFF0#32
  let (fin, rets) := runFetchAddSeq init (List.replicate 16 4)
  let (_, varRets) := runFetchAddSeq (0#16) [1, 3, 2, 5, 7, 11]
  let fetchOk :=
    fin == init + BitVec.ofNat 32 64 && rets.length == 16 && rets.eraseDups.length == 16 &&
    varRets.length == 6 && varRets.eraseDups.length == 6
  let trace : List (CasStep Nat Nat) :=
    [.cas 0 0 10, .cas 1 0 11, .otherWrite 99, .cas 2 0 12, .cas 3 0 13]
  let casOk := casWinners 0 trace == [(0, 0)] && casWinners 5 trace == []
  let rclassOk :=
    rclassCompatibleB [] && rclassCompatibleB [.add, .add, .add] && rclassCompatibleB [.smax, .smax] &&
    !rclassCompatibleB [.plain] && !rclassCompatibleB [.add, .or] && !rclassCompatibleB [.umin, .smin] &&
    freeKeyB [(0, .plain), (0, .plain)] && !freeKeyB [(0, .plain), (1, .plain)] &&
    freeKeyB [(0, .add), (1, .add), (2, .add)] && !freeKeyB [(0, .add), (1, .xor)]
  let r0 : ORun := { base := 10, stride := 4, count := 0 }
  let rZeroStride : ORun := { base := 7, stride := 0, count := 3 }
  let rStrided : ORun := { base := 16, stride := 4, count := 5 }
  let o1 := ([0, 4, 8, 12, 16] : List Nat).foldl Offs.pushSingle Offs.empty
  let o2 := o1.pushRun { base := 20, stride := 4, count := 3 }
  let o3 := o2.pushRun { base := 100, stride := 8, count := 3 }
  let offsOk :=
    !r0.contains 10 && rZeroStride.contains 7 && !rZeroStride.contains 8 &&
    (List.range 64).all (fun x => rStrided.contains x == rStrided.expand.contains x) &&
    o1.revRuns.length == 1 && o1.expand == [0, 4, 8, 12, 16] &&
    o2.revRuns.length == 1 && o2.expand == [0, 4, 8, 12, 16, 20, 24, 28] &&
    o3.revRuns.length == 2 && o3.expand == [0, 4, 8, 12, 16, 20, 24, 28, 100, 108, 116] &&
    o3.contains 24 && o3.contains 108 && !o3.contains 26 && !o3.contains 104
  fetchOk && casOk && rclassOk && offsOk

private def checkShiftAlign (_ : Unit) : Bool :=
  let shiftOk :=
    !shiftCountOobB 32 (0#32) && !shiftCountOobB 32 (31#32) &&
    shiftCountOobB 32 (32#32) && shiftCountOobB 32 (63#32) &&
    shiftCountOobB 16 (16#16) && !shiftCountOobB 16 (15#16)
  let shiftMod : Module := {
    functions := [{
      name := "k_shift", ret := .void
      params := [{ ty := .int 32, name := "x" }, { ty := .int 16, name := "y" }]
      blocks := #[{
        label := "entry"
        instrs := #[
          { res := some "ok1", ty := .int 32, op := .bin .shl (.local "x" (.int 32)) (.int (.int 32) 31), line := 10 },
          { res := some "bad1", ty := .int 32, op := .bin .shl (.local "x" (.int 32)) (.int (.int 32) 32), line := 11 },
          { res := some "bad2", ty := .int 16, op := .bin .ashr (.local "y" (.int 16)) (.int (.int 16) (-1)), line := 12 },
          { res := none, ty := .void, op := .ret none, line := 13 }
        ]
      }]
    }]
  }
  let sLeads := scanShiftCountLeads shiftMod
  let shiftScanOk := sLeads.length == 2 && sLeads.all (fun l => l.tier == "SUSPECT") && (sLeads.map (·.line)) == [11, 12]
  let loopWrapOk :=
    loopCounterCanWrap32B 2147483647 256 && !loopCounterCanWrap32B 2147483392 256 &&
    loopCounterCanWrap32B 2147483393 256 && !loopCounterCanWrap32B 0 256 &&
    !loopCounterCanWrap32B 2147483647 0 && !loopCounterCanWrap32B 1000000 256
  let alignOk :=
    !alignOkB 0 0 && alignOkB 0 4 && alignOkB 16 4 && !alignOkB 18 4 &&
    sliceAlignOkB 16 12 4 && !sliceAlignOkB 16 2 4
  let cBuf : BufferBinding := { slot := 0, base := 100, size := 64, isConst := true }
  let mOverlap : BufferBinding := { slot := 1, base := 132, size := 64, isConst := false }
  let mDisjoint : BufferBinding := { slot := 2, base := 164, size := 64, isConst := false }
  let cOverlap : BufferBinding := { slot := 3, base := 120, size := 32, isConst := true }
  let mEmpty : BufferBinding := { slot := 4, base := 120, size := 0, isConst := false }
  let constMutOk :=
    constMutOverlapB cBuf mOverlap && constMutOverlapB mOverlap cBuf &&
    !constMutOverlapB cBuf mDisjoint && !constMutOverlapB cBuf cOverlap &&
    !constMutOverlapB cBuf mEmpty &&
    (checkConstMutBindings [cBuf, mOverlap, mDisjoint, cOverlap, mEmpty]).length == 2
  let atomicMod : Module := {
    functions := [{
      name := "k_atomic", ret := .void, params := []
      blocks := #[{
        label := "entry"
        instrs := #[
          { res := some "r0", ty := .int 32, op := .atomicrmw .add (.local "priv" (.ptr (.int 32) 0)) (.int (.int 32) 1) .monotonic, line := 20 },
          { res := some "r1", ty := .int 32, op := .call "air.atomic.fetch_add.i32" .void [.local "priv" (.ptr (.int 32) 0), .int (.int 32) 1, .int (.int 32) 2] [], line := 21 },
          { res := some "r2", ty := .int 32, op := .atomicrmw .add (.local "dev" (.ptr (.int 32) 1)) (.int (.int 32) 1) .monotonic, line := 22 },
          { res := some "r3", ty := .int 32, op := .atomicrmw .add (.local "tg" (.ptr (.int 32) 3)) (.int (.int 32) 1) .monotonic, line := 23 },
          { res := none, ty := .void, op := .ret none, line := 24 }
        ]
      }]
    }]
  }
  let aLeads := scanPrivateScopedAtomics atomicMod
  let privAtomicOk :=
    privateScopedAtomicB 0 1 && privateScopedAtomicB 0 2 && !privateScopedAtomicB 0 0 &&
    !privateScopedAtomicB 1 1 && !privateScopedAtomicB 3 2 &&
    aLeads.length == 2 && aLeads.all (fun l => l.tier == "SUSPECT") && (aLeads.map (·.line)) == [20, 21]
  shiftOk && shiftScanOk && loopWrapOk && alignOk && constMutOk && privAtomicOk

private def checkFeatureMatrix (_ : Unit) : Bool :=
  let cleanMod : Module := {
    kernels := [{
      name := "k_clean"
      args := [
        { index := 0, kind := .buffer, addressSpace := some 1 },
        { index := 1, kind := .threadgroup, addressSpace := some 3 },
        { index := 2, kind := .builtin, builtin := some "air.thread_position_in_grid" }
      ]
    }]
    functions := [{
      name := "k_clean", ret := .void
      params := [
        { ty := .ptr (.float .float) 1, name := "out" },
        { ty := .ptr (.float .float) 3, name := "smem" },
        { ty := .int 32, name := "tid" }
      ]
      blocks := #[{
        label := "entry"
        instrs := #[
          { res := some "v", ty := .float .float, op := .load (.float .float) (.local "smem" (.ptr (.float .float) 3)) (some 4), line := 1 },
          { res := none, ty := .void, op := .store (.local "v" (.float .float)) (.local "out" (.ptr (.float .float) 1)) (some 4), line := 2 },
          { res := none, ty := .void, op := .ret none, line := 3 }
        ]
      }]
    }]
  }
  let fastExpMod : Module := {
    functions := [{
      name := "k_exp", ret := .void, params := [{ ty := .float .float, name := "x" }]
      blocks := #[{
        label := "entry"
        instrs := #[
          { res := some "y", ty := .float .float, op := .call "air.fast_exp.f32" (.func (.float .float) [.float .float] false) [.local "x" (.float .float)] [], line := 5 },
          { res := none, ty := .void, op := .ret none, line := 6 }
        ]
      }]
    }]
  }
  let indirectMod : Module := {
    functions := [{
      name := "k_ind", ret := .void, params := []
      blocks := #[{
        label := "entry"
        instrs := #[
          { res := none, ty := .void, op := .call "%fp" (.func .void [] false) [] [], line := 7 },
          { res := none, ty := .void, op := .ret none, line := 8 }
        ]
      }]
    }]
  }
  let closureAsMod : Module := { globals := [{ name := "g_closure", ty := .int 32, as := 8, init := none, isConst := false }] }
  let inlineAsmMod : Module := {
    functions := [{
      name := "k_asm", ret := .void, params := []
      blocks := #[{
        label := "entry"
        instrs := #[
          { res := none, ty := .void, op := .call "asm" (.func .void [] false) [] [], line := 9 },
          { res := none, ty := .void, op := .ret none, line := 10 }
        ]
      }]
    }]
  }
  let inttoptrMod : Module := {
    functions := [{
      name := "k_i2p", ret := .void, params := [{ ty := .int 64, name := "raw" }]
      blocks := #[{
        label := "entry"
        instrs := #[
          { res := some "p", ty := .ptr (.int 32) 1, op := .cast .inttoptr (.local "raw" (.int 64)) (.ptr (.int 32) 1), line := 11 },
          { res := none, ty := .void, op := .ret none, line := 12 }
        ]
      }]
    }]
  }
  let sClean := checkModuleFeatures cleanMod
  let sExp := checkModuleFeatures fastExpMod
  let sInd := checkModuleFeatures indirectMod
  let sAs := checkModuleFeatures closureAsMod
  let sAsm := checkModuleFeatures inlineAsmMod
  let sI2p := checkModuleFeatures inttoptrMod
  (isClean cleanMod && sClean.allSupported && sClean.disqualifiers.isEmpty) &&
  (sExp.stageB && sExp.overflow && sExp.nan && !sExp.prove && !sExp.stageC && !sExp.allSupported && !sExp.disqualifiers.isEmpty) &&
  (!sInd.stageB && !sInd.stageC && !sInd.prove && !sInd.overflow && !sInd.nan && !sInd.disqualifiers.isEmpty) &&
  (!sAs.stageB && !sAs.prove && !sAs.allSupported && !sAs.disqualifiers.isEmpty) &&
  (!sAsm.stageB && !sAsm.prove && !sAsm.allSupported && !sAsm.disqualifiers.isEmpty) &&
  (sI2p.stageB && sI2p.nan && !sI2p.prove && !sI2p.stageC && !sI2p.overflow && !sI2p.disqualifiers.isEmpty)

def check (_ : Unit) : Bool := checkFoldExt () && checkAtomicSlots () && checkShiftAlign () && checkFeatureMatrix ()
end SCheckersCorollaries

def checkCheckersCorollaries (_ : Unit) : Bool := SCheckersCorollaries.check ()

-- ============================================================================
-- 19. Prove Trust, P0-5..P0-9 & T1-bug4 (`test_audit256_prove_trust.py`)
-- ============================================================================
namespace SProveTrust
open Lean AIRLean.IR AIRLean.Prove AIRLean.Prove.RealBridge AIRLean.Prove.RedundantBarrier
open AIRLean.Symb AIRLean.Sem.Group AIRLean.Verdict AIRLean.Verdict.Assumptions AIRLean.Verdict.Trust
open AIRLean.Cmd.ProveCheck

private def checkP05 (_ : Unit) : Bool :=
  let etaOk :=
    Dy.appleRoundEta .bfloat false == Dy.ftzTau .bfloat &&
    Dy.appleRoundEta .bfloat true == Dy.ftzTau .bfloat &&
    Dy.appleRoundEta .half false == Dy.subnormalEta .half &&
    Dy.appleRoundEta .half true == Dy.subnormalEta .half &&
    Dy.appleRoundEta .float false == Dy.subnormalEta .float &&
    Dy.appleRoundEta .float true == Dy.ftzTau .float
  let safeHalf := DyEst.var (Dy.ofInt 0) (Dy.ofInt 65504)
  let ovfHalf := DyEst.var (Dy.ofInt 0) (Dy.ofInt 65520)
  let checkedOk :=
    (Dy.rneOverflow .half).toRat == (65520 : Rat) &&
    (safeHalf.roundFmtChecked? .half false).isSome && (ovfHalf.roundFmtChecked? .half false).isNone
  let x := DyEst.var (Dy.ofInt 1) (Dy.ofInt 4)
  let fmaBf := x.fmaRoundFmt .bfloat false
  let singleBf := x.roundFmt .bfloat true
  let fmaOk :=
    singleBf.relErr.ltB fmaBf.relErr && (x.fmaRoundFmtChecked? .bfloat false).isSome &&
    ((DyEst.var (Dy.ofInt 0) (Dy.rneOverflow .float)).fmaRoundFmtChecked? .bfloat false).isNone
  let posNormal := DyEst.var (Dy.ofInt 1) (Dy.ofInt 2)
  let nearZero := DyEst.var (Dy.ofInt (-1)) (Dy.ofInt 1)
  let flushOk :=
    posNormal.subnormalFreeB .float && (posNormal.flushInput .float true).absErr == Dy.zero &&
    !(nearZero.subnormalFreeB .float) && (nearZero.flushInput .float true).absErr == Dy.ftzTau .float &&
    (nearZero.flushInput .half true).absErr == Dy.zero
  let addEtaOk :=
    (x.roundAddFmt .float false).absErr == Dy.zero && (x.roundAddFmt .half true).absErr == Dy.zero &&
    (x.roundAddFmt .float true).absErr == Dy.ftzTau .float && (x.roundAddFmt .bfloat false).absErr == Dy.ftzTau .bfloat
  let brA := DyEst.var (Dy.ofInt 0) (Dy.ofInt 1)
  let brB := DyEst.var (Dy.ofInt 10) (Dy.ofInt 11)
  let selStable := DyEst.select brA brB true
  let selUnstable := DyEst.select brA brB false
  let selectOk := selStable.absErr == Dy.zero && (Dy.ofInt 11).leB selUnstable.absErr
  let sA := DyEst.var (Dy.ofInt 2) (Dy.ofInt 3)
  let sB := DyEst.var (Dy.ofInt 2) (Dy.ofInt 3)
  let noisyA : DyEst := { lo := Dy.ofInt 2, hi := Dy.ofInt 3, absErr := Dy.ofInt 3, relErr := Dy.zero }
  let sterbOk :=
    DyEst.sterbenzExactB sA sB .float false && DyEst.sterbenzExactB sA sB .half true &&
    !(DyEst.sterbenzExactB sA sB .float true) && !(DyEst.sterbenzExactB sA sB .bfloat false) &&
    !(DyEst.sterbenzExactB noisyA sB .float false) && (DyEst.subRoundFmt sA sB .float false).relErr == Dy.zero
  let itofOk :=
    Dy.intToFloatCanOverflow 16 .half && !(Dy.intToFloatCanOverflow 15 .half) &&
    !(Dy.intToFloatCanOverflow 64 .float) && Dy.intToFloatCanOverflow 128 .float &&
    !(Dy.intToFloatCanOverflow 1023 .double) && Dy.intToFloatCanOverflow 1024 .double
  etaOk && checkedOk && fmaOk && flushOk && addEtaOk && selectOk && sterbOk && itofOk

private def checkP06 (_ : Unit) : Bool := Id.run do
  let keyOk :=
    (AtomKey.fuelLimit false 7 != AtomKey.fuelLimit true 7) &&
    (transcendentalAtomKey "air.exp" [] != transcendentalAtomKey "air.fast_exp" []) &&
    (transcendentalAtomKey "air.exp2" [] != transcendentalAtomKey "air.fast_exp2" []) &&
    (transcendentalAtomKey "air.rsqrt" [] != transcendentalAtomKey "air.fast_rsqrt" [])
  let qnan32 : Nat := 0x7fc00000
  let dEmpty : Dag := {}
  let nanFail := match dagToExpReal? dEmpty (.imm qnan32) (some .float) with
    | .error _ => !(dagIdealRealEquivB dEmpty (.imm qnan32) dEmpty (.imm qnan32) (some .float))
    | .ok _ => false
  let danglingFail := match dagToExpReal? dEmpty (.node 99) (some .float) with
    | .error _ => !(dagIdealRealEquivB dEmpty (.node 99) dEmpty (.node 99) (some .float))
    | .ok _ => false
  let fuelFail := match dagToExpRealAux dEmpty false 0 (some .float) {} {} (.imm 0) with
    | .error _ => true | .ok _ => false
  let mut dDia : Dag := {}
  let (d0, inp) := dDia.inputByte ⟨1, 0, 0⟩
  dDia := d0
  let mut cur := inp
  for _ in [0:24] do
    let (dNext, nxt) := dDia.opaque (.fbin .add .float false) cur cur
    dDia := dNext
    cur := nxt
  let memoOk := match dagToExpReal? dDia cur (some .float) with | .ok _ => true | .error _ => false
  let x0 := ExpRealExpr.var 0; let x1 := ExpRealExpr.var 1
  let m1 := ExpRealExpr.var 2; let m2 := ExpRealExpr.var 3
  let rFold1 : ExpRat := ⟨ExpPoly.const 1, (ExpPoly.const 2).mul (ExpPoly.mkExp (ExpPoly.var 0))⟩
  let rFold2 : ExpRat := ⟨(ExpPoly.const (1 / 2)).mul (ExpPoly.mkExp (ExpPoly.var 0).neg), ExpPoly.const 1⟩
  let smNum1 := ExpPoly.ofExpr (.exp (.sub x0 m1))
  let smDen1 := ExpPoly.ofExpr (.add (.exp (.sub x0 m1)) (.exp (.sub x1 m1)))
  let smNum2 := ExpPoly.ofExpr (.exp (.sub x0 m2))
  let smDen2 := ExpPoly.ofExpr (.add (.exp (.sub x0 m2)) (.exp (.sub x1 m2)))
  let smBadNum2 := ExpPoly.ofExpr (.exp (.sub x1 m2))
  let rZero : ExpRat := ⟨ExpPoly.const 1, ExpPoly.zero⟩
  let expRatOk :=
    expRatEquivB rFold1 rFold2 && (smDen1.monoQuotient? smDen2).isSome &&
    expRatEquivB ⟨smNum1, smDen1⟩ ⟨smNum2, smDen2⟩ &&
    !(expRatEquivB ⟨smNum1, smDen1⟩ ⟨smBadNum2, smDen2⟩) &&
    !(expRatEquivB rZero rZero)
  let la := LatticeExpr.leaf x0; let lb := LatticeExpr.leaf x1; let lc := LatticeExpr.leaf m1
  let maxTree1 := LatticeExpr.bin .fmax (.bin .fmax la lb) lc
  let maxTree2 := LatticeExpr.bin .fmax lc (.bin .fmax lb (.bin .fmax la la))
  let minTree1 := LatticeExpr.bin .fmin la (.bin .fmin lb lc)
  let minTree2 := LatticeExpr.bin .fmin (.bin .fmin lc lb) la
  let dm1 : Dag := {}
  let (dm1, da1) := dm1.inputByte ⟨1, 0, 0⟩; let (dm1, db1) := dm1.inputByte ⟨1, 0, 1⟩
  let (dm1, dc1) := dm1.inputByte ⟨1, 0, 2⟩
  let (dm1, dab1) := dm1.opaque (.fminmax true .float false) da1 db1
  let (dm1, dabc1) := dm1.opaque (.fminmax true .float false) dab1 dc1
  let dm2 : Dag := {}
  let (dm2, da2) := dm2.inputByte ⟨1, 0, 0⟩; let (dm2, db2) := dm2.inputByte ⟨1, 0, 1⟩
  let (dm2, dc2) := dm2.inputByte ⟨1, 0, 2⟩
  let (dm2, dcb2) := dm2.opaque (.fminmax true .float false) dc2 db2
  let (dm2, daa2) := dm2.opaque (.fminmax true .float false) da2 da2
  let (dm2, dabc2) := dm2.opaque (.fminmax true .float false) dcb2 daa2
  let aciOk :=
    latticeEquivB .fmax maxTree1 maxTree2 && latticeEquivB .fmin minTree1 minTree2 &&
    !(latticeEquivB .fmax maxTree1 (.bin .fmax la lb)) &&
    dagIdealRealEquivB dm1 dabc1 dm2 dabc2 (some .float)
  let seeds := ProveCheck.defaultExpSeeds 8
  let eExpA := ExpRealExpr.exp x0; let eExpB := ExpRealExpr.exp x1
  let eExp2A := ExpRealExpr.exp2 x0; let eExp2B := ExpRealExpr.exp2 x1
  let eSoftL := ExpRealExpr.mul (.exp (.sub x0 m1)) (.exp (.sub m1 m2))
  let eSoftR := ExpRealExpr.exp (.sub x0 m2)
  let eExpSq := ExpRealExpr.mul eExpA eExpA
  let eLin := ExpRealExpr.sub (.mul (.const 2) eExpA) (.const 1)
  let szOk :=
    (schwartzZippelRefuteExpDualB eExpA eExpB seeds).isSome &&
    (schwartzZippelRefuteExpDualB eExp2A eExp2B seeds).isSome &&
    (schwartzZippelRefuteExpDualB eExpA eExp2A seeds).isSome &&
    (schwartzZippelRefuteExpDualB eExpSq eLin seeds).isSome &&
    (schwartzZippelRefuteExpDualB eSoftL eSoftR seeds).isNone
  return keyOk && nanFail && danglingFail && fuelFail && memoOk && expRatOk && aciOk && szOk

private def mkSum (l : Loc) (ws : Array (Loc × Arg)) : TSum :=
  { endAt := .done, th := default, writes := ws, reads := {},
    wset := ({} : Std.HashSet Loc).insert l,
    wcond := ({} : Std.HashMap Loc Arg).insert l (.imm 1),
    rcond := {}, regions := #[], obls := #[] }

private def checkP08AndT1Bug4 (_ : Unit) : Bool :=
  let l : Loc := ⟨1, 0, 0⟩
  let sUnique := mkSum l #[(l, .imm 7), (l, .imm 7)]
  let sConflict := mkSum l #[(l, .imm 5), (l, .imm 7)]
  let sOther := mkSum l #[(l, .imm 7)]
  let mapOk :=
    (writeValMap sUnique).get? l == some (some (Arg.imm 7)) &&
    (writeValMap sConflict).get? l == some none &&
    ((writeValMap sConflict).get? l).join == none
  let d : Dag := {}
  let okSame := match (benignRaceCheck #[sUnique, sOther]).run d with
    | .ok (obls, _) => obls.isEmpty | .error _ => false
  let rejConflict := match (benignRaceCheck #[sConflict, sOther]).run d with
    | .error _ => true | .ok _ => false

  let mkLoc (sp al off : Nat) : Loc := { space := sp, alloc := al, off := off }
  let e1DynW : IntervalFp := #[{ writeRegions := [(3, 0)] }, {}]
  let e2Read : IntervalFp := #[{}, { reads := [mkLoc 3 0 8] }]
  let e2Write : IntervalFp := #[{}, { writes := [mkLoc 3 0 8] }]
  let e2RegR : IntervalFp := #[{}, { regions := [(3, 0)] }]
  let e2RegW : IntervalFp := #[{}, { writeRegions := [(3, 0)] }]
  let e2Other : IntervalFp := #[{}, { reads := [mkLoc 3 1 0], writeRegions := [(3, 1)] }]
  let dynOk :=
    !(barrierRedundantB e1DynW e2Read) && !(barrierRedundantB e1DynW e2Write) &&
    !(barrierRedundantB e1DynW e2RegR) && !(barrierRedundantB e1DynW e2RegW) &&
    barrierRedundantB e1DynW e2Other
  let e1Dev : IntervalFp := #[{ writes := [mkLoc 1 0 0] }, {}]
  let e2Dev : IntervalFp := #[{}, { reads := [mkLoc 1 0 0] }]
  let spaceOk :=
    !(barrierRedundantB e1Dev e2Dev) &&
    barrierRedundantForSpaceB (memFlagsMatchSpace 2) e1Dev e2Dev &&
    !(barrierRedundantForSpaceB (memFlagsMatchSpace 1) e1Dev e2Dev) &&
    !(barrierRedundantForSpaceB (memFlagsMatchSpace 3) e1Dev e2Dev) &&
    (barrierRedundantForSpaceB (fun _ => true) e1Dev e2Dev == barrierRedundantB e1Dev e2Dev)
  mapOk && okSame && rejConflict && dynOk && spaceOk

private def checkP09 (_ : Unit) : Bool :=
  let regOk :=
    Assumptions.registry.length == 25 &&
    Assumptions.isKnown "A-OPAQUE-POINTWISE" &&
    (TriggerState.violated.toJson == Json.str "violated")
  let trIdeal := Trust.forFinding "prove" "equiv" "ideal-real"
  let trExact := Trust.forFinding "prove" "prove" "prove"
  let proveClaim : Seal.Claim := {
    source := "prove", kind := "equiv", tier := Seal.DEFINITE,
    kernel := "k", line := none, rule := "ideal-real", observed := "", hasThread := false
  }
  let proveArmOk :=
    trIdeal.decider == "proveCheck" && trIdeal.assumptions.contains "A-IDEAL-REAL" &&
    trIdeal.assumptions.contains "A-PROVE-DISJOINT-BUFS" &&
    trIdeal.assumptions.contains "A-OPAQUE-POINTWISE" &&
    trExact.decider == "proveCheck" && trExact.assumptions.contains "A-PROVE-DISJOINT-BUFS" &&
    trExact.assumptions.contains "A-OPAQUE-POINTWISE" &&
    Seal.allowed proveClaim == [("proveCheck", "prove")]
  let rfAliased : RuntimeFacts := { aliasedBuffers := true, multiBackingBufs := true }
  let rfSingle : RuntimeFacts := { aliasedBuffers := false, multiBackingBufs := false }
  let rfMulti : RuntimeFacts := { aliasedBuffers := false, multiBackingBufs := true }
  let trViolated := Trust.forFindingWith "prove" "equiv" "ideal-real" false (some rfAliased)
  let fDef : Finding := {
    kind := "equiv", tier := DEFINITE, kernel := "k", message := "m", origin := "",
    address := .null, thread := .null, otherThread := .null,
    details := Json.mkObj [("trust", trViolated.toJson)]
  }
  let fConf : Finding := { fDef with tier := CONFIRMED }
  let violatedOk :=
    Trust.refineOne rfAliased "A-PROVE-DISJOINT-BUFS" .triggered == TriggerState.violated &&
    Trust.refineOne rfSingle "A-PROVE-DISJOINT-BUFS" .triggered == TriggerState.notApplicable &&
    Trust.refineOne rfMulti "A-PROVE-DISJOINT-BUFS" .triggered == TriggerState.triggered &&
    Trust.gateTier trViolated CONFIRMED == SUSPECT &&
    Trust.gateTier trViolated DEFINITE == SUSPECT &&
    assumptionGate fDef trViolated.assumptionStates == (true, SUSPECT) &&
    assumptionGate fConf trViolated.assumptionStates == (true, SUSPECT) &&
    assumptionGateJson fDef == (true, SUSPECT) &&
    assumptionGateJson fConf == (true, SUSPECT)
  let bA : Buf := { slot := 0, name := "a", ty := .int 32 false, count := 1 }
  let bOut : Buf := { slot := 1, name := "out", ty := .int 32 false, count := 1 }
  let spTwoWithAlias : Spec := { bufs := #[bA, bOut], aliases := [("out_view", "out", 0)] }
  let spOneWithView : Spec := { bufs := #[bA, bOut], aliases := [("out", "a", 0)] }
  let backingOk :=
    (ProveCheck.backingBufs spTwoWithAlias).size == 2 &&
    !(ProveCheck.assumptionFields spTwoWithAlias).isEmpty &&
    (ProveCheck.backingBufs spOneWithView).size == 1 &&
    (ProveCheck.assumptionFields spOneWithView).isEmpty
  regOk && proveArmOk && violatedOk && backingOk

def check (_ : Unit) : Bool := checkP05 () && checkP06 () && checkP08AndT1Bug4 () && checkP09 ()
end SProveTrust

def checkProveTrust (_ : Unit) : Bool := SProveTrust.check ()

-- ============================================================================
-- 20. RoundoffExt & RoundoffBridge (`test_audit256_roundoff_ext.py`)
-- ============================================================================
namespace SRoundoffExt
open AIRLean.Prove AIRLean.IR AIRLean.Sem

private def checkDyAffine (_ : Unit) : Bool :=
  let x := DyAffine.var 0 (Dy.ofInt (-1)) (Dy.ofInt 1)
  let y := DyAffine.var 1 (Dy.ofInt 2) (Dy.ofInt 6)
  let z := DyAffine.var 0 (Dy.ofInt 0) (Dy.ofInt 2)
  let diffXX := x.sub x
  let selfCancelOk :=
    diffXX.x0.toRat == (0 : Rat) && diffXX.noise.isEmpty && diffXX.rem == Dy.zero &&
    diffXX.toInterval.1.toRat == (0 : Rat) && diffXX.toInterval.2.toRat == (0 : Rat)
  let cancelXY := (x.add y).sub x
  let corrCancelOk :=
    cancelXY.toInterval.1.toRat == (2 : Rat) && cancelXY.toInterval.2.toRat == (6 : Rat) &&
    cancelXY.noise.length == 1
  let xSq := x.mul x
  let diagUnitOk :=
    xSq.x0.toRat == (1 / 2 : Rat) && xSq.rem.toRat == (1 / 2 : Rat) && xSq.noise.isEmpty &&
    xSq.toInterval.1.toRat == (0 : Rat) && xSq.toInterval.2.toRat == (1 : Rat)
  let zSq := z.mul z
  let diagShiftOk :=
    zSq.x0.toRat == (3 / 2 : Rat) && zSq.rem.toRat == (1 / 2 : Rat) &&
    zSq.toInterval.1.toRat == (-1 : Rat) && zSq.toInterval.2.toRat == (4 : Rat)
  let w := DyAffine.var 2 (Dy.ofInt (-1)) (Dy.ofInt 1)
  let xw := x.mul w
  let offDiagOk :=
    xw.x0.toRat == (0 : Rat) && xw.rem.toRat == (1 : Rat) &&
    xw.toInterval.1.toRat == (-1 : Rat) && xw.toInterval.2.toRat == (1 : Rat)
  let negY := y.neg
  let negOk := negY.toInterval.1.toRat == (-6 : Rat) && negY.toInterval.2.toRat == (-2 : Rat)
  let c3 := DyAffine.const (Dy.ofInt 3)
  let constOk := c3.toInterval.1.toRat == (3 : Rat) && c3.toInterval.2.toRat == (3 : Rat)
  selfCancelOk && corrCancelOk && diagUnitOk && diagShiftOk && offDiagOk && negOk && constOk

private def checkInvDivSqrt (_ : Unit) : Bool :=
  let pos := DyEst.var (Dy.ofInt 2) (Dy.ofInt 4)
  let invPosOk := match pos.inv? 32 with
    | some e =>
      e.lo.leB ⟨1, -2⟩ && (⟨1, -2⟩ : Dy).leB e.lo &&
      e.hi.leB ⟨1, -1⟩ && (⟨1, -1⟩ : Dy).leB e.hi &&
      e.absErr.toRat == (0 : Rat) && e.relErr.toRat == (0 : Rat)
    | none => false
  let neg := DyEst.var (Dy.ofInt (-4)) (Dy.ofInt (-2))
  let invNegOk := match neg.inv? 32 with
    | some e => e.lo.toRat == (-1 / 2 : Rat) && e.hi.toRat == (-1 / 4 : Rat) | none => false
  let straddle := DyEst.var (Dy.ofInt (-1)) (Dy.ofInt 1)
  let touchZero := DyEst.var Dy.zero (Dy.ofInt 2)
  let noisyZero : DyEst := { lo := ⟨1, -4⟩, hi := Dy.one, absErr := ⟨1, -3⟩, relErr := Dy.zero }
  let invFailClosed := straddle.inv?.isNone && touchZero.inv?.isNone && noisyZero.inv?.isNone
  let num := DyEst.var Dy.one (Dy.ofInt 2)
  let denNoisy := pos.roundFmt .float false
  let divOk := match num.div? denNoisy 48 with
    | some q => q.lo.leB ⟨1, -2⟩ && Dy.one.leB q.hi && q.withinTolB (Dy.pow2 (-20)) (Dy.pow2 (-20))
    | none => false
  let divFailClosed := (num.div? straddle).isNone
  let s49 := DyEst.var (Dy.ofInt 4) (Dy.ofInt 9)
  let sqrtExactOk := match s49.sqrt? 24 with
    | some s => s.lo.toRat == (2 : Rat) && s.hi.toRat == (3 : Rat) | none => false
  let narrow : DyEst := { lo := Dy.ofInt 4, hi := ⟨65, -4⟩, absErr := Dy.zero, relErr := Dy.pow2 (-20) }
  let sqrtHalvesRelOk := match narrow.sqrt? 24 with
    | some s => s.relErr.ltB (⟨3, -22⟩ : Dy) | none => false
  let zeroTouch : DyEst := { lo := Dy.zero, hi := Dy.ofInt 4, absErr := Dy.pow2 (-20), relErr := Dy.zero }
  let zeroTouchOk := match (DyEst.var Dy.zero (Dy.ofInt 4)).sqrt? 16 with
    | some s => s.lo.toRat == (0 : Rat) && s.hi.toRat == (2 : Rat) && s.absErr.toRat == (0 : Rat)
    | none => false
  let negImplFailClosed := zeroTouch.sqrt?.isNone && (DyEst.var (Dy.ofInt (-1)) (Dy.ofInt 4)).sqrt?.isNone
  invPosOk && invNegOk && invFailClosed && divOk && divFailClosed &&
    sqrtExactOk && sqrtHalvesRelOk && zeroTouchOk && negImplFailClosed

private def checkCombosAndDichotomy (_ : Unit) : Bool :=
  let e1 := (DyEst.var (Dy.ofInt 1) (Dy.ofInt 2)).roundFmt .float false
  let e2 := (DyEst.var (Dy.ofInt 3) (Dy.ofInt 5)).roundFmt .float false
  let e3 := (DyEst.var (Dy.ofInt (-2)) (Dy.ofInt 4)).roundFmt .float false
  let u := Dy.unitRoundoff .float
  let eta := Dy.appleRoundEta .float true
  let s123 := DyEst.permInvariantSum [e1, e2, e3] u eta
  let perms := [[e1, e3, e2], [e2, e1, e3], [e2, e3, e1], [e3, e1, e2], [e3, e2, e1]]
  let permOk :=
    perms.all (fun ps => DyEst.permInvariantSum ps u eta == s123) &&
    s123.lo.toRat == (2 : Rat) && s123.hi.toRat == (11 : Rat) &&
    s123.withinTolB (Dy.pow2 (-18)) Dy.zero && !(s123.withinTolB (Dy.pow2 (-30)) Dy.zero)
  let r1 := e1.approxUlpFmt 1 .float true
  let r4 := e1.approxUlpFmt 4 .float true
  let rBase := e1.appleRoundFmt .float true
  let approxOk :=
    r1.relErr.toRat == rBase.relErr.toRat && r1.absErr.toRat == rBase.absErr.toRat &&
    r1.relErr.ltB r4.relErr && r4.withinTolB (Dy.pow2 (-120)) (Dy.pow2 (-20)) &&
    !(r4.withinTolB (Dy.pow2 (-120)) (Dy.pow2 (-23)))
  let noisy : DyEst := { lo := Dy.ofInt 4, hi := Dy.ofInt 8, absErr := Dy.pow2 (-20), relErr := Dy.pow2 (-22) }
  let tRel := noisy.tighten true 32
  let tAbs := noisy.tighten false 32
  let tZero := e3.tighten true 32
  let tightenOk :=
    tRel.absErr == Dy.zero && tRel.relErr.toRat == (Dy.pow2 (-22)).toRat + (Dy.pow2 (-22)).toRat &&
    tAbs.relErr == Dy.zero && tAbs.absErr.toRat == noisy.totalErr.toRat && tZero == e3
  let (aDual, rDual) := noisy.tightenDual (Dy.ofInt 10) (Dy.pow2 (-10)) 32
  let (aDual2, rDual2) := noisy.tightenDual (Dy.pow2 (-16)) (Dy.ofInt 1) 32
  let dualOk :=
    aDual.ltB (Dy.ofInt 1) && rDual.ltB (Dy.pow2 (-10)) &&
    aDual2.ltB (Dy.pow2 (-16)) && rDual2.ltB (Dy.pow2 (-18))
  let x := DyEst.var (Dy.ofInt 1) (Dy.ofInt 2)
  let dRne := x.roundDir .rne .half false
  let dRtz := x.roundDir .rtz .half false
  let dRtp := x.roundDir .rtp .half false
  let dRtn := x.roundDir .rtn .half false
  let dirOk :=
    (Dy.dirUnitRoundoff .rne .half).toRat == (Dy.unitRoundoff .half).toRat &&
    (Dy.dirUnitRoundoff .rtz .half).toRat == 2 * (Dy.unitRoundoff .half).toRat &&
    (Dy.dirUnitRoundoff .rtp .half).toRat == 2 * (Dy.unitRoundoff .half).toRat &&
    (Dy.dirUnitRoundoff .rtn .half).toRat == 2 * (Dy.unitRoundoff .half).toRat &&
    dRne.withinTolB (Dy.pow2 (-24)) (Dy.pow2 (-11)) &&
    !(dRtz.withinTolB (Dy.pow2 (-24)) (Dy.pow2 (-11))) &&
    dRtz.withinTolB (Dy.pow2 (-23)) (Dy.pow2 (-10)) && dRtp == dRtz && dRtn == dRtz

  let lo := Dy.ofInt 0; let hi := Dy.ofInt 1
  let half : Dy := ⟨1, -1⟩; let qtr : Dy := ⟨1, -2⟩; let threeQtr : Dy := ⟨3, -2⟩
  let alwaysTrue : Dy → Dy → Bool := fun _ _ => true
  let build : Dy → Dy → DyEst := fun a b =>
    let xv := DyEst.var a b
    let x16 := xv.roundFmt .half false
    match x16.inv? 32 with
    | some invX => (x16.mul invX).roundFmt .half false
    | none => DyEst.var (Dy.ofInt (-100)) (Dy.ofInt 100)
  let tightAtol : Dy := ⟨5, -10⟩
  let splits : List (Dy × Dy) := [(Dy.ofInt 1, ⟨3, -1⟩), (⟨3, -1⟩, Dy.ofInt 2), (Dy.ofInt 2, Dy.ofInt 3), (Dy.ofInt 3, Dy.ofInt 4)]
  let dichOk :=
    checkDichotomyB lo hi [(lo, half), (half, hi)] alwaysTrue &&
    checkDichotomyB lo hi [(⟨-1, -2⟩, threeQtr), (qtr, ⟨5, -2⟩)] alwaysTrue &&
    !(checkDichotomyB lo hi [] alwaysTrue) &&
    !(checkDichotomyB lo hi [(lo, qtr), (half, hi)] alwaysTrue) &&
    !(checkDichotomyB lo hi [(qtr, hi)] alwaysTrue) &&
    !(checkDichotomyB lo hi [(lo, threeQtr)] alwaysTrue) &&
    !(checkDichotomyB lo hi [(lo, half), (hi, half), (half, hi)] alwaysTrue) &&
    !(checkDichotomyB lo hi [(lo, half), (half, hi)] (fun a _ => a.leB lo)) &&
    !((build (Dy.ofInt 1) (Dy.ofInt 4)).withinTolB tightAtol Dy.zero) &&
    checkDichotomyB (Dy.ofInt 1) (Dy.ofInt 4) splits (fun a b => (build a b).withinTolB tightAtol Dy.zero)
  permOk && approxOk && tightenOk && dualOk && dirOk && dichOk

private def checkBridge (_ : Unit) : Bool :=
  let bfBits := Float.roundBf false 1 (-127) false
  let bfRat := floatBitsToRat? .bfloat bfBits
  let x127 := signedDyRat false 1 (-127)
  let err127 := (0 - x127).abs
  let appleBound := (Dy.unitRoundoff .bfloat).toRat * x127.abs + (Dy.appleRoundEta .bfloat false).toRat
  let ieeeBound := (Dy.unitRoundoff .bfloat).toRat * x127.abs + (Dy.subnormalEta .bfloat).toRat
  let bfFlushOk :=
    bfBits == 0 && bfRat == some (0 : Rat) &&
    decide (err127 ≤ appleBound) && !(decide (err127 ≤ ieeeBound))
  let checkRoundEOne (fk : FKind) (ng : Bool) (m : UInt64) (e : Int) : Bool :=
    match floatBitsToRat? fk (Float.roundE fk ng m e false) with
    | none => false
    | some impl' =>
      let x := signedDyRat ng m.toNat e
      decide ((impl' - x).abs ≤ (Dy.unitRoundoff fk).toRat * x.abs + (Dy.subnormalEta fk).toRat)
  let roundEOk :=
    checkRoundEOne .half false 3 (-1) && checkRoundEOne .half true 4095 (-11) &&
    checkRoundEOne .half false 1 (-25) && checkRoundEOne .half false 65519 0 &&
    checkRoundEOne .bfloat false 511 (-8) && checkRoundEOne .float true 16777217 (-23) &&
    checkRoundEOne .double false 9007199254740993 (-52)
  let ovfGateOk :=
    ((DyEst.const (Dy.ofInt 65519)).roundFmtChecked? .half false).isSome &&
    ((DyEst.const (Dy.ofInt 65520)).roundFmtChecked? .half false).isNone
  let fmaGateOk :=
    ((DyEst.var (Dy.ofInt 1) (Dy.ofInt 100)).fmaRoundFmtChecked? .bfloat true).isSome &&
    ((DyEst.const (Dy.rneOverflow .bfloat)).fmaRoundFmtChecked? .bfloat true).isNone
  bfFlushOk && roundEOk && ovfGateOk && fmaGateOk

def check (_ : Unit) : Bool := checkDyAffine () && checkInvDivSqrt () && checkCombosAndDichotomy () && checkBridge ()
end SRoundoffExt

def checkRoundoffExt (_ : Unit) : Bool := SRoundoffExt.check ()

-- ============================================================================
-- Suite registry & CLI entrypoint
-- ============================================================================

private def suites : List (String × (Unit → Bool)) :=
  [ ("relsim", fun () => checkRelSim ())
  , ("fpcert", fun () => checkFpCert ())
  , ("universal-safety", fun () => checkUniversalSafety ())
  , ("verified-rewrites", fun () => checkVerifiedRewrites ())
  , ("report-lint-diff", fun () => checkReportLintDiff ())
  , ("opt-gate", fun () => checkOptGate ())
  , ("dag-packing", fun () => checkDagPacking ())
  , ("atomic-benign", fun () => checkAtomicBenign ())
  , ("replay-affine", fun () => checkReplayAffine ())
  , ("segment-census", fun () => checkSegmentCensus ())
  , ("fold-ideal-real", fun () => checkFoldIdealReal ())
  , ("redundant-barrier", fun () => checkRedundantBarrier ())
  , ("tensor-bridge", fun () => checkTensorBridge ())
  , ("loops-divmod", fun () => checkLoopsDivmod ())
  , ("prove-wiring", fun () => checkProveWiring ())
  , ("roundoff-precision", fun () => checkRoundoffPrecision ())
  , ("abstract-domains", fun () => checkAbstractDomains ())
  , ("checkers-corollaries", fun () => checkCheckersCorollaries ())
  , ("prove-trust", fun () => checkProveTrust ())
  , ("roundoff-ext", fun () => checkRoundoffExt ())
  ]

private def ioSuites : List (String × (Unit → IO Bool)) :=
  suites.map (fun (name, fn) => (name, fun () => pure (fn ()))) ++
  AIRLean.Cmd.NativeSuiteWaves.waveAndCoreSuites

private def containsSubstr (hay needle : String) : Bool :=
  if needle.isEmpty then true
  else (hay.splitOn needle).length > 1

private def matchesFilter (filters : List String) (name : String) : Bool :=
  filters.isEmpty || filters.any fun pat => !pat.isEmpty && (name == pat || containsSubstr name pat)

def main (args : List String) : IO UInt32 := do
  let selected := ioSuites.filter fun (name, _) => matchesFilter args name
  if selected.isEmpty then
    IO.eprintln s!"native-suite: no suites matched {args} (available: {String.intercalate ", " (ioSuites.map Prod.fst)})"
    return 2
  let results : List (String × Bool) ←
    if selected.length ≤ 1 then
      selected.mapM fun (name, run) => do
        let ok ← try run () catch _ => pure false
        pure (name, ok)
    else do
      let tasks ← selected.mapM fun (name, run) => do
        let t ← IO.asTask (prio := .dedicated) (run ())
        pure (name, t)
      tasks.mapM fun (name, t) => do
        match t.get with
        | .ok ok => pure (name, ok)
        | .error _ => pure (name, false)
  let mut passed : Nat := 0
  for (name, ok) in results do
    if ok then
      IO.println s!"PASS {name}"
      passed := passed + 1
    else
      IO.println s!"FAIL {name}"
  IO.println s!"native-suite: {passed}/{selected.length} passed"
  return if passed == selected.length then 0 else 1

end AIRLean.Cmd.NativeSuite
