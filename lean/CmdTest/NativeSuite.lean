import Lean.Data.Json
import AIRLean.IR.Parse
import AIRLean.JsonUtil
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

/-! # Compiled Native Lean 4 Test Harness (`lake exe airlean-test native-suite`, 37 suites total) -/

private abbrev jo := Lean.Json.mkObj
private def dy (n : Int) : AIRLean.Prove.Dy := .ofInt n
private def dv (a b : Int) : AIRLean.Prove.DyEst := .var (dy a) (dy b)
private def loc (sp al off : Nat) : AIRLean.Sem.Group.Loc := ⟨sp, al, off⟩
private def span (alloc lo hi owner : Nat) (isWrite : Bool := true) : AIRLean.Prove.SweepDisjoint.SpanItem :=
  { alloc, lo, hi, owner, isWrite }
private def allIntOps : List AIRLean.Prove.IntRedOp := [.add, .mul, .and, .or, .xor, .umin, .umax, .smin, .smax]
private def isOkP {α ε} (r : Except ε α) (p : α → Bool) : Bool := match r with | .ok x => p x | .error _ => false
private def isErrEq {α} (r : Except String α) (msg : String) : Bool := match r with | .error m => m == msg | .ok _ => false
private def isSomeP {α} (o : Option α) (p : α → Bool) : Bool := match o with | some x => p x | none => false
private def mkMem (entries : List (AIRLean.Sem.Group.Loc × UInt8)) : AIRLean.Sem.Group.Loc → UInt8 :=
  fun l => ((entries.find? (·.1 == l)).map Prod.snd).getD 0
private def ins (res : Option String) (ty : AIRLean.IR.Ty) (op : AIRLean.IR.Op) (line : Nat := 1) : AIRLean.IR.Instr := { res, ty, op, line }
private def vIns (op : AIRLean.IR.Op) (line : Nat := 1) : AIRLean.IR.Instr := { res := none, ty := .void, op, line }
private def mk1FnMod (name : String) (params : List AIRLean.IR.Param) (instrs : Array AIRLean.IR.Instr)
    (kernels : List AIRLean.IR.KernelInfo := []) : AIRLean.IR.Module :=
  { kernels, functions := [{ name, ret := .void, params, blocks := #[{ label := "entry", instrs }] }] }
private def mkFindingsDoc (findings : Array Lean.Json) (extra : List (String × Lean.Json) := []) : Lean.Json :=
  jo ([("schema", .str "airlean-findings"), ("schema_version", .num 1), ("findings", .arr findings)] ++ extra)
private def mkTileSlice (alloc : Nat) (dt : AIRLean.Sem.Tensor.DT)
    (layout : AIRLean.Sem.TensorProof.TensorLayout := { ext := [4, 4], strides := [1, 4] })
    (trans := false) (row0 := 0) : AIRLean.Prove.TensorBridge.TileSlice :=
  { space := 1, alloc, baseByte := 0, layout, dt, trans, row0 }
private def mkTSum (rs ws : List (AIRLean.Sem.Group.Loc × AIRLean.Symb.Arg))
    (writes : Array (AIRLean.Sem.Group.Loc × AIRLean.Symb.Arg) := #[])
    (regs : Array (Nat × Nat) := #[]) : AIRLean.Prove.TSum :=
  { endAt := .done, th := default, writes, regions := regs, obls := #[],
    reads := rs.foldl (fun (s : Std.HashSet _) (l, _) => s.insert l) {},
    rcond := rs.foldl (fun (m : Std.HashMap _ _) (l, g) => m.insert l g) {},
    wset := ws.foldl (fun (s : Std.HashSet _) (l, _) => s.insert l) {},
    wcond := ws.foldl (fun (m : Std.HashMap _ _) (l, g) => m.insert l g) {} }
private def loadF32Dag (d : AIRLean.Prove.Dag) (alloc off : Nat) : AIRLean.Prove.Dag × AIRLean.Symb.Arg :=
  let (d, b0) := d.inputByte (loc 1 alloc off); let (d, b1) := d.inputByte (loc 1 alloc (off + 1))
  let (d, b2) := d.inputByte (loc 1 alloc (off + 2)); let (d, b3) := d.inputByte (loc 1 alloc (off + 3))
  let (d, lo) := d.concat 8 16 b1 b0; let (d, hi) := d.concat 8 16 b3 b2; d.concat 16 32 hi lo

-- 1. relsim
open AIRLean.Prove AIRLean.Prove.RelSim AIRLean.Prove.LoopSummary AIRLean.Prove.SweepDisjoint in
private def checkRelSim (_ : Unit) : Bool :=
  let base : (Nat × Nat) → Nat := fun (al, off) => al * 100 + off
  let f1 : MapFrame (Nat × Nat) Nat := ⟨[((0, 0), 11), ((0, 1), 22)]⟩
  let f2 : MapFrame (Nat × Nat) Nat := ⟨[((0, 4), 33), ((0, 5), 44)]⟩
  let m12 := rebaseMem f2 (rebaseMem f1 base); let m21 := rebaseMem f1 (rebaseMem f2 base)
  let π : IterBijection 5 := {
    rank := fun i => ⟨(i.val + 2) % 5, Nat.mod_lt _ (by omega)⟩
    inv := fun j => ⟨(j.val + 3) % 5, Nat.mod_lt _ (by omega)⟩
    left_inv := fun i => by apply Fin.ext; dsimp only; omega
    right_inv := fun j => by apply Fin.ext; dsimp only; omega }
  let terms : Fin 5 → BitVec 32 := fun i => BitVec.ofNat 32 ((i.val + 1) * 0x10001)
  let frames : Fin 5 → MapFrame Nat Nat := fun i => ⟨[(i.val, (i.val + 1) * 9)]⟩
  let mf1 := runFin (fun i mem => rebaseMem (frames i) mem) id
  let mf2 := runFin (fun i mem => rebaseMem (frames (π.rank i)) mem) id
  (List.range 8).all (fun off => m12 (0, off) == m21 (0, off)) &&
  m12 (0, 2) == base (0, 2) && m12 (0, 7) == base (0, 7) &&
  allDisjointSweep [span 0 0 2 1, span 0 4 6 2] &&
  reduceFin (bvSemiringOps 32) terms 0x00000007#32 == reduceFin (bvSemiringOps 32) (fun i => terms (π.rank i)) 0x00000007#32 &&
  (List.range 8).all fun x => mf1 x == mf2 x

-- 2. fpcert
open AIRLean.IR AIRLean.Prove AIRLean.Prove.FpCert AIRLean.Prove.RelSim AIRLean.Prove.LoopSummary
  AIRLean.Prove.SweepDisjoint AIRLean.Prove.RelSimCheck AIRLean.JsonUtil in
private def checkFpCert (_ : Unit) : Bool :=
  let iv (lo hi : Int) : DyInterval := ⟨dy lo, dy hi⟩
  let abc : InputBox := [("a", iv 1 2), ("b", iv 1 2), ("c", iv 1 2)]
  let eAddMul : FpExpr := .add (.mul (.var "a") (.var "b")) (.var "c")
  let eFma : FpExpr := .fma (.var "a") (.var "b") (.var "c")
  let mkCert (format : FKind) (inputs : InputBox) (ref opt : FpExpr) (atol rtol : Rat := 1)
      (ftz := false) (appleBfloatFma := true) (useSterbenz := true) (refIsExact := true) (subdivDepth := 0) : FpErrorCert :=
    { format, ftz, appleBfloatFma, useSterbenz, refIsExact, inputs, ref, opt, atol, rtol, subdivDepth }
  let fp16Fma (a r : Rat) := mkCert .half abc eAddMul eFma a r (refIsExact := false)
  let bf16Fma (viaF32 : Bool) (a r : Rat) := mkCert .bfloat abc eAddMul eFma a r (ftz := true) (appleBfloatFma := viaF32)
  let sterb (st : Bool) := mkCert .half [("x", iv 1 2), ("y", iv 1 2)] (.sub (.var "x") (.var "y")) (.sub (.var "x") (.var "y")) 0 0 (useSterbenz := st)
  let subdiv (d : Nat) := mkCert .float [("x", iv 0 1)] (.mul (.var "x") (.var "x")) (.mul (.var "x") (.add (.var "x") (.const (Dy.pow2 (-12))))) (mkRat 1 100) (mkRat 1 100) (subdivDepth := d)
  let ovf := mkCert .half [] (.add (.const (dy 60000)) (.const (dy 60000))) (.add (.const (dy 60000)) (.const (dy 60000)))
  let divE := FpExpr.div (.var "x") (.var "y"); let sqE := FpExpr.sqrt (.var "x")
  let passFp := [fp16Fma (mkRat 1 100) (mkRat 1 100), bf16Fma true (mkRat 1 100) (mkRat 1 100), sterb true,
    mkCert .float [("x", iv 0 10)] (.const (dy 1)) (.sub (.add (.var "x") (.const (dy 1))) (.var "x")) (mkRat 1 100000) (mkRat 1 100000),
    subdiv 4, mkCert .float [("x", iv 1 2), ("y", iv 1 2)] divE divE (mkRat 1 1000000) (mkRat 1 1000000),
    mkCert .float [("x", iv 1 4)] sqE sqE (mkRat 1 1000000) (mkRat 1 1000000)]
  let failFp := [fp16Fma (mkRat 1 100000) (mkRat 1 100000), bf16Fma true (mkRat 1 10000) (mkRat 1 10000),
    sterb false, subdiv 0, ovf, mkCert .float [("x", iv 1 2), ("y", iv (-1) 1)] divE divE,
    mkCert .float [("x", iv (-1) 4)] sqE sqE, mkCert .float [("x", iv 1 2)] (.var "x") (.var "x") (mkRat (-1) 1000) 0,
    mkCert .float [("x", iv 1 2), ("x", iv 1 2)] (.var "x") (.var "x")]
  let rtCert := fp16Fma (mkRat 1 100) (mkRat 3 1000)
  let disj := [span 0 0 64 0, span 0 64 128 1, span 0 128 192 2]
  let ovlp := [span 0 0 80 0, span 0 64 128 1]
  let stageDisj := [span 1 0 1024 0 false, span 1 1024 2048 1 true]
  let passP : List ParamNCert := [.unroll 4 .rat, .unroll 8 (.bv 32), .unroll 2 .tropMax,
    .interchange 8 16 .int disj, .tile 32 (.bv 32) disj, .pingPong false 2 stageDisj, .pingPong true 2 stageDisj]
  let failP : List ParamNCert := [.unroll 0 .rat, .unroll 4 (.bv 0), .interchange 0 16 .int [], .interchange 8 0 .int [],
    .interchange 8 16 .int ovlp, .tile 0 .int [], .tile 16 .int ovlp, .pingPong false 3 [], .pingPong true 2 ovlp]
  let bijOk {n} (π : IterBijection n) := (List.finRange n).all fun i => π.inv (π.rank i) == i && π.rank (π.inv i) == i
  let chunks := AIRLean.Prove.RelSimCheck.chunkList 4 (List.range 13)
  passFp.all checkFpErrorCert && failFp.all (!checkFpErrorCert ·) &&
  isSomeP (inferTightestBound (fp16Fma 0 0)) (fun (a, r) => checkFpErrorCert (fp16Fma a r)) &&
  (match inferTightestBound (bf16Fma true 0 0), inferTightestBound (bf16Fma false 0 0) with | some (_, rA), some (_, rS) => decide (rS < rA) | _, _ => false) &&
  (inferTightestBound ovf).isNone && isOkP (FpErrorCert.parseJson? rtCert.toJson.compress) (· == rtCert) &&
  jBool? (verifyFpCertJson rtCert.toJson) "ok" == some true && jBool? (verifyFpCertJson (fp16Fma 0 0).toJson) "ok" == some false &&
  passP.all checkParamNCert && failP.all (!checkParamNCert ·) &&
  bijOk (transposeBijection 3 5) && bijOk (tileOrderBijection 13 4 (by omega)) &&
  chunks.flatten == List.range 13 && chunks.length == 4 &&
  ([.unroll 4 .rat, .interchange 8 16 (.bv 32) disj, .tile 32 .tropMax disj, .pingPong true 2 stageDisj] : List ParamNCert).all
    (fun c => isOkP (ParamNCert.parseJson? c.toJson.compress) (· == c)) &&
  jBool? (verifyParamNCertJson (ParamNCert.unroll 4 .rat).toJson) "ok" == some true &&
  jBool? (verifyParamNCertJson (ParamNCert.unroll 0 .rat).toJson) "ok" == some false

-- 3. universal-safety
open AIRLean AIRLean.IR AIRLean.Symb AIRLean.Prove.UniversalSafety in
private def checkUniversalSafety (_ : Unit) : Bool :=
  let mkAcc (bufBytes : Nat) (strideTid := 4) (strideIter := 0) (offset := 0) : AffineAccess :=
    { bufSlot := 0, base := 0, strideTid, strideIter, offset, elemBytes := 4, bufBytes, isWrite := true, alignBytes := 4 }
  let mkDb (b0 : Int) : DiffBoundOobCert := { guardCs := #[⟨0, 1, b0⟩, ⟨1, 2, 0⟩], addrVar := 0, boundVar := 2, cycle := [0, 1, 2] }
  let tw (base strideTid : Nat) (isWrite := true) (alloc := 0) (spanBytes := 4) (addrSpace := 1) (epoch := 0) : ThreadWriteSpec :=
    { alloc, addrSpace, base, strideTid, spanBytes, isWrite, epoch }
  let lm (loopName : String) (dir : LoopDir) (initBound stepDelta exitBound : Int) (bitWidth := 64) : LoopMeasureCert :=
    { loopName, dir, initBound, stepDelta, exitBound, bitWidth }
  let wIrreg := [tw 0 16, tw 8 4]; let wEpoch := [tw 0 4 true 3 4 3 0, tw 0 0 false 3 16 3 1]
  let ascSafe := lm "asc" .ascending 0 4 64; let descSafe := lm "desc" .descending 100 3 0
  let f32 : Ty := .float .float; let ptrF32 : Ty := .ptr f32 1; let i32 : Ty := .int 32
  let kBuf (i : Nat) : KernelArg := { index := i, kind := .buffer, location := some i, addressSpace := some 1 }
  let kTid (i : Nat) : KernelArg := { index := i, kind := .builtin, builtin := some "air.thread_position_in_grid" }
  let vecMod := mk1FnMod "vec_add" [{ ty := ptrF32, name := "a" }, { ty := ptrF32, name := "b" }, { ty := ptrF32, name := "out" }, { ty := i32, name := "tid" }]
    #[ins (some "pa") ptrF32 (.gep f32 (.local "a" ptrF32) [.local "tid" i32]) 1, ins (some "va") f32 (.load f32 (.local "pa" ptrF32) (some 4)) 2,
      ins (some "pb") ptrF32 (.gep f32 (.local "b" ptrF32) [.local "tid" i32]) 3, ins (some "vb") f32 (.load f32 (.local "pb" ptrF32) (some 4)) 4,
      ins (some "sum") f32 (.bin .fadd (.local "va" f32) (.local "vb" f32)) 5, ins (some "po") ptrF32 (.gep f32 (.local "out" ptrF32) [.local "tid" i32]) 6,
      vIns (.store (.local "sum" f32) (.local "po" ptrF32) (some 4)) 7, vIns (.ret none) 8]
    [{ name := "vec_add", args := [kBuf 0, kBuf 1, kBuf 2, kTid 3], maxWorkGroupSize := some 256 }]
  let mkLoopMod (stepDelta : Int) : IR.Module :=
    { functions := [{
        name := "copy4", ret := .void,
        params := [{ ty := ptrF32, name := "inp" }, { ty := ptrF32, name := "out" }, { ty := i32, name := "tid" }],
        blocks := #[
          { label := "entry", instrs := #[ins (some "baseIdx") i32 (.bin .mul (.local "tid" i32) (.int i32 4)) 1, vIns (.br "loop") 2] },
          { label := "loop", instrs := #[ins (some "i") i32 (.phi [(.int i32 0, "entry"), (.local "inext" i32, "loop")]) 3,
              ins (some "idx") i32 (.bin .add (.local "baseIdx" i32) (.local "i" i32)) 4, ins (some "pi") ptrF32 (.gep f32 (.local "inp" ptrF32) [.local "idx" i32]) 5,
              ins (some "v") f32 (.load f32 (.local "pi" ptrF32) (some 4)) 6, ins (some "po") ptrF32 (.gep f32 (.local "out" ptrF32) [.local "idx" i32]) 7,
              vIns (.store (.local "v" f32) (.local "po" ptrF32) (some 4)) 8, ins (some "inext") i32 (.bin .add (.local "i" i32) (.int i32 stepDelta)) 9,
              ins (some "cmp") (.int 1) (.icmp .ult (.local "inext" i32) (.int i32 4)) 10, vIns (.condbr (.local "cmp" (.int 1)) "loop" "exit") 11] },
          { label := "exit", instrs := #[vIns (.ret none) 12] }] }],
      kernels := [{ name := "copy4", args := [kBuf 0, kBuf 1, kTid 2] }] }
  let racyMod := mk1FnMod "racy_store" [{ ty := ptrF32, name := "out" }, { ty := i32, name := "tid" }]
    #[ins (some "po") ptrF32 (.gep f32 (.local "out" ptrF32) [.int i32 0]) 1, vIns (.store (.float f32 0) (.local "po" ptrF32) (some 4)) 2, vIns (.ret none) 3]
    [{ name := "racy_store", args := [kBuf 0, kTid 1] }]
  let safeCert : UniversalSafetyCert :=
    { kernel := "vec_add", gridDim := 1024, maxIter := 4,
      accesses := [{ bufSlot := 0, base := 0, strideTid := 16, strideIter := 4, elemBytes := 4, bufBytes := 16384, isWrite := true }],
      diffBounds := [{ guardCs := #[⟨0, 1, 0⟩], addrVar := 0, boundVar := 1, cycle := [0, 1] }],
      writes := [{ alloc := 0, base := 0, strideTid := 16, spanBytes := 16, isWrite := true }],
      loops := [{ loopName := "L0", dir := .ascending, initBound := 0, stepDelta := 1, exitBound := 4, bitWidth := 32 }] }
  let badCerts := [
    { safeCert with accesses := [{ bufSlot := 0, base := 0, strideTid := 16, strideIter := 4, elemBytes := 4, bufBytes := 16380, isWrite := true }] },
    { safeCert with writes := [{ alloc := 0, base := 0, strideTid := 8, spanBytes := 16, isWrite := true }] },
    { safeCert with loops := [{ loopName := "L0", dir := .ascending, initBound := 0, stepDelta := 0, exitBound := 4, bitWidth := 32 }] }]
  let loopSafeMod := mkLoopMod 1
  let rVecSafe := analyzeModuleUniversalSafety vecMod "vec_add" 1024 [(0, 4096), (1, 4096), (2, 4096)]
  let rVecOob := analyzeModuleUniversalSafety vecMod "vec_add" 1024 [(0, 4096), (1, 4096), (2, 4092)]
  let rLoopSafe := analyzeModuleUniversalSafety loopSafeMod "copy4" 64 [(0, 1024), (1, 1024)]
  let rLoopOob := analyzeModuleUniversalSafety loopSafeMod "copy4" 64 [(0, 1024), (1, 1020)]
  let rLoopInf := analyzeModuleUniversalSafety (mkLoopMod 0) "copy4" 64 [(0, 1024), (1, 1024)]
  let rRacy := analyzeModuleUniversalSafety racyMod "racy_store" 64 [(0, 256)]
  let rDecl := analyzeModuleUniversalSafety { functions := [{ name := "ext_k", ret := .void, params := [], blocks := #[] }] } "ext_k" 64 []
  checkAffineBoundsB 1024 1 (mkAcc 4096) && checkAffineBoundsB 1024 16 (mkAcc 65536 64 4) &&
  checkAffineBoundsB 1000000000 1 (mkAcc 4000000000) && !checkAffineBoundsB 1024 1 (mkAcc 4095) &&
  checkAffineAlignB (mkAcc 4096) && !checkAffineAlignB (mkAcc 8192 (offset := 2)) &&
  checkDiffBoundOobB (mkDb 0) && !checkDiffBoundOobB (mkDb 4) &&
  checkUniversalDrfB 1000000 [tw 0 4] && checkUniversalDrfB 1000000 [tw 0 8, tw 4 8] &&
  checkUniversalDrfB 1024 [tw 0 4 false, tw 0 4 true] && !checkUniversalDrfB 16 [tw 0 2] &&
  !checkUniversalDrfB 16 [tw 0 4, tw 4 4] && !checkUniversalDrfB 4 [tw 0 0] &&
  checkUniversalDrfB 1024 [tw 0 0 false 1, tw 0 4] && !checkAffineDrfB 2 wIrreg && checkSweepDrfB 2 wIrreg && checkUniversalDrfB 2 wIrreg &&
  checkEpochDrfB 32 wEpoch [{ epoch := 0, memFlags := 2 }] && !checkEpochDrfB 32 wEpoch [{ epoch := 0, memFlags := 1 }] &&
  checkLoopTerminatesB ascSafe && ascSafe.maxSteps == 16 && checkLoopTerminatesB descSafe && descSafe.maxSteps == 34 &&
  !checkLoopTerminatesB (lm "inf0" .ascending 0 0 64) && !checkLoopTerminatesB (lm "infNeg" .ascending 0 (-1) 64) &&
  !checkLoopTerminatesB (lm "liger1573" .ascending 0 4 2147483647 32) && checkLoopTerminatesB (lm "i32ok" .ascending 0 4 1024 32) &&
  checkUniversalSafetyB safeCert && badCerts.all (!checkUniversalSafetyB ·) && isOkP (UniversalSafetyCert.ofJson? safeCert.toJson) (· == safeCert) &&
  rVecSafe.safe && rVecSafe.oobProved && rVecSafe.drfProved && rVecSafe.terminationProved && rVecSafe.acyclicCfg &&
  !rVecOob.safe && !rVecOob.oobProved &&
  rLoopSafe.safe && rLoopSafe.oobProved && rLoopSafe.drfProved && rLoopSafe.terminationProved && !rLoopSafe.acyclicCfg && rLoopSafe.loopCount == 1 && rLoopSafe.maxIter == 4 &&
  !rLoopOob.safe && !rLoopOob.oobProved && !rLoopInf.safe && !rLoopInf.terminationProved &&
  !rRacy.safe && !rRacy.drfProved && !rDecl.safe && !rVecSafe.toJson.compress.isEmpty

-- 4. verified-rewrites
open AIRLean.IR AIRLean.Prove AIRLean.Prove.RedundantBarrier AIRLean.Prove.VerifiedRewrites in
private def checkVerifiedRewrites (_ : Unit) : Bool :=
  let mkChain (fpBounds : FpVarBounds) (init : List OptStmt) (edits : List (RewriteRuleId × RewriteWitness × (List OptStmt → List OptStmt))) : RewriteCert × List OptStmt :=
    let (revStates, revSteps) := edits.foldl (fun (st, acc) (rule, witness, f) =>
      let cur := st.head!; let nxt := f cur; (nxt :: st, { rule, witness, src := .block cur, dst := .block nxt } :: acc)) ([init], [])
    let states := revStates.reverse.map OptStmt.block
    ({ fpBounds, src := states.head!, dst := states.getLast!, steps := revSteps.reverse }, states)
  let checkRt (c : RewriteCert) := isOkP (Lean.Json.parse (RewriteCert.toJson c).compress) fun j => isOkP (RewriteCert.ofJson? j) fun c' => c == c' && checkRewriteCertB c'
  let v32 s := OptBvExpr.var s 32; let c32 n := OptBvExpr.const 32 n; let bv s e := OptStmt.bvAssign s 32 e
  let tgE1Disj : IntervalFp := #[{ writes := [loc 3 0 0] }, { writes := [loc 3 0 4] }]
  let tgE2Disj : IntervalFp := #[{ reads := [loc 3 0 0] }, { reads := [loc 3 0 4] }]
  let tgE2Haz : IntervalFp := #[{ reads := [loc 3 0 4] }, { reads := [loc 3 0 0] }]
  let loopSteps := [(3, 1), (5, 2), (7, 3), (11, 4), (13, 5), (17, 6), (19, 7)].map fun (a, b) => (c32 a, c32 b)
  let redElems := ["x0", "x1", "x2", "x3", "x4"].map v32
  let sMulSrc := bv "idx" (.mul 32 (v32 "tid") (c32 8)); let sMulDst := bv "idx" (.shl 32 (v32 "tid") 3)
  let sDiv2Src := bv "tile" (.udiv 32 (v32 "idx") (c32 16)); let sDiv2Dst := bv "tile" (.lshr 32 (v32 "idx") 4)
  let sRem2Src := bv "lane" (.urem 32 (v32 "idx") (c32 16)); let sRem2Dst := bv "lane" (.band 32 (v32 "idx") (c32 15))
  let sFastDivSrc := bv "q3" (.udiv 32 (v32 "idx") (c32 3))
  let sFastDivDst := bv "q3" (.trunc 64 32 (.lshr 64 (.mul 64 (.zext 32 64 (v32 "idx")) (.const 64 0xaaaaaaab)) 33))
  let sDead1 := OptStmt.store (.base 0 0) (v32 "q3"); let sLive2 := OptStmt.store (.base 0 0) (.add 32 (v32 "q3") (c32 1))
  let sBarSrc := OptStmt.barrierRegion tgE1Disj true tgE2Disj; let sLoopSrc := OptStmt.affineLoop "acc" (c32 1) loopSteps 1
  let (exactCert, ps) := mkChain []
    [sMulSrc, sDiv2Src, sRem2Src, sFastDivSrc, sDead1, .store (.base 0 4) (v32 "lane"), .load "tmp" (.base 1 0), sLive2,
     .reduceAssign "sum" .bvAdd (c32 0) redElems .seq, sBarSrc, sLoopSrc]
    [(.mulPow2ToShl, .shiftPow2 3, (·.set 0 sMulDst)), (.udivPow2ToLshr, .shiftPow2 4, (·.set 1 sDiv2Dst)),
     (.uremPow2ToAnd, .shiftPow2 4, (·.set 2 sRem2Dst)), (.fastDivmod32, .fastDiv32 3 0xaaaaaaab 1, (·.set 3 sFastDivDst)),
     (.deadStoreElim, .none, (·.eraseIdx 4)),
     (.treeReductionReassoc, .none, (·.set 7 (.reduceAssign "sum" .bvAdd (c32 0) redElems .tree))),
     (.treeReductionReassoc, .none, (·.set 7 (.reduceAssign "sum" .bvAdd (c32 0) redElems .simdShuffle))),
     (.redundantBarrierElim, .none, (·.set 8 (.barrierRegion tgE1Disj false tgE2Disj))),
     (.loopUnrollK, .unrollFactor 4, (·.set 9 (.affineLoop "acc" (c32 1) loopSteps 4)))]
  let fpBounds : FpVarBounds := [("a", dy (-2), dy 2), ("b", dy (-2), dy 2), ("c", dy (-4), dy 4)]
  let sFma32Src := OptStmt.fpAssign "y32" (.fadd .float false (.fmul .float false (.fvar "a") (.fvar "b")) (.fvar "c"))
  let sFma32Dst := OptStmt.fpAssign "y32" (.ffma .float false (.fvar "a") (.fvar "b") (.fvar "c"))
  let sFmaBfSrc := OptStmt.fpAssign "ybf" (.fadd .bfloat true (.fmul .bfloat true (.fvar "a") (.fvar "b")) (.fvar "c"))
  let sFmaBfDst := OptStmt.fpAssign "ybf" (.ffma .bfloat true (.fvar "a") (.fvar "b") (.fvar "c"))
  let eps32 := Dy.pow2 (-18); let epsBf := Dy.pow2 (-3)
  let (fmaCert, _) := mkChain fpBounds [sMulSrc, sFma32Src, sFmaBfSrc]
    [(.mulPow2ToShl, .shiftPow2 3, (·.set 0 sMulDst)), (.fmaContraction, .fmaEps eps32, (·.set 1 sFma32Dst)), (.fmaContraction, .fmaEps epsBf, (·.set 2 sFmaBfDst))]
  let mkStep r w src dst : RewriteStep := { rule := r, witness := w, src, dst }
  let negSteps : List (FpVarBounds × RewriteStep) := [
    ([], mkStep .mulPow2ToShl (.shiftPow2 4) (bv "x" (.mul 32 (v32 "tid") (c32 8))) (bv "x" (.shl 32 (v32 "tid") 4))),
    ([], mkStep .mulPow2ToShl (.shiftPow2 2) (bv "x" (.mul 32 (v32 "tid") (c32 6))) (bv "x" (.shl 32 (v32 "tid") 2))),
    ([], mkStep .udivPow2ToLshr (.shiftPow2 32) (bv "x" (.udiv 32 (v32 "tid") (c32 (2 ^ 32)))) (bv "x" (.lshr 32 (v32 "tid") 32))),
    ([], mkStep .uremPow2ToAnd (.shiftPow2 4) (bv "x" (.urem 32 (v32 "tid") (c32 16))) (bv "x" (.band 32 (v32 "tid") (c32 16)))),
    ([], mkStep .fastDivmod32 (.fastDiv32 3 0xaaaaaaaa 1) (bv "q" (.udiv 32 (v32 "tid") (c32 3)))
      (bv "q" (.trunc 64 32 (.lshr 64 (.mul 64 (.zext 32 64 (v32 "tid")) (.const 64 0xaaaaaaaa)) 33)))),
    (fpBounds, mkStep .fmaContraction (.fmaEps Dy.zero) sFma32Src sFma32Dst),
    ([], mkStep .treeReductionReassoc .none (.reduceAssign "diff" .bvSub (c32 10) redElems .seq) (.reduceAssign "diff" .bvSub (c32 10) redElems .tree)),
    ([], mkStep .redundantBarrierElim .none (.barrierRegion tgE1Disj true tgE2Haz) (.barrierRegion tgE1Disj false tgE2Haz)),
    ([], mkStep .deadStoreElim .none (.block [sDead1, .store (.dynamic 0 "tid") (c32 99), sLive2]) (.block [.store (.dynamic 0 "tid") (c32 99), sLive2])),
    ([], mkStep .deadStoreElim .none (.block [sDead1, .load "r" (.base 0 0), sLive2]) (.block [.load "r" (.base 0 0), sLive2])),
    ([], mkStep .deadStoreElim .none (.block [sDead1, sBarSrc, sLive2]) (.block [sBarSrc, sLive2])),
    ([], mkStep .loopUnrollK (.unrollFactor 0) sLoopSrc (.affineLoop "acc" (c32 1) loopSteps 0))]
  let badBrokenCert : RewriteCert :=
    { fpBounds := [], src := ps[0]!, dst := ps[2]!,
      steps := [mkStep .mulPow2ToShl (.shiftPow2 3) ps[0]! ps[1]!, mkStep .uremPow2ToAnd (.shiftPow2 4) ps[2]! ps[3]!] }
  checkRewriteCertB exactCert && totalErrorBound exactCert == Dy.zero &&
  checkRewriteCertB fmaCert && (totalErrorBound fmaCert).toRat == (eps32.add epsBf).toRat &&
  checkRt exactCert && checkRt fmaCert && negSteps.all (fun (b, st) => !checkRewriteStepB b st) && !checkRewriteCertB badBrokenCert

-- 5. report-lint-diff
open Lean (Json) in
open AIRLean.JsonUtil AIRLean.Verdict.ReportLint AIRLean.Verdict.DiffCheck in
private def checkReportLintDiff (_ : Unit) : Bool :=
  let sha64 (c : Char) := String.ofList (List.replicate 64 c)
  let mkReceipt (verdict := "accept") (accepted := true) (exitCode := 0) (tainted := false)
      (badge := "[OK]") (gaps : List String := []) (assumps : List String := ["A-LLVM14"]) (extra : List (String × Json) := []) :=
    jo ([("schema", .str "airlean-verify-opt"), ("schema_version", .num 1), ("verdict", .str verdict), ("accepted", .bool accepted),
      ("exit_code", .num exitCode), ("tainted", .bool tainted), ("assurance_badge", .str badge), ("disclosed_gaps", jStrArr gaps), ("assumptions", jStrArr assumps)] ++ extra)
  let findingsDoc := mkFindingsDoc
    #[jo [("tier", .str "definite"), ("kind", .str "oob"), ("kernel", .str "k_add"), ("group", .num 1)],
      jo [("tier", .str "suspect"), ("kind", .str "race"), ("kernel", .str "k_red"), ("group", .num 2)]]
    [("exit_code", .num 1), ("coverage", jo [("launches", .num 4), ("full", .num 3)])]
  let untestedDoc := mkFindingsDoc #[] [("untested_hardware", .bool true)]
  let shaA := sha64 'a'; let shaB := sha64 'b'
  let cleanReport := "Summary: 0 CONFIRMED, 1 DEFINITE, 1 SUSPECT. Coverage: 3/4 launches. Exit code 1. Relies on A-LLVM14.\n```text\nA-FAKE-CODE-BLOCK\n```\n"
  let lintOk :=
    isOkP (extractGroundTruth findingsDoc) (fun gt => gt.confirmed == 0 && gt.definite == 1 && gt.suspect == 1 && gt.launches == 4 && gt.full == 3 && gt.exitCode == 1 && !gt.hasUntestedHardware) &&
    isOkP (checkReport cleanReport findingsDoc) (·.isEmpty) &&
    isOkP (checkReport "Relies on A-NOT-A-REAL-ASSUMPTION." findingsDoc) (·.any (·.code == "unknown-assumption-id")) &&
    isOkP (checkReport "Summary: 5 CONFIRMED, 0 DEFINITE." findingsDoc) (·.any (·.code == "tier-count-mismatch")) &&
    isOkP (checkReport "Clean run, no issues." untestedDoc) (·.any (·.code == "missing-untested-hardware-caveat")) &&
    [mkReceipt (assumps := ["A-LLVM14", "A-MEM", "A-IEEE754"]) (extra := [("baseline_sha256", .str shaA), ("candidate_sha256", .str shaB), ("spec_sha256", .str shaA)]),
     mkReceipt "reject" false 1 false "[FAIL]"].all (fun r => (verifyOptReceipt r).isOk) &&
    [mkReceipt (tainted := true) (gaps := ["skip-prove"]), mkReceipt (assumps := ["A-BOGUS-ID"]),
     mkReceipt (extra := [("spec_sha256", .str shaA), ("expected_spec_sha256", .str shaB)]),
     mkReceipt (extra := [("baseline_sha256", .str "not-a-sha256")])].all (fun r => !(verifyOptReceipt r).isOk)
  let mkF fp tier kind kernel line (suppressed := "") : FindingEntry := { fingerprint := fp, tier, kind, kernel, line, suppressed }
  let fSuspect := mkF "fp1" .suspect "race" "k1" 10; let covFull : CoverageSummary := { launches := 10, full := 10 }
  let baseDoc : FindingsDoc := { findings := [fSuspect], coverage := covFull }
  let dSame := diffDocs baseDoc baseDoc
  let dAdded := diffDocs baseDoc { findings := [fSuspect, mkF "fp2" .confirmed "oob" "k2" 20], coverage := covFull }
  let dEsc := diffDocs baseDoc { findings := [mkF "fp1" .definite "race" "k1" 10], coverage := covFull }
  let dSup := diffDocs baseDoc { findings := [fSuspect, mkF "fp3" .confirmed "oob" "k3" 30 "known issue"], coverage := covFull }
  let dCov := diffDocs baseDoc { findings := [fSuspect], coverage := { launches := 10, full := 8 } }
  let dRes := diffDocs baseDoc { findings := [], coverage := covFull }
  let goodJson := mkFindingsDoc #[jo [("tier", .str "confirmed"), ("kind", .str "oob"), ("kernel", .str "k1")]] [("coverage", jo [("launches", .num 2), ("full", .num 2)])]
  lintOk &&
  dSame.added.isEmpty && dSame.resolved.isEmpty && dSame.escalated.isEmpty && dSame.demoted.isEmpty && dSame.unchanged.length == 1 && !dSame.coverageDrop &&
  decideDiffExit defaultFailOnTiers true dSame == 0 &&
  dAdded.added.length == 1 && decideDiffExit defaultFailOnTiers true dAdded == 1 &&
  dEsc.escalated.length == 1 && decideDiffExit defaultFailOnTiers true dEsc == 1 &&
  dSup.added.isEmpty && decideDiffExit defaultFailOnTiers true dSup == 0 &&
  dCov.coverageDrop && decideDiffExit defaultFailOnTiers true dCov == 3 && decideDiffExit defaultFailOnTiers false dCov == 0 &&
  dRes.resolved.length == 1 && decideDiffExit defaultFailOnTiers true dRes == 0 &&
  (FindingsDoc.ofJson goodJson).isOk && !(FindingsDoc.ofJson (jo [("schema", .str "wrong-schema")])).isOk

-- 6. opt-gate
open AIRLean.JsonUtil AIRLean.Verdict.OptGate in
private def checkOptGate (_ : Unit) : Bool :=
  let base : OptGateReq := { compileOk := true, strongSafety := 0, suspectSafety := 0, diffMismatch := false, equivStatus := .proved, equivTier := .bitExact, precisionLeads := 0, strict := true }
  let rClean := decide base
  let hardCases : List (OptGateReq × RejectReason × Bool) := [
    ({ base with compileOk := false }, .compileFailed, true), ({ base with strongSafety := 1 }, .safetyBug, false),
    ({ base with diffMismatch := true }, .diffMismatch, false), ({ base with equivStatus := .refuted }, .equivRefuted, false),
    ({ base with specSha256Mismatch := true }, .specDigestMismatch, false)]
  let rIdealRej := decide { base with equivTier := .idealReal, allowIdealReal := false }
  let rIdealOk := decide { base with equivTier := .idealReal, allowIdealReal := true }
  let rStrictUnp := decide { base with equivStatus := .unknown, strict := true }
  let rFastUnp := decide { base with equivStatus := .unknown, strict := false }
  let rWarn := decide { base with precisionLeads := 1 }
  let rPrecRej := decide { base with precisionLeads := 1, rejectPrecisionRisk := true }
  let rSuspRej := decide { base with suspectSafety := 1, rejectSuspect := true }
  let gateReqJson := jo [("compile_ok", .bool true), ("strong_safety", .num 0), ("equiv_status", .str "proved"), ("equiv_tier", .str "bit_exact"), ("strict", .bool true)]
  let sampleLL := "define void @k_ok(float addrspace(1)* %out) {\nentry:\n  store float 0.0, float addrspace(1)* %out\n  ret void\n}\n"
  rClean.verdict == .accept && rClean.verdict.exitCode == 0 && rClean.badge == .ok && !rClean.tainted && rClean.reasons.isEmpty && rClean.disclosedGaps.isEmpty &&
  hardCases.all (fun (req, reason, chkBadge) => let r := decide req; r.verdict == .reject && r.reasons.contains reason && (!chkBadge || r.badge == .fail)) &&
  rIdealRej.verdict == .reject && rIdealRej.reasons.contains .equivTierDisallowed &&
  rIdealOk.verdict == .accept && rIdealOk.badge == .scoped && rIdealOk.assumptions.contains "A-IDEAL-REAL" && rIdealOk.disclosedGaps.contains "equiv-tier:ideal-real" &&
  rStrictUnp.verdict == .reject && rStrictUnp.reasons == [.unprovedInStrictMode] &&
  rFastUnp.verdict == .unverified && rFastUnp.verdict.exitCode == 3 && rFastUnp.tainted && rFastUnp.badge == .tainted &&
  rWarn.verdict == .accept && rWarn.badge == .warn && rPrecRej.verdict == .reject && rPrecRej.reasons.contains .precisionRisk &&
  rSuspRej.verdict == .reject && rSuspRej.reasons.contains .suspectSafety &&
  isOkP (answerGate gateReqJson) (fun j => jStr? j "verdict" == some "accept" && jStr? j "assurance_badge" == some "[OK]") &&
  !(answerGate (jo [("compile_ok", .bool true), ("equiv_status", .str "bogus")])).isOk &&
  isOkP (answerLint (jo [("text", .str sampleLL), ("kernel", .str "k_ok")])) (fun j => ((jGet? j "features").bind (jBool? · "all_supported")) == some true)

-- 7. dag-packing
open AIRLean.Prove AIRLean.Prove.PackedDecode AIRLean.Symb AIRLean.IR AIRLean.Sem in
private def checkDagPacking (_ : Unit) : Bool :=
  let commOk :=
    let (d, a0) := ({} : Dag).inputByte (loc 1 0 0); let (d, b0) := d.inputByte (loc 1 0 4); let (d, c0) := d.inputByte (loc 1 0 8)
    let (d, x) := d.zext 8 32 a0; let (d, y) := d.zext 8 32 b0; let (d, z) := d.zext 8 32 c0
    let chk (mk : Dag → Opq → Arg → Arg → Dag × Arg) (xs : List (Opq × Bool)) (st : Dag × Bool) :=
      xs.foldl (fun (d, ok) (op, isComm) => let (d1, r1) := mk d op x y; let (d2, r2) := mk d1 op y x; (d2, ok && (r1 == r2) == isComm)) st
    let binChecks : List (Opq × Bool) := [(.fbin .add .float true, true), (.fbin .add .half false, true), (.fbin .mul .float true, true),
      (.fcmp .oeq .float true, true), (.fcmp .one .float true, true), (.fcmp .ueq .float true, true), (.fcmp .une .float true, true),
      (.fcmp .ord .float true, true), (.fcmp .uno .float true, true), (.fbin .sub .float true, false), (.fbin .div .float true, false),
      (.fminmax true .float true, false), (.fpick true true .float, false), (.fcmp .olt .float true, false)]
    let (d', ok) := chk (fun d op u v => d.opaque op u v z) [(.fma .float true, true), (.fma .bfloat true, true), (.mmaFma32 true, false)]
      (chk (fun d op u v => d.opaque op u v) binChecks (d, true))
    ok && d'.wfB
  let packOk :=
    let (d, b0) := ({} : Dag).inputByte (loc 1 0 0); let (d, b1) := d.inputByte (loc 1 0 1)
    let (d, b2) := d.inputByte (loc 1 0 2); let (d, b3) := d.inputByte (loc 1 0 3)
    let (d, lo) := d.concat 8 16 b1 b0; let (d, hi) := d.concat 8 16 b3 b2
    let (d, zhi) := d.zext 16 32 hi; let (d, zlo) := d.zext 16 32 lo; let (d, shHi) := d.bin .shl 32 zhi (.imm 16)
    let (d, refCat) := d.concat 16 32 hi lo; let (d, or1) := d.bin .or 32 shHi zlo; let (d, or2) := d.bin .or 32 zlo shHi
    let (d, add1) := d.bin .add 32 shHi zlo; let (d, add2) := d.bin .add 32 zlo shHi
    let (d, uHiOr) := d.extract 32 16 16 or1; let (d, uLoOr) := d.extract 32 0 16 or1
    let (d, uHiAdd) := d.extract 32 16 16 add2; let (d, uLoAdd) := d.extract 32 0 16 add2
    let (d, loNib) := d.extract 8 0 4 b0; let (d, hiNib) := d.extract 8 0 4 b1
    let (d, zHiNib) := d.zext 4 8 hiNib; let (d, zLoNib) := d.zext 4 8 loNib; let (d, shNib) := d.bin .shl 8 zHiNib (.imm 4)
    let (d, packNib) := d.bin .or 8 shNib zLoNib; let (d, refNib) := d.concat 4 8 hiNib loNib
    let (d, extHiNib) := d.extract 8 4 4 packNib; let (d, extLoNib) := d.extract 8 0 4 packNib
    or1 == refCat && or2 == refCat && add1 == refCat && add2 == refCat && uHiOr == hi && uLoOr == lo &&
    uHiAdd == hi && uLoAdd == lo && packNib == refNib && extHiNib == hiNib && extLoNib == loNib && d.wfB
  let bf16Ok :=
    let (d, b0) := ({} : Dag).inputByte (loc 1 0 0); let (d, b1) := d.inputByte (loc 1 0 1)
    let (d, x) := d.concat 8 16 b1 b0; let (d, zx) := d.zext 16 32 x; let (d, bf32) := d.bin .shl 32 zx (.imm 16)
    let (d, hi16) := d.extract 32 16 16 bf32; let (d, lo16) := d.extract 32 0 16 bf32
    let (d, m1) := d.bin .and 32 bf32 (.imm 0xFFFF0000); let (d, m2) := d.bin .and 32 (.imm 0xFFFF0000) bf32
    let (d, m3) := d.bin .and 32 bf32 (.imm 0xFFFF1234); let (d, mNeg) := d.bin .and 32 bf32 (.imm 0x7FFF0000)
    hi16 == x && lo16 == Arg.imm 0 && m1 == bf32 && m2 == bf32 && m3 == bf32 && mNeg != bf32 && d.wfB
  let decOk :=
    let d : Dag := { nodes := #[{ op := .var, w := 4 }] }; let x : Arg := .node 0
    let (d, zx1) := d.zext 4 32 x; let (d, shl1) := d.bin .shl 32 zx1 (.imm 28); let (d, implShift) := d.bin .ashr 32 shl1 (.imm 28)
    let (d, zx2) := d.zext 4 32 x; let (d, xored) := d.bin .xor 32 zx2 (.imm 8); let (d, implXorSub) := d.bin .sub 32 xored (.imm 8)
    let (d, implSext) := d.sext 4 32 x; let (d, badXor) := d.bin .xor 32 zx2 (.imm 7); let (d, implBad) := d.bin .sub 32 badXor (.imm 7)
    let (d, otherByte) := d.inputByte (loc 1 0 0); let (d, other32) := d.zext 8 32 otherByte
    let (d, twoVar) := d.bin .add 32 implShift other32; let (d, opqArg) := d.opaque (.fbin .add .float true) implShift implShift
    let (d, b8) := d.inputByte (loc 1 0 1); let b8Idx := match b8 with | .node i => i | .imm _ => 999
    let (d, z8) := d.zext 8 32 b8; let (d, shl8) := d.bin .shl 32 z8 (.imm 24); let (d, int8Shift) := d.bin .ashr 32 shl8 (.imm 24)
    let (d, xor8) := d.bin .xor 32 z8 (.imm 128); let (d, int8XorSub) := d.bin .sub 32 xor8 (.imm 128)
    tablesEq4 d 0 implShift implXorSub 32 && tablesEq4 d 0 implShift implSext 32 &&
    matchesTable d 0 implShift 4 32 (int4SignedTable 32) && matchesTable d 0 implXorSub 4 32 (int4SignedTable 32) &&
    !tablesEq4 d 0 implShift implBad 32 && !SingleVarOnly d 0 4 twoVar && !tablesEq4 d 0 twoVar twoVar 32 &&
    !SingleVarOnly d 0 4 opqArg && !tablesEq4 d 0 opqArg opqArg 32 && !SingleVarOnly d b8Idx 4 z8 && !tablesEq4 d b8Idx z8 z8 32 &&
    tablesEq8 d b8Idx int8Shift int8XorSub 32 && fp4E2M1F32Table.size == 16 && fp4E2M1F32Table[0]! == 0x00000000 &&
    fp4E2M1F32Table[2]! == 0x3f800000 && fp4E2M1F32Table[15]! == 0xc0c00000 &&
    fp8E4M3F32Table.size == 256 && fp8E4M3F32Table[0x7f]! == PackedFloat.qnan32.toNat &&
    fp8E5M2F32Table.size == 256 && fp8E5M2F32Table[0x7c]! == 0x7f800000
  commOk && packOk && bf16Ok && decOk

-- 8. atomic-benign
open AIRLean.Prove AIRLean.Symb AIRLean.Sem.Group in
private def checkAtomicBenign (_ : Unit) : Bool :=
  let allOps : List AtomicRedOp := [.add, .and, .or, .xor, .umin, .umax, .smin, .smax]
  let checkWidthCase (w base ms mx all1 dead : Nat) (perm : List Nat) (hiOff gOff : Nat) (loByte : UInt8)
      (samples : List (UInt8 × UInt8)) (buildSym : Dag → Dag × Arg × Arg) : Bool :=
    let (d, symGuard, symVal) := buildSym {}
    let orig : List AtomicContrib := [{ cond := .imm 1, val := .imm ms }, { cond := .imm 1, val := .imm mx },
      { cond := .imm 1, val := .imm all1 }, { cond := .imm 0, val := .imm dead }, { cond := symGuard, val := symVal }]
    let shuf := perm.map fun i => orig[i]!
    let mems := samples.map fun (vh, g) => mkMem [(loc 1 0 0, loByte), (loc 1 0 hiOff, vh), (loc 1 0 gOff, g)]
    allOps.all fun op =>
      let (d1, rO) := evalReducedCell d { width := w, op, base := .imm base, contribs := orig }
      let (d2, rR) := evalReducedCell d1 { width := w, op, base := .imm base, contribs := orig.reverse }
      let (d3, rS) := evalReducedCell d2 { width := w, op, base := .imm base, contribs := shuf }
      d3.wfB && mems.all fun m0 =>
        let V := d3.evalV m0 m0; let vo := rO.val V w; let vRef := foldRed op ((Arg.imm base).val V w) (evalContribs V w orig)
        vo == rR.val V w && vo == rS.val V w && vo == vRef
  let w32Ok := checkWidthCase 32 0xFFFFFFFE 0x80000000 0x7FFFFFFF 0xFFFFFFFF 0x12345678 [2, 4, 0, 3, 1] 3 4 0x05
    [(0x80, 10), (0x00, 200), (0xFF, 42), (0x7F, 127)] fun d =>
      let (d, sv) := loadF32Dag d 0 0; let (d, gb) := d.inputByte (loc 1 0 4); let (d, sg) := d.cmp .ult 8 gb (.imm 128); (d, sg, sv)
  let w64Ok := checkWidthCase 64 0xFFFFFFFFFFFFFFFB 0x8000000000000000 0x7FFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 0xDEADBEEFCAFEBABE
    [4, 1, 3, 2, 0] 7 8 0x07 [(0x80, 1), (0x7F, 100), (0xFF, 63), (0x00, 0)] fun d =>
      let (d, b0) := d.inputByte (loc 1 0 0); let (d, b7) := d.inputByte (loc 1 0 7); let (d, gb) := d.inputByte (loc 1 0 8)
      let (d, z0) := d.zext 8 64 b0; let (d, z7) := d.zext 8 64 b7; let (d, hi) := d.bin .shl 64 z7 (.imm 56)
      let (d, sv) := d.bin .or 64 hi z0; let (d, sg) := d.cmp .ult 8 gb (.imm 64); (d, sg, sv)
  let chkIdent (w : Nat) (xs : List (BitVec w)) := allOps.all fun op => xs.all fun x => op.eval (AtomicRedOp.ident w op) x == x && op.eval x (AtomicRedOp.ident w op) == x
  let n32 := BitVec.ofNat 32 0xFFFFFFFF; let p32 := 1#32; let mn32 := BitVec.ofNat 32 0x80000000; let mx32 := BitVec.ofNat 32 0x7FFFFFFF
  let n64 := BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF; let p64 := 1#64; let mn64 := BitVec.ofNat 64 0x8000000000000000; let mx64 := BitVec.ofNat 64 0x7FFFFFFFFFFFFFFF
  let identOk := AtomicRedOp.smin.eval n32 p32 == n32 && AtomicRedOp.umin.eval n32 p32 == p32 &&
    AtomicRedOp.smax.eval mn32 mx32 == mx32 && AtomicRedOp.umax.eval mn32 mx32 == mn32 &&
    AtomicRedOp.smin.eval n64 p64 == n64 && AtomicRedOp.umin.eval n64 p64 == p64 &&
    AtomicRedOp.smax.eval mn64 mx64 == mx64 && AtomicRedOp.umax.eval mn64 mx64 == mn64 &&
    chkIdent 0 [0#0] && chkIdent 32 [0#32, p32, n32, mn32, mx32] && chkIdent 64 [0#64, p64, n64, mn64, mx64]
  let oblOk :=
    let (d, g1B) := ({} : Dag).inputByte (loc 1 0 0); let (d, g2B) := d.inputByte (loc 1 0 1)
    let (d, v1) := d.inputByte (loc 1 0 2); let (d, v2) := d.inputByte (loc 1 0 3)
    let (d, wc1) := d.cmp .ult 8 g1B (.imm 1); let (d, wc2) := d.cmp .ult 8 g2B (.imm 1)
    let (d, v1P) := d.bin .add 8 v1 (.imm 7); let (d, v1P2) := d.bin .add 8 v1 (.imm 7)
    let (dFast, oblFast) := benignWriteObl d wc1 wc2 v1P v1P2; let (dGen, oblGen) := benignWriteObl dFast wc1 wc2 v1 v2
    let (_, oblDiff) := benignWriteObl dGen (.imm 1) (.imm 1) (.imm 0xAA) (.imm 0xBB)
    let (_, oblSame) := benignWriteObl dGen (.imm 1) (.imm 1) (.imm 0x1AA) (.imm 0xAA)
    v1P == v1P2 && oblFast == Arg.imm 1 && dFast.nodes.size == d.nodes.size && oblGen != Arg.imm 1 && oblGen != Arg.imm 0 && dGen.wfB &&
    ([(0 : UInt8), 1]).all (fun g1 => ([(0 : UInt8), 1]).all fun g2 => ([(0x42, 0x42), (0x42, 0x43)] : List (UInt8 × UInt8)).all fun (x1, x2) =>
      let m0 := mkMem [(loc 1 0 0, g1), (loc 1 0 1, g2), (loc 1 0 2, x1), (loc 1 0 3, x2)]
      (oblGen.val (dGen.evalV m0 m0) 1).getLsbD 0 == (!((g1 == 0) && (g2 == 0)) || (x1 == x2))) &&
    oblDiff == Arg.imm 0 && oblSame == Arg.imm 1
  let raceOk :=
    let l := loc 1 0 4
    let mkW wc (v? : Option Arg) := mkTSum [] [(l, wc)] (match v? with | some v => #[(l, v)] | none => #[])
    let mkR rc := mkTSum [(l, rc)] []
    let (d, v1) := ({} : Dag).inputByte (loc 1 0 0); let (d, v2) := d.inputByte (loc 1 0 1); let (d, gB) := d.inputByte (loc 1 0 2)
    let (d, g1) := d.cmp .ult 8 gB (.imm 10); let (d, g2) := d.cmp .ult 8 gB (.imm 20)
    let evalObl (d' : Dag) (obl : Arg) (es : List (Loc × UInt8)) := let m := mkMem es; (obl.val (d'.evalV m m) 1).getLsbD 0
    isOkP ((benignRaceCheck #[mkW (.imm 1) (some v1), mkW (.imm 1) (some v1)]).run d) (·.1.size == 0) &&
    isOkP ((benignRaceCheck #[mkW g1 (some v1), mkW g2 (some v2)]).run d) (fun (obls, d') =>
      obls.size == 1 && d'.wfB && evalObl d' obls[0]!.1 [(loc 1 0 0, 9), (loc 1 0 1, 9), (loc 1 0 2, 5)] == true &&
      evalObl d' obls[0]!.1 [(loc 1 0 0, 9), (loc 1 0 1, 8), (loc 1 0 2, 5)] == false &&
      evalObl d' obls[0]!.1 [(loc 1 0 0, 9), (loc 1 0 1, 8), (loc 1 0 2, 15)] == true) &&
    isOkP ((benignRaceCheck #[mkW g1 (some v1), mkR g2]).run d) (fun (obls, d') =>
      obls.size == 1 && d'.wfB && evalObl d' obls[0]!.1 [(loc 1 0 2, 5)] == false && evalObl d' obls[0]!.1 [(loc 1 0 2, 15)] == true) &&
    [#[mkW (.imm 1) (some (.imm 1)), mkW (.imm 1) (some (.imm 2))], #[mkW (.imm 1) (some v1), mkW (.imm 1) none],
     #[mkW (.imm 1) (some v1), mkR (.imm 1)], #[mkW (.imm 1) (some v1), mkTSum [] [] #[] #[(1, 0)]]].all
      (fun ts => !((benignRaceCheck ts).run d).isOk)
  w32Ok && w64Ok && identOk && oblOk && raceOk

-- 9. replay-affine
open Lean AIRLean.Sem AIRLean.Sem.ReplayPrefix AIRLean.Sem.RaceDet AIRLean.Sem.AffineRun AIRLean.Sem.Group in
private def checkReplayAffine (_ : Unit) : Bool :=
  let pEmpty : ReplayPrefix := { targetTg := 0, witnessLine := 0, choices := [] }
  let pMixed : ReplayPrefix := { targetTg := 3, witnessLine := 42, choices := [.run 0, .run 32, .fire 0, .run 1, .fire 1] }
  let pBuilt : ReplayPrefix := { targetTg := 7, witnessLine := 99, choices := interleavePair 2 5 3 2 ++ alternatePair 0 1 3 }
  let wireStr := "{\"targetTg\":3,\"witnessLine\":42,\"choices\":[[\"run\",0],[\"run\",32],[\"fire\",0],[\"run\",1],[\"fire\",1]]}"
  let jsonOk := [pEmpty, pMixed, pBuilt].all (fun p => isOkP (ReplayPrefix.fromJson p.toJson) (· == p)) &&
    [wireStr, pMixed.toJson.compress].all (fun s => isOkP (Json.parse s) fun j => isOkP (ReplayPrefix.fromJson j) (· == pMixed)) &&
    ["{\"targetTg\":0,\"witnessLine\":1,\"choices\":[[\"jump\",0]]}", "{\"targetTg\":0,\"witnessLine\":1,\"choices\":[[\"run\",-1]]}", "{\"targetTg\":0,\"witnessLine\":1}"].all
      (fun s => isOkP (Json.parse s) fun j => !(ReplayPrefix.fromJson j).isOk)
  let loc0 := loc 3 0 0; let loc1 := loc 3 0 1; let loc2 := loc 3 0 2; let loc3 := loc 3 0 3
  let racyNext : (Nat × Nat) → Yield (Nat × Nat) (Loc → UInt8)
    | (0, 0) => .store loc0 ⟨#[1]⟩ 10 (0, 1) | (0, 1) => .store loc0 ⟨#[2]⟩ 11 (0, 2)
    | (1, 0) => .store loc0 ⟨#[10]⟩ 20 (1, 1) | (1, 1) => .store loc0 ⟨#[20]⟩ 21 (1, 2) | s => .done s
  let cleanNext : (Nat × Nat × UInt8) → Yield (Nat × Nat × UInt8) (Loc → UInt8)
    | (0, 0, v) => .store loc0 ⟨#[7]⟩ 10 (0, 1, v) | (0, 1, v) => .barrier 1 1 2 (0, 2, v)
    | (0, 2, _) => .load loc1 1 12 (0, 3, 0) (fun _ bs => (0, 3, bs.get! 0)) | (0, 3, v) => .store loc2 ⟨#[v + 1]⟩ 13 (0, 4, v)
    | (1, 0, v) => .store loc1 ⟨#[9]⟩ 20 (1, 1, v) | (1, 1, v) => .barrier 1 1 2 (1, 2, v)
    | (1, 2, _) => .load loc0 1 22 (1, 3, 0) (fun _ bs => (1, 3, bs.get! 0)) | (1, 3, v) => .store loc3 ⟨#[v + 2]⟩ 23 (1, 4, v)
    | s => .done s
  let mem0 : Loc → UInt8 := fun _ => 0
  let racyStart := Group.start racyNext (fun t => (t, 0)) 2 0 mem0
  let cleanStart := Group.start cleanNext (fun t => (t, 0, 0)) 2 0 mem0
  let loopOk := interleavePair 1 0 2 2 == [Choice.run 1, .run 1, .run 0, .run 0] &&
    alternatePair 1 0 2 == [Choice.run 1, .run 0, .run 1, .run 0] && alternatePair 0 1 2 == [Choice.run 0, .run 1, .run 0, .run 1] &&
    [([], (20 : UInt8)), (interleavePair 1 0 2 2, 2), (alternatePair 1 0 2, 2), (alternatePair 0 1 2, 20)].all
      (fun (cs, exp) => isOkP (replayWithPrefix racyNext byteMem 32 racyStart ⟨0, 11, cs⟩) fun (st, done) => done && st.mem loc0 == exp) &&
    [[], interleavePair 1 0 1 1, alternatePair 1 0 1].all (fun cs =>
      isOkP (replayWithPrefix cleanNext byteMem 64 cleanStart ⟨0, 13, cs⟩) fun (st, done) =>
        done && st.mem loc0 == 7 && st.mem loc1 == 9 && st.mem loc2 == 10 && st.mem loc3 == 9)
  let recEq (a b : RaceDet.Rec) := a.tg == b.tg && a.th == b.th && dim3Eq a.wit.1 b.wit.1 && dim3Eq a.wit.2 b.wit.2 &&
    a.epoch == b.epoch && a.mask == b.mask && a.write == b.write && a.atomic == b.atomic && a.line == b.line &&
    a.taint == b.taint && a.phase == b.phase && a.snap == b.snap && a.mep == b.mep && a.clk == b.clk &&
    a.off == b.off && a.size == b.size && a.scope == b.scope
  let evEq (a b : Group.Event) := a.tg == b.tg && a.thread == b.thread && a.kind == b.kind &&
    a.loc == b.loc && a.read.data == b.read.data && a.wrote.data == b.wrote.data && a.line == b.line
  let mkRec (tg th off : Nat) (wr at_ : Bool) (sz sc : Nat) (mask : UInt8 := 0xF) (epoch := 0) (line := 10) (snap : UInt32 := 0) (mep := 0) : RaceDet.Rec :=
    { tg, th, wit := (⟨tg, 0, 0⟩, ⟨th, 0, 0⟩), epoch, mask, write := wr, atomic := at_, line, taint := false, phase := 0, snap, mep, clk := 0, off, size := sz, scope := sc }
  let mkR1 th off wr at_ sz sc := mkRec 0 th off wr at_ sz sc 0xF 1 42 0x12345678 1
  let chkRecs (flat : Array RaceDet.Rec) (expRuns : Nat) :=
    let slot := flat.foldl pushRec #[]; let exp := slot.expandSlot
    slot.size == expRuns && slot.totalRecords == flat.size && exp.size == flat.size && (Array.zipWith recEq exp flat).all id
  let chkEvs (xs : Array Group.Event) := let c := compressTrace xs; let e := expandTrace c; c.size == 1 && e.size == xs.size && (Array.zipWith evEq e xs).all id
  let compOk := chkRecs ((Array.range 512).map fun th => mkR1 th 0 true false 4 2) 1 &&
    chkRecs ((Array.range 512).map fun i => mkR1 (i * 2) (i * 4) true true 4 2) 1 &&
    chkRecs #[mkR1 5 0 true false 4 2, mkR1 3 0 true false 4 2, mkR1 4 0 true false 4 2, mkR1 5 0 true false 4 2, mkR1 6 0 false false 4 2] 3 &&
    chkEvs ((Array.range 512).map fun i => { tg := 0, thread := some i, kind := .load, loc := loc 1 0 (i * 4), read := ⟨#[1, 2, 3, 4]⟩, wrote := .empty, line := 77 }) &&
    (let bar : Group.Event := { tg := 0, thread := none, kind := .barrier, loc := default, read := .empty, wrote := .empty, line := 10 }; chkEvs #[bar, bar])
  let mkAcc th off wr at_ sz sc : RaceDet.Access := { th, wit := (⟨0, 0, 0⟩, ⟨th, 0, 0⟩), write := wr, atomic := at_, line := 20, taint := false, plain := !wr && !at_, off, size := sz, scope := sc }
  let chkPair (slot : CompressedWordSlot) (curTg : Nat) (a : RaceDet.Access) (mask : UInt8) (exp : Bool) :=
    slot.hasConflictWith curTg a mask == exp && slot.expandSlot.any (recConflicts curTg a mask) == exp
  let mk512 (mask : UInt8) wr at_ sz sc : CompressedWordSlot := (Array.range 512).foldl (fun s th => pushRec s (mkRec 0 th 0 wr at_ sz sc mask)) #[]
  let plainWr := mk512 0xF true false 4 2; let plainRd := mk512 0xF false false 4 2; let devAt4 := mk512 0xF true true 4 2
  let tgAt4 := mk512 0xF true true 4 1; let thAt4 := mk512 0xF true true 4 0; let lowMaskWr := mk512 0x3 true false 2 2
  let singleTh := pushRec #[] (mkRec 0 7 0 true false 4 2)
  let run2 := pushRec (pushRec #[] (mkRec 0 0 0 true true 4 2)) (mkRec 0 1 4 true true 4 2)
  let run3 := pushRec run2 (mkRec 0 2 8 true true 4 2); let multiSlot := devAt4 ++ plainRd ++ tgAt4
  let pairs : List (CompressedWordSlot × Nat × RaceDet.Access × UInt8 × Bool) := [
    (plainWr, 0, mkAcc 0 0 false false 4 2, 0xF, true), (plainWr, 0, mkAcc 600 0 false false 4 2, 0xF, true),
    (singleTh, 0, mkAcc 7 0 true false 4 2, 0xF, false), (singleTh, 1, mkAcc 7 0 true false 4 2, 0xF, true),
    (plainRd, 0, mkAcc 5 0 false false 4 2, 0xF, false), (plainRd, 0, mkAcc 5 0 true false 4 2, 0xF, true),
    (lowMaskWr, 0, mkAcc 5 2 false false 2 2, 0xC, false), (lowMaskWr, 0, mkAcc 5 1 false false 2 2, 0x6, true),
    (devAt4, 0, mkAcc 0 0 true true 4 2, 0xF, false), (devAt4, 1, mkAcc 0 0 true true 4 2, 0xF, false),
    (devAt4, 0, mkAcc 0 0 false false 4 2, 0xF, true), (plainWr, 0, mkAcc 0 0 false true 4 2, 0xF, true),
    (devAt4, 0, mkAcc 0 0 true true 8 2, 0xF, true), (devAt4, 1, mkAcc 0 0 true true 8 2, 0xF, true),
    (devAt4, 0, mkAcc 0 2 true true 4 2, 0xF, true), (tgAt4, 0, mkAcc 0 0 true true 4 1, 0xF, false),
    (tgAt4, 1, mkAcc 0 0 true true 4 1, 0xF, true), (tgAt4, 1, mkAcc 0 0 true true 4 2, 0xF, true),
    (thAt4, 0, mkAcc 0 0 true true 4 2, 0xF, true), (devAt4, 0, mkAcc 0 0 true true 4 0, 0xF, true)]
  jsonOk && loopOk && compOk && [plainWr, plainRd, devAt4, tgAt4, thAt4, lowMaskWr].all (·.size == 1) &&
  pairs.all (fun (s, tg, a, m, e) => chkPair s tg a m e) && run2.size == 1 && run3.size == 1 &&
  chkPair run2 0 (mkAcc 0 4 true true 4 2) 0xF false && chkPair run3 0 (mkAcc 0 4 true true 4 2) 0xF true &&
  multiSlot.size == 3 && chkPair multiSlot 0 (mkAcc 0 0 false true 4 1) 0xF false && chkPair multiSlot 1 (mkAcc 0 0 false true 4 1) 0xF true

-- 10. segment-census
open AIRLean.Prove AIRLean.Prove.SegmentCensus in
private def checkSegmentCensus (_ : Unit) : Bool :=
  let bp a b e : BoundedPtr := { alloc := a, base := b, extent := e }
  let ad a b s c e : AffineDomain := { alloc := a, base := b, stride := s, count := c, elemBytes := e }
  let p0 := bp 0 0 16; let p1 := bp 0 16 16; let pGap := bp 0 24 16; let pOther := bp 1 0 16; let pEmpty := bp 0 8 0; let pOverlap := bp 0 15 16; let pNested := bp 0 4 4
  let lo := ad 0 0 4 8 4; let hi := ad 0 32 4 8 4; let diffAlloc := ad 1 0 4 8 4; let emptyDom := ad 0 4 4 0 4
  let even1 := ad 0 0 2 64 1; let odd1 := ad 0 1 2 64 1; let bank0 := ad 0 0 8 32 4; let bank4 := ad 0 4 8 32 4; let bank2 := ad 0 2 8 32 4
  let wrapA := ad 0 6 8 16 4; let wrapB := ad 0 2 8 16 4; let wrapBad := ad 0 1 8 16 4
  let s12a := ad 0 0 12 10 2; let s8b := ad 0 2 8 10 2; let s12wide := ad 0 0 12 10 3
  let z0 := ad 0 0 0 1 4; let z4 := ad 0 4 0 1 4; let z2 := ad 0 2 0 1 4
  let fInj : TensorPropertyFact := .injective 0; let fRow : TensorPropertyFact := .injectiveWithinRows 0 8 4
  let fRowZero : TensorPropertyFact := .injectiveWithinRows 0 0 4; let fBnd : TensorPropertyFact := .bounds 0 0 100
  let fPaged : TensorPropertyFact := .twoDigits 0 16 4 64
  let validText := String.intercalate "\n" ["kernel kv_scatter", "grid 64", "threadgroup 32",
    "buffer 0 idx u32[64]", "buffer 1 pages u32[16]", "buffer 2 out f32[1024]",
    "property idx injective # global uniqueness", "property idx range 0 1023",
    "property idx injective_within_rows 16 8", "property pages paged_digits 16 32 512"]
  let badLines := ["property", "property idx", "property 123 injective", "property idx injective extra",
    "property idx unknown_prop", "property idx range 10 5", "property idx range -1 5", "property idx range 0",
    "property idx range 0 5 9", "property idx injective_within_rows 0 0", "property idx injective_within_rows 8 0",
    "property idx injective_within_rows 4 5", "property pages paged_digits 0 4 64", "property pages paged_digits 16 0 64",
    "property pages paged_digits 16 8 64", "property pages paged_digits 16 32 512 extra"]
  [(p0, p1, true), (p1, p0, true), (p0, pGap, true), (p0, pOther, true), (p0, pEmpty, true), (pEmpty, p0, true),
   (p0, pOverlap, false), (pOverlap, p0, false), (p0, pNested, false), (p0, p0, false)].all (fun (a, b, e) => boundedPtrDisjointB a b == e) &&
  [(lo, hi, true), (hi, lo, true), (lo, diffAlloc, true), (lo, emptyDom, true), (bank0, bank4, false), (z0, z4, true), (z0, z2, false)].all (fun (a, b, e) => hullDisjointB a b == e) &&
  [(even1, odd1, true), (odd1, even1, true), (bank0, bank4, true), (bank4, bank0, true), (bank0, bank2, false), (bank2, bank0, false),
   (wrapA, wrapB, true), (wrapB, wrapA, true), (wrapA, wrapBad, false), (s12a, s8b, true), (s12wide, s8b, false), (lo, diffAlloc, false), (z0, z4, false)].all (fun (a, b, e) => gcdDisjointB a b == e) &&
  [(lo, hi, true), (lo, diffAlloc, true), (bank0, bank4, true), (bank0, bank2, false), (z0, z4, true), (z0, z2, false)].all (fun (a, b, e) => censusDisjointB a b == e) &&
  [(fInj, 4, 4, 0, 1, true), (fInj, 16, 4, 7, 3, true), (fInj, 4, 4, 5, 5, false), (fInj, 4, 8, 0, 1, false),
   (fRow, 4, 4, 0, 3, true), (fRow, 8, 4, 16, 19, true), (fRow, 4, 4, 0, 4, false), (fRow, 4, 4, 16, 20, false),
   (fRow, 4, 4, 1, 9, false), (fRow, 4, 4, 0, 8, false), (fRow, 4, 4, 2, 2, false), (fRowZero, 4, 4, 0, 1, false),
   (fBnd, 4, 4, 0, 1, false), (fPaged, 64, 64, 0, 1, true), (fPaged, 64, 64, 2, 2, false)].all (fun (f, s1, s2, i, j, e) => slotsSeparatedB f s1 s2 i j == e) &&
  [(512, 3, 7, 9, 7, true), (512, 3, 7, 3, 8, true), (1024, 0, 15, 1, 0, true), (512, 3, 7, 3, 7, false),
   (512, 0, 16, 1, 0, false), (512, 0, 0, 1, 16, false), (500, 0, 15, 1, 0, false)].all (fun (st, a, b, c, d, e) => digitsSeparatedB 16 32 st a b c d == e) &&
  isOkP (Spec.parse validText) (·.properties == #[("idx", .injective), ("idx", .range 0 1023), ("idx", .injectiveWithinRows 16 8), ("pages", .pagedDigits 16 32 512)]) &&
  isOkP (Spec.parse "kernel noop\ngrid 1\n") (·.properties.isEmpty) &&
  badLines.all fun line => !(Spec.parse s!"kernel k\n{line}\n").isOk

-- 11. fold-ideal-real
open AIRLean.Prove AIRLean.Symb AIRLean.Sem.Group in
private def checkFoldIdealReal (_ : Unit) : Bool :=
  let (d, revTerms) := (List.range 16).foldl (fun (d, ts) k =>
    let (d, aB) := d.inputByte (loc 1 0 k); let (d, bB) := d.inputByte (loc 1 1 k)
    let (d, a32) := d.sext 8 32 aB; let (d, b32) := d.sext 8 32 bB; let (d, p) := d.bin .mul 32 a32 b32; (d, p :: ts)) (({} : Dag), [])
  let terms := revTerms.reverse; let chunks4 := AIRLean.Prove.chunkList 4 terms
  let mkSeedMem (seed : Nat) : Loc → UInt8 := fun l =>
    let k := l.off
    if l.alloc == 0 then
      if seed == 0 then match k % 4 with | 0 => 0x80 | 1 => 0x7F | 2 => 0xFF | _ => UInt8.ofNat (k * 7 + 3)
      else if seed == 1 then UInt8.ofNat ((256 - (k * 13 + 5) % 256) % 256) else UInt8.ofNat ((k * 31 + 17) % 256)
    else if l.alloc == 1 then
      if seed == 0 then match k % 4 with | 0 => 0x7F | 1 => 0x80 | 2 => 0xFE | _ => UInt8.ofNat (255 - k * 5)
      else if seed == 1 then UInt8.ofNat ((k * 19 + 1) % 256) else UInt8.ofNat ((128 + k * 9) % 256)
    else 0
  let k16Ok := chunks4.length == 4 && chunks4.all (·.length == 4) && chunks4.flatten == terms &&
    allIntOps.all fun op =>
      let init : Arg := .imm 0xFFFFFFFD; let f : IntFold := { width := 32, op, init, terms }
      let (d1, rNaive) := evalIntFold d f; let (d2, rTiled) := evalChunksFold d1 32 op init chunks4
      let (d3, rSplit8) := evalSplitFold d2 f 8; let (d4, rSplit5) := evalSplitFold d3 f 5
      let (d5, rRev) := evalIntFold d4 { f with terms := terms.reverse }
      d5.wfB && ([0, 1, 2] : List Nat).all fun seed =>
        let m0 := mkSeedMem seed; let V := d5.evalV m0 m0; let vNaive := rNaive.val V 32
        [rTiled.val V 32, rSplit8.val V 32, rSplit5.val V 32, rRev.val V 32, foldBV op (init.val V 32) (evalFoldTerms V 32 terms)].all (· == vNaive)
  let chkId (w : Nat) (vs : List Nat) := allIntOps.all fun op => vs.all fun v => let x := BitVec.ofNat w v; op.eval (op.ident w) x == x && op.eval x (op.ident w) == x
  let mkFam base (e0 := 4) : OutputFamily := { rank := 2, extents := [e0, 8], strides := [8, 1], base, elemBytes := 4 }
  let famA := mkFam 0; let famB := mkFam 128; let famOvlp := mkFam 124
  let rv := RealExpr.var; let a0 := rv 0; let a1 := rv 1; let a2 := rv 2; let a3 := rv 3
  let b0 := rv 10; let b1 := rv 11; let b2 := rv 12; let b3 := rv 13
  let eTiled := RealExpr.add (.add (.mul a0 b0) (.mul a1 b1)) (.add (.mul a2 b2) (.mul a3 b3))
  let eFma := RealExpr.fma a3 b3 (.fma a2 b2 (.fma a1 b1 (.mul a0 b0)))
  let eFold := RealExpr.foldSum [.mul a0 b0, .mul a1 b1, .mul a2 b2, .mul a3 b3]
  let eNaive := RealExpr.foldSum ((List.range 16).map fun k => .mul (rv k) (rv (100 + k)))
  let tile (s : Nat) := RealExpr.fma (rv (s + 3)) (rv (100 + s + 3)) (.fma (rv (s + 2)) (rv (100 + s + 2)) (.fma (rv (s + 1)) (rv (100 + s + 1)) (.mul (rv s) (rv (100 + s)))))
  let eSplitK := RealExpr.add (.add (tile 0) (tile 4)) (.add (tile 8) (tile 12))
  let posPairs : List (RealExpr × RealExpr) := [
    (eTiled, eFma), (eTiled, eFold), (eFma, eFold), (eTiled, RealExpr.foldSum [.mul b3 a3, .mul b1 a1, .mul b2 a2, .mul b0 a0]),
    (eNaive, eSplitK), (eNaive, .sub (.add eSplitK (.mul (rv 500) (rv 501))) (.mul (rv 501) (rv 500))),
    (RealExpr.foldProd [.add (rv 1) (rv 2), .add (rv 3) (rv 4)], RealExpr.foldSum [.mul (rv 1) (rv 3), .mul (rv 1) (rv 4), .mul (rv 2) (rv 3), .mul (rv 2) (rv 4)]),
    (.mul (.add (.const (1 / 3)) (.const (1 / 6))) (rv 7), .mul (.const (1 / 2)) (rv 7)), (.sub (rv 9) (rv 9), .const 0)]
  let negPairs : List (RealExpr × RealExpr) := [
    (eFold, .add (.add (.mul a0 b0) (.mul a1 b1)) (.add (.mul a2 b2) (.mul a3 b0))),
    (eFold, .sub (.add (.mul a0 b0) (.mul a1 b1)) (.add (.mul a2 b2) (.mul a3 b3))),
    (eFold, RealExpr.foldSum [.mul a0 b0, .mul a1 b1, .mul a2 b2]), (.fma a0 b0 (.const 1), .mul a0 b0),
    (.add (.mul a0 b0) (.mul a0 b0), .mul a0 b0), (.sub a0 b0, .sub b0 a0)]
  k16Ok && chkId 0 [0] && chkId 8 [0, 1, 127, 128, 255] && chkId 32 [0, 1, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF] &&
  chkId 64 [0, 1, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF] &&
  famA.inBounds [0, 0] && famA.inBounds [3, 7] && !famA.inBounds [4, 0] && !famA.inBounds [0, 8] && !famA.inBounds [0] && !famA.inBounds [0, 0, 0] &&
  famA.byteOffset [0, 0] == 0 && famA.byteOffset [2, 5] == (2 * 8 + 5) * 4 && famA.endByte == 128 &&
  famA.disjoint famB && famB.disjoint famA && !(famA.disjoint famOvlp) && !(famOvlp.disjoint famA) &&
  famA.disjoint (mkFam 64 0) && famA.elemDisjoint [1, 2] [1, 3] && !(famA.elemDisjoint [1, 2] [1, 2]) &&
  EquivTier.idealReal != EquivTier.bitExact && EquivTier.bitExact.label == "bit-exact" &&
  EquivTier.idealReal.label == "ideal-real (algebraic over Q/R; ignores IEEE-754 rounding/NaN/overflow)" &&
  posPairs.all (fun (l, r) => idealRealEquivB l r) && negPairs.all (fun (l, r) => !idealRealEquivB l r)

-- 12. redundant-barrier
open AIRLean.Prove (Dag TSum dm) in
open AIRLean.Prove.RedundantBarrier in
private def checkRedundantBarrier (_ : Unit) : Bool :=
  let tids := #[0, 1, 2, 3]
  let e1Disj : IntervalFp := tids.map fun t => { reads := [loc 1 0 (t * 4)], writes := [loc 3 0 (t * 4)] }
  let e2Disj : IntervalFp := tids.map fun t => { reads := [loc 3 0 (t * 4)], writes := [loc 1 1 (t * 4)] }
  let eEmpty : IntervalFp := tids.map fun _ => {}
  let e2Raw : IntervalFp := tids.map fun t => { reads := [loc 3 0 ((t ^^^ 1) * 4)], writes := [loc 1 1 (t * 4)] }
  let e1War : IntervalFp := tids.map fun t => { reads := [loc 3 0 ((t ^^^ 1) * 4)] }
  let e2War : IntervalFp := tids.map fun t => { writes := [loc 3 0 (t * 4)] }
  let e1RegW : IntervalFp := #[{ writes := [loc 3 0 0] }, {}]; let e1Ro : IntervalFp := #[{ reads := [loc 3 0 0] }, { reads := [loc 3 0 0] }]
  let d0 : Dag := default
  let ts1Disj := #[mkTSum [(loc 1 0 0, .imm 1)] [(loc 3 0 0, .imm 1)], mkTSum [(loc 1 0 4, .imm 1)] [(loc 3 0 4, .imm 1)]]
  let ts2Disj := #[mkTSum [(loc 3 0 0, .imm 1)] [(loc 1 1 0, .imm 1)], mkTSum [(loc 3 0 4, .imm 1)] [(loc 1 1 4, .imm 1)]]
  let ts2Raw := #[mkTSum [(loc 3 0 4, .imm 1)] [(loc 1 1 0, .imm 1)], mkTSum [(loc 3 0 0, .imm 1)] [(loc 1 1 4, .imm 1)]]
  let condRes := (do
    let b0 ← dm (·.inputByte (loc 1 9 0)); let b1 ← dm (·.inputByte (loc 1 9 1))
    let g0 ← dm (·.eq 8 b0 (.imm 1)); let g1 ← dm (·.eq 8 b1 (.imm 1))
    barrierRedundantObls #[mkTSum [] [(loc 3 0 0, g0)], mkTSum [] []] #[mkTSum [] [], mkTSum [(loc 3 0 0, g1)] []]).run d0
  [(e1Disj, e2Disj, true), (eEmpty, eEmpty, true), (e1Disj, e2Raw, false), (e1War, e2War, false),
   (e1RegW, #[{}, { regions := [(3, 0)] }], false), (e1RegW, #[{}, { regions := [(3, 1)] }], true),
   (e1RegW, #[{}, { writes := [loc 3 0 0] }], false), (e1Disj, e1RegW, false), (e1Ro, e1Ro, true)].all (fun (a, b, exp) => barrierRedundantB a b == exp) &&
  isOkP ((barrierRedundantObls ts1Disj ts2Disj).run d0) (·.1.isEmpty) &&
  !((barrierRedundantObls ts1Disj ts2Raw).run d0).isOk && isOkP condRes (·.1.size == 1) &&
  !((barrierRedundantObls ts1Disj #[ts2Disj[0]!]).run d0).isOk

-- 13. tensor-bridge
open AIRLean.Prove AIRLean.Prove.TensorBridge AIRLean.Symb AIRLean.Sem.Group AIRLean.Sem.Tensor AIRLean.Sem.TensorProof in
private def checkTensorBridge (_ : Unit) : Bool :=
  let checkCoopGrid (mode : CoopMode) (nElem dim : Nat) : Bool :=
    let cs := (List.range 32).flatMap fun lane => (List.range nElem).map fun elem => resolveCoopCoord mode lane elem
    let vals := cs.filterMap fun | .ok (r, c) => if r < dim && c < dim then some (r, c) else none | .error _ => none
    vals.length == 32 * nElem && vals.eraseDups.length == dim * dim && !(resolveCoopCoord mode 32 0).isOk && !(resolveCoopCoord mode 0 nElem).isOk
  let coopOk := checkCoopGrid .apple9_8x8 2 8 && checkCoopGrid (.nax_16x16 true) 8 16 &&
    (List.range 32).all (fun l => (List.range 8).all fun e => isErrEq (resolveCoopCoord (.nax_16x16 false) l e) "unverified NAX cooperative layout") &&
    CoopMode.ofLayoutMode .tile8 == .apple9_8x8 && CoopMode.ofLayoutMode .tile16Nax == .nax_16x16 true && CoopMode.ofLayoutMode .unmeasuredNax == .nax_16x16 false
  let scaleOk :=
    let (d0, s0) := ({} : Dag).inputByte (loc 1 7 0)
    let (dFast, oblFast) := scaleReplicaObls d0 [s0, s0, s0, s0] 8; let (dEmpty, oblEmpty) := scaleReplicaObls d0 [] 8
    let (dSingle, oblSingle) := scaleReplicaObls d0 [s0] 8
    let (_, oblMatch) := scaleReplicaObls d0 [.imm 0x7F, .imm 0x7F, .imm 0x7F, .imm 0x7F] 8
    let (_, oblDiff) := scaleReplicaObls d0 [.imm 0x7F, .imm 0x7F, .imm 0x80, .imm 0x7F] 8
    let (dSym, s1) := d0.inputByte (loc 1 7 1); let (dSym, s2) := dSym.inputByte (loc 1 7 2); let (dSym, s3) := dSym.inputByte (loc 1 7 3)
    let (dSym, oblSym) := scaleReplicaObls dSym [s0, s1, s2, s3] 8
    let memSame : Loc → UInt8 := fun l => if l.space == 1 && l.alloc == 7 && l.off < 4 then 0x7F else 0
    let memDiff : Loc → UInt8 := fun l => if l.space == 1 && l.alloc == 7 then (if l.off == 2 then 0x80 else 0x7F) else 0
    let (dScaled, scaledArg) := symDecodeBlockScaled dSym .e2m1 0x3 128 true
    dFast.nodes.size == d0.nodes.size && oblFast == Arg.imm 1 && dFast.wfB &&
    dEmpty.nodes.size == d0.nodes.size && oblEmpty == Arg.imm 1 && dSingle.nodes.size == d0.nodes.size && oblSingle == Arg.imm 1 &&
    oblMatch == Arg.imm 1 && oblDiff == Arg.imm 0 && dSym.wfB &&
    (oblSym.val (dSym.evalV memSame memSame) 1).getLsbD 0 == true && (oblSym.val (dSym.evalV memDiff memDiff) 1).getLsbD 0 == false &&
    decodeUE8M0 127 == 0x3f800000 && decodeUE8M0 128 == 0x40000000 && decodeUE8M0 255 == 0x7fc00000 &&
    decodeFP4E2M1 0x3 == 0x3fc00000 && decodeFP8E4M3 0x38 == 0x3f800000 && decodeFP8E5M2 0x3c == 0x3f800000 &&
    dScaled.wfB && scaledArg == Arg.imm 0x40400000
  let layout2 : TensorLayout := { ext := [2, 2], strides := [1, 2] }
  let sliceA := mkTileSlice 1 .f32; let sliceB := mkTileSlice 2 .f32
  let resF32 := symMatmul2dTile {} 4 4 4 sliceA sliceB none true true
  let resF16 := symMatmul2dTile {} 2 2 2 (mkTileSlice 3 .f16) (mkTileSlice 4 .f16 (trans := true)) (some (mkTileSlice 5 .f32)) true false
  let resOob := symMatmul2dTile {} 4 4 4 (mkTileSlice 1 .f32 (row0 := 2)) sliceB
  let res2 := symMatmul2dTile {} 2 2 2 (mkTileSlice 10 .f32 layout2) (mkTileSlice 11 .f32 layout2) none true true
  let wordsMem (ws : List (Nat × UInt32)) (off : Nat) : UInt8 :=
    (ws.findSome? fun (b, w) => if b ≤ off && off < b + 4 then some (UInt8.ofNat ((w.toNat >>> ((off - b) * 8)) &&& 0xFF)) else none).getD 0
  let mem : Loc → UInt8 := fun l =>
    if l.space == 1 && l.alloc == 10 then wordsMem [(0, 0x3f800000), (4, 0x40000000), (8, 0x40400000), (12, 0x40800000)] l.off
    else if l.space == 1 && l.alloc == 11 then wordsMem [(0, 0x3f800000), (4, 0x00000000), (8, 0x00000000), (12, 0x40000000)] l.off else 0
  let V := res2.dag.evalV mem mem
  coopOk && scaleOk && resF32.dag.wfB && resF32.boundsObl == Arg.imm 1 && resF32.out.size == 4 && resF32.out.all (·.size == 4) &&
  resF16.dag.wfB && resF16.boundsObl == Arg.imm 1 && resF16.out.size == 2 && resF16.out.all (·.size == 2) &&
  resOob.dag.wfB && resOob.boundsObl == Arg.imm 0 &&
  isErrEq (symMatmul2dTileCoop (.nax_16x16 false) {} 2 2 2 sliceA sliceB) "unverified NAX cooperative layout" &&
  isOkP (symMatmul2dTileCoop .apple9_8x8 {} 2 2 2 sliceA sliceB) (·.dag.wfB) &&
  isOkP (symMatmul2dTileCoop (.nax_16x16 true) {} 2 2 2 sliceA sliceB) (·.dag.wfB) &&
  res2.dag.wfB && [((0, 0), 0x3f800000), ((0, 1), 0x40800000), ((1, 0), 0x40400000), ((1, 1), 0x41000000)].all fun ((r, c), exp) => ((res2.out[r]!)[c]!.val V 32).toNat == exp

-- 14. loops-divmod
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Float AIRLean.Prove.LoopSummary AIRLean.Prove.FastDivmod in
private def checkLoopsDivmod (_ : Unit) : Bool :=
  let chkAff {α} [BEq α] (ops : SemiringOps α) (s1 s2 : List (α × α)) (inits : List α) (cStep? : Option (α × α × List Nat) := none) :=
    let all := s1 ++ s2; let sAll := summarizeSteps ops all
    sAll == composeStep ops (summarizeSteps ops s2) (summarizeSteps ops s1) &&
    inits.all (fun init => runAffineLoop ops all init == ops.add (ops.mul sAll.1 init) sAll.2) &&
    match cStep? with | none => true | some (a, b, ns) => ns.all fun n => summarizePow ops (a, b) n == summarizeSteps ops (List.replicate n (a, b))
  let r1 : List (Rat × Rat) := [(1 / 2, 3 / 4), (2 / 3, -5 / 6), (5 / 8, 7 / 2)]
  let r2 : List (Rat × Rat) := [(3 / 5, 1 / 10), (-1 / 4, 9 / 7), (4 / 3, -2 / 3)]
  let r3 : List (Rat × Rat) := [(7 / 9, 11 / 12), (1 / 1, 5 / 8)]
  let sChunks := [r1, r2, r3].foldl (fun acc ch => composeStep ratSemiringOps (summarizeSteps ratSemiringOps ch) acc) (ratSemiringOps.one, ratSemiringOps.zero)
  let loadTile (k : Nat) := (k + 1) * 17 + 3; let consume (acc t : Nat) := acc * 31 + t
  let loopOk :=
    chkAff ratSemiringOps (r1 ++ r2) r3 [13 / 5] (some (3 / 4, 1 / 2, [0, 1, 2, 7, 16, 17])) &&
    summarizeSteps ratSemiringOps (r1 ++ r2) == composeStep ratSemiringOps (summarizeSteps ratSemiringOps r2) (summarizeSteps ratSemiringOps r1) &&
    summarizeSteps ratSemiringOps (r1 ++ r2 ++ r3) == sChunks &&
    chkAff (bvSemiringOps 32) [(0x00000003#32, 0xFFFFFFFF#32), (0x80000001#32, 0x12345678#32), (0x00000001#32, 0x80000000#32)]
      [(0x00000005#32, 0xDEADBEEF#32), (0xFFFFFFFD#32, 0x00000007#32), (0x00000011#32, 0xCAFEBABE#32)] [0x7FFFFFFF#32] (some (0x00010001#32, 0x00000003#32, [0, 1, 2, 5, 16, 33])) &&
    chkAff tropMaxSemiringOps [(some 0, some (-5)), (some 0, some 12), (some (-3), some 4)] [(some 2, some 10), (some 0, some 20)] [none, some (-100), some 0, some 50] &&
    ([0, 1, 2, 5, 16, 17] : List Nat).all (fun n =>
      let seq := runSequential loadTile consume 7 n; let pp := runPingPong loadTile consume 7 n; let pp2 := runPingPongUnrolled2 loadTile consume 7 n
      let tr := (List.range n).map fun k => (k, k % 2)
      pp.acc == seq && pp2.acc == seq && pp == pp2 && pingPongSlotTrace n == tr && pingPongUnrolled2SlotTrace n == tr) &&
    (List.range 64).all (fun k => k % 2 != (k + 1) % 2) &&
    (List.range 32).all fun k => let st := runSteadyLoop loadTile consume (pingPongPrologue loadTile 7) k; pingPongSteadyStep loadTile consume st k == pingPongSteadyStepRev loadTile consume st k
  let dividends := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 63, 64, 65, 127, 128, 129, 65535, 65536, 0x7FFFFFFF, 0x80000000, 0xFFFFFFF9, 0xFFFFFFFB, 0xFFFFFFFE, 0xFFFFFFFF]
  let samples : List (FKind × List UInt64) := [
    (.half, [0x0000, 0x8000, 0x0001, 0x03FF, 0x8001, 0x83FF, 0x0400, 0x3C00, 0xBC00, 0x7BFF, 0xFBFF, 0x7C00, 0xFC00, 0x7E00, 0xFE01, 0x7C01]),
    (.bfloat, [0x0000, 0x8000, 0x0001, 0x007F, 0x8001, 0x807F, 0x0080, 0x3F80, 0xBF80, 0x7F7F, 0xFF7F, 0x7F80, 0xFF80, 0x7FC0, 0xFFC1, 0x7F81]),
    (.float, [0x00000000, 0x80000000, 0x00000001, 0x007FFFFF, 0x80000001, 0x00800000, 0x80800000, 0x3F800000, 0xBF800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC01234, 0x7F800001]),
    (.double, [0x0000000000000000, 0x8000000000000000, 0x0000000000000001, 0x8000000000000001, 0x0010000000000000, 0x3FF0000000000000, 0xBFF0000000000000, 0x7FEFFFFFFFFFFFFF, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0xFFF8000000000042])]
  let xBad : Nat := 2 ^ 32 - 5
  loopOk &&
  [(3, 2863311531, 1), (5, 3435973837, 2), (10, 3435973837, 3), (12, 2863311531, 3), (64, 67108864, 0), (128, 33554432, 0)].all (fun (d, m, s) =>
    fastDivCheckB d m s && fastDivBV32CheckB d m s && dividends.all fun xv => let x := BitVec.ofNat 32 xv; let dv := BitVec.ofNat 32 d; fastDivBV32 m s x == x / dv && fastRemBV32 d m s x == x % dv) &&
  fastDivCheckB 7 (2 ^ 32 + 0x24924925) 3 && fastDivBV32AddCheckB 7 0x24924925 3 &&
  dividends.all (fun xv => let x := BitVec.ofNat 32 xv; let dv := BitVec.ofNat 32 7; let q := fastDivBV32Add 0x24924925 3 x; q == x / dv && x - q * dv == x % dv) &&
  [(0, 1, 0), (3, 2863311530, 1), (3, 2863311532, 1), (5, 3435973837, 1), (7, 2454267027, 2), (10, 3435973836, 3), (12, 2863311531, 2), (64, 67108863, 0), (128, 33554433, 0)].all (fun (d, m, s) => !fastDivCheckB d m s) &&
  (xBad * 2454267027) / 2 ^ 34 != xBad / 7 &&
  ((samples[1]!.2).filter (!isNaN .bfloat ·)).all (fun x => ([false, true] : List Bool).all fun ftz =>
    let w := fpext .bfloat .float ftz x; let rt := fptrunc .float .bfloat ftz w
    cvtR .float .bfloat (roundE .bfloat) w == x && rt == flush .bfloat x && (if isSub .bfloat x then rt == (x &&& signBit .bfloat) else rt == x)) &&
  samples.all fun (k, xs) =>
    xs.all (fun x => fneg k (fneg k x) == x && fabs k (fabs k x) == fabs k x && fabs k (fneg k x) == fabs k x) &&
    (xs.filter (!isNaN k ·)).all fun x =>
      FloatSpec.mul k x (one k) == x && FloatSpec.mul k (one k) x == x && FloatSpec.div k x (one k) == x &&
      (k == .double || (mulR k (roundE k) x (one k) == x && mulR k (roundE k) (one k) x == x && divR k (roundE k) x (one k) == x)) &&
      ([false, true] : List Bool).all fun ftz => (((ftz && k == .float) || k == .bfloat) && isSub k x) || ((binop .mul k ftz x (one k)).bits == x && (binop .div k ftz x (one k)).bits == x)

-- 15. prove-wiring
open AIRLean.Prove AIRLean.Prove.TensorBridge AIRLean.Prove.SweepDisjoint AIRLean.Prove.RealBridge
  AIRLean.Symb AIRLean.Sem.Tensor AIRLean.Sem.TensorProof in
private def checkProveWiring (_ : Unit) : Bool :=
  let sF32A := mkTileSlice 1 .f32; let sF32B := mkTileSlice 2 .f32; let sF16A := mkTileSlice 3 .f16; let sF16B := mkTileSlice 4 .f16
  let expectedErr := "non-bit-exact matmul2d types for hardware profile"
  let packedPairs := [(mkTileSlice 7 .fp8e4m3, mkTileSlice 8 .fp8e4m3), (mkTileSlice 9 .fp8e5m2, mkTileSlice 10 .fp8e5m2), (mkTileSlice 11 .fp4e2m1, mkTileSlice 12 .fp4e2m1)]
  let naxOk :=
    isOkP (symMatmul2dTileChecked false {} 2 2 2 sF32A sF32B none .f32) (fun r => r.dag.wfB && r.boundsObl == Arg.imm 1) &&
    isOkP (symMatmul2dTileChecked false {} 2 2 2 sF16A sF16B none .f32) (fun r => r.dag.wfB && r.boundsObl == Arg.imm 1) &&
    isErrEq (symMatmul2dTileChecked true {} 2 2 2 sF16A sF16B none .f32) expectedErr &&
    isErrEq (symMatmul2dTileChecked true {} 2 2 2 sF16A sF16B none .f16) expectedErr &&
    isErrEq (symMatmul2dTileChecked true {} 2 2 2 (mkTileSlice 5 .bf16) (mkTileSlice 6 .bf16) none .f32) expectedErr &&
    isOkP (symMatmul2dTileChecked true {} 2 2 2 sF32A sF32B none .f32) (·.dag.wfB) &&
    ([false, true]).all (fun nax => packedPairs.all fun (a, b) => isErrEq (symMatmul2dTileChecked nax {} 2 2 2 a b none .f32) expectedErr) &&
    isErrEq (symMatmul2dTileCoopChecked (.nax_16x16 false) {} 2 2 2 sF32A sF32B) "unverified NAX cooperative layout" &&
    isErrEq (symMatmul2dTileCoopChecked (.nax_16x16 true) {} 2 2 2 sF16A sF16B none .f32) expectedErr &&
    isOkP (symMatmul2dTileCoopChecked .apple9_8x8 {} 2 2 2 sF16A sF16B none .f32) (·.dag.wfB)
  let spans200 := (List.range 200).map fun i => let idx := (i * 73) % 200; span (idx % 2) (idx * 16) (idx * 16 + 16) idx
  let sweepOk := allDisjointSweep spans200 && scanSortedSpans (sortSpans spans200) &&
    !allDisjointSweep (span 0 (100 * 16 + 8) (100 * 16 + 24) 999 :: spans200) &&
    allDisjointSweep (span 0 (100 * 16 + 4) (100 * 16 + 12) 100 :: spans200) &&
    allDisjointSweep [span 1 0 100 1 false, span 1 20 80 2 false] &&
    !allDisjointSweep [span 1 0 100 2 false, span 1 10 90 1 false, span 1 30 40 2 true] &&
    !allDisjointSweep [span 1 0 100 1 true, span 1 10 20 1 false, span 1 30 40 2 false]
  let x := ExpRealExpr.var 0; let m1 := ExpRealExpr.var 1; let m2 := ExpRealExpr.var 2; let x1 := ExpRealExpr.var 3; let x2 := ExpRealExpr.var 4
  let onlineStep := ExpRealExpr.add (.mul (.add (.exp2 (.sub x m1)) (.exp2 (.sub x1 m1))) (.exp2 (.sub m1 m2))) (.exp2 (.sub x2 m2))
  let refSum := ExpRealExpr.foldSum [.exp2 (.sub x m2), .exp2 (.sub x1 m2), .exp2 (.sub x2 m2)]
  let load3 : Dag × Arg × Arg × Arg := let (d, a) := loadF32Dag {} 1 0; let (d, b) := loadF32Dag d 1 4; let (d, c) := loadF32Dag d 1 8; (d, a, b, c)
  let mkAddSqrt (d : Dag) (u v : Arg) := let (d, s) := d.opaque (.fbin .add .float true) u v; d.opaque (.fsqrt .float true) s
  let (d1, a1, b1, c1) := load3; let (d1, sq1) := mkAddSqrt d1 a1 b1
  let (d1, out1) := d1.opaque (.fbin .mul .float true) sq1 c1; let (d1, diff1) := d1.opaque (.fbin .sub .float true) out1 out1
  let (d2, a2, b2, c2) := load3; let (d2, sq2) := mkAddSqrt d2 b2 a2; let (d2, out2) := d2.opaque (.fma .float true) c2 sq2 (.imm 0)
  let (d3, sq3) := mkAddSqrt d2 a2 c2; let (d3, out3) := d3.opaque (.fbin .mul .float true) sq3 c2
  let rx := RealExpr.var 0; let ry := RealExpr.var 1; let sqSum := RealExpr.mul (.add rx ry) (.add rx ry)
  let buggy := RealExpr.add (.mul rx rx) (.mul ry ry); let good := RealExpr.add (.add (.mul rx rx) (.mul (.const 2) (.mul rx ry))) (.mul ry ry)
  let seeds := defaultSchwartzZippelSeeds 8
  naxOk && sweepOk && expPolyEquivB (.mul (.exp (.sub x m1)) (.exp (.sub m1 m2))) (.exp (.sub x m2)) &&
  expPolyEquivB onlineStep refSum && !expPolyEquivB (.exp (.sub x m1)) (.exp (.sub x m2)) &&
  expPolyEquivB (.rsqrtAtom (.add x x1)) (.rsqrtAtom (.add x1 x)) &&
  dagIdealRealEquivB d1 out1 d2 out2 && expPolyEquivB (dagToExpReal d1 diff1).2 (.const 0) && !dagIdealRealEquivB d1 out1 d3 out3 &&
  isSomeP (schwartzZippelRefuteB sqSum buggy seeds) (fun env => sqSum.eval env != buggy.eval env) && (schwartzZippelRefuteB sqSum good seeds).isNone

-- 16. roundoff-precision
open Lean AIRLean.IR AIRLean.Prove AIRLean.Verdict.PrecisionLint in
private def checkRoundoffPrecision (_ : Unit) : Bool :=
  let a : Dy := ⟨3, -2⟩; let b : Dy := ⟨-5, -3⟩; let c : Dy := ⟨7, 1⟩
  let rUpPos := (⟨13, -4⟩ : Dy).shiftRightRoundUp 2; let rUpNeg := (⟨-13, -4⟩ : Dy).shiftRightRoundUp 2
  let dyOk := (a.add b).toRat == (1 / 8 : Rat) && (a.sub b).toRat == (11 / 8 : Rat) && (a.mul c).toRat == (21 / 2 : Rat) && (a.mul Dy.zero).toRat == (0 : Rat) &&
    b.abs.toRat == (5 / 8 : Rat) && b.neg.toRat == (5 / 8 : Rat) && b.leB a && !(a.leB b) && (a.max b).toRat == a.toRat && (a.min b).toRat == b.toRat &&
    (⟨13, -4⟩ : Dy).leB rUpPos && rUpPos.toRat == (1 : Rat) && (⟨-13, -4⟩ : Dy).leB rUpNeg && rUpNeg.toRat == (-3 / 4 : Rat) &&
    ((⟨12, -4⟩ : Dy).shiftRightRoundUp 2).toRat == (3 / 4 : Rat)
  let x := dv 1 4; let fma32 := (DyEst.fma x x x).roundFmt .float false
  let sep32 := ((x.mul x).roundFmt .float false |>.add x).roundFmt .float false
  let fma32Ftz := (DyEst.fma x x x).roundFmt .float true; let fma16 := (DyEst.fma x x x).roundFmt .half false
  let fmaBf16 := (DyEst.fma x x x).roundFmt .bfloat false; let diffMixed := (x.roundFmt .float false).sub ((dv (-2) 2).roundFmt .float false)
  let tightA := Dy.pow2 (-140); let tightR := Dy.pow2 (-23); let f16Tol := Dy.pow2 (-10)
  let bt := BoundedEquivTier.boundedError (1 / 1000) (1 / 1000)
  let tolOk := fma32.withinTolB tightA tightR && sep32.withinTolB tightA (Dy.pow2 (-22)) &&
    fma32Ftz.withinTolB (Dy.pow2 (-125)) tightR && fma16.withinTolB (Dy.pow2 (-24)) f16Tol &&
    diffMixed.withinTolB (Dy.pow2 (-20)) Dy.zero && (fma32.compressErr 2).withinTolB (Dy.pow2 (-100)) (Dy.pow2 (-20)) &&
    !sep32.withinTolB tightA (Dy.pow2 (-24)) && !fma32Ftz.withinTolB tightA tightR && !fma16.withinTolB tightA tightR &&
    !fmaBf16.withinTolB (Dy.pow2 (-24)) f16Tol && !diffMixed.withinTolB (Dy.pow2 (-25)) Dy.zero &&
    bt != .bitExact && bt != .idealReal && bt.label != BoundedEquivTier.bitExact.label && bt.label != BoundedEquivTier.idealReal.label
  let ll (ls : List String) := String.intercalate "\n" ls ++ "\n"
  let mkSimpleLoopLL (name accTy accNext : String) (preLoad postLoad exitLines : List String) := ll (
    [s!"define void @{name}(half addrspace(1)* %in, half addrspace(1)* %out, i32 %n) \{", "entry:", "  br label %loop", "loop:",
     "  %i = phi i32 [ 0, %entry ], [ %inc, %loop ]", s!"  %acc = phi {accTy} [ 0.0, %entry ], [ {accNext}, %loop ]"] ++
    preLoad ++ ["  %p = getelementptr half, half addrspace(1)* %in, i32 %i", "  %v16 = load half, half addrspace(1)* %p", "  %v32 = fpext half %v16 to float"] ++
    postLoad ++ ["  %inc = add i32 %i, 1", "  %cond = icmp slt i32 %inc, %n", "  br i1 %cond, label %loop, label %exit", "exit:"] ++ exitLines ++ ["  ret void", "}"])
  let buggyLoopDirectLL := mkSimpleLoopLL "buggy_half_accum" "half" "%acc_trunc" ["  %acc32 = fpext half %acc to float"]
    ["  %sum32 = fadd float %acc32, %v32", "  %acc_trunc = fptrunc float %sum32 to half"] ["  store half %acc_trunc, half addrspace(1)* %out"]
  let buggyLoopTransLL := ll ["define void @buggy_bf16_roundtrip(float addrspace(1)* %in, float addrspace(1)* %out, i32 %n) {",
    "entry:", "  br label %header", "header:", "  %i = phi i32 [ 0, %entry ], [ %inc, %body ]",
    "  %acc = phi float [ 0.0, %entry ], [ %acc_ext, %body ]", "  %cond = icmp slt i32 %i, %n", "  br i1 %cond, label %body, label %exit", "body:",
    "  %p = getelementptr float, float addrspace(1)* %in, i32 %i", "  %v = load float, float addrspace(1)* %p", "  %sum = fadd float %acc, %v",
    "  %narrow = fptrunc float %sum to bfloat", "  %acc_ext = fpext bfloat %narrow to float", "  %inc = add i32 %i, 1", "  br label %header",
    "exit:", "  store float %acc, float addrspace(1)* %out", "  ret void", "}"]
  let buggySoftmaxLL := ll ["declare half @air.exp2.f16(half)", "declare half @air.recip.f16(half)",
    "define void @buggy_softmax(float %x, float %m, float %sum, half addrspace(1)* %out) {", "entry:",
    "  %x16 = fptrunc float %x to half", "  %m16 = fptrunc float %m to half", "  %diff16 = fsub half %x16, %m16",
    "  %e16 = call half @air.exp2.f16(half %diff16)", "  %s16 = fptrunc float %sum to half", "  %inv16 = call half @air.recip.f16(half %s16)",
    "  %norm16 = fmul half %e16, %inv16", "  %div16 = fdiv half %e16, %s16", "  %res = fadd half %norm16, %div16",
    "  store half %res, half addrspace(1)* %out", "  ret void", "}"]
  let cleanFp32LoopLL := mkSimpleLoopLL "clean_fp32_accum" "float" "%next" [] ["  %next = fadd float %acc, %v32"]
    ["  %final16 = fptrunc float %next to half", "  store half %final16, half addrspace(1)* %out"]
  let cleanFp32SoftmaxLL := ll ["declare float @air.exp2.f32(float)", "define void @clean_fp32_softmax(half %xh, float %m, float %sum, half addrspace(1)* %out) {",
    "entry:", "  %x = fpext half %xh to float", "  %diff = fsub float %x, %m", "  %e = call float @air.exp2.f32(float %diff)",
    "  %norm = fdiv float %e, %sum", "  %out16 = fptrunc float %norm to half", "  store half %out16, half addrspace(1)* %out", "  ret void", "}"]
  let cleanDiamondLL := ll ["define void @clean_diamond(i1 %c, float %a, float %b, half addrspace(1)* %out) {",
    "entry:", "  br i1 %c, label %then, label %else", "then:", "  %t16 = fptrunc float %a to half", "  br label %merge",
    "else:", "  %e16 = fptrunc float %b to half", "  br label %merge", "merge:", "  %res = phi half [ %t16, %then ], [ %e16, %else ]",
    "  store half %res, half addrspace(1)* %out", "  ret void", "}"]
  let parseFn (src name : String) := match Parse.parseModule src.toUTF8 with | .ok m => (m.function? name).map (m, ·) | .error _ => none
  let buggyOk := match parseFn buggyLoopDirectLL "buggy_half_accum", parseFn buggyLoopTransLL "buggy_bf16_roundtrip", parseFn buggySoftmaxLL "buggy_softmax" with
    | some (m1, f1), some (_, f2), some (_, f3) =>
      let l1 := ofFunction f1; let l2 := ofFunction f2; let l3 := ofFunction f3; let mod1 := ofModule m1
      mod1.length == 1 && mod1.all (fun (_, ls) => !ls.isEmpty && ls.all (·.tier == tierSuspect)) &&
      !precGateOk f1 && l1.any (fun x => x.pattern == .narrowLoopAccum && x.fkind == .half) &&
      !precGateOk f2 && l2.any (fun x => x.pattern == .narrowLoopAccum && x.fkind == .bfloat) &&
      !precGateOk f3 && l3.any (fun x => x.pattern == .narrowExpInput && x.fkind == .half) && l3.length == 3 &&
      (l1 ++ l2 ++ l3).all fun x => x.tier == tierSuspect && x.tier != tierDefinite && x.tier != tierConfirmed && x.kind == precisionKind && x.rule == precisionRule
    | _, _, _ => false
  let cleanOk := [(cleanFp32LoopLL, "clean_fp32_accum"), (cleanFp32SoftmaxLL, "clean_fp32_softmax"), (cleanDiamondLL, "clean_diamond")].all fun (src, nm) =>
    isSomeP (parseFn src nm) fun (_, f) => precGateOk f && (ofFunction f).isEmpty
  let badLL := ll ["declare half @air.exp2.f16(half)", "define void @k_bad(float %x, half addrspace(1)* %out) {",
    "entry:", "  %h = fptrunc float %x to half", "  %e = call half @air.exp2.f16(half %h)", "  store half %e, half addrspace(1)* %out", "  ret void", "}"]
  let answerOk := isOkP (answer (jo [("text", .str badLL), ("kernel", .str "k_bad")])) fun resp =>
    let s := resp.compress
    AIRLean.Verdict.contains s "\"tier\":\"suspect\"" && AIRLean.Verdict.contains s "\"rule\":\"precision-narrowing-lead\"" &&
    AIRLean.Verdict.contains s "\"pattern\":\"narrow-exp-input\"" && !(AIRLean.Verdict.contains s "\"definite\"") && !(AIRLean.Verdict.contains s "\"confirmed\"")
  dyOk && tolOk && buggyOk && cleanOk && answerOk

-- 17. abstract-domains
open AIRLean.Symb in
private def checkAbstractDomains (_ : Unit) : Bool :=
  let csSelf : Array DiffConstraint := #[⟨0, 0, -1⟩]; let csTri : Array DiffConstraint := #[⟨0, 1, 2⟩, ⟨1, 2, -5⟩, ⟨2, 0, 2⟩]
  let csZero : Array DiffConstraint := #[⟨0, 1, -2⟩, ⟨1, 2, 3⟩, ⟨2, 0, -1⟩]
  let csDisc : Array DiffConstraint := #[⟨0, 1, 10⟩, ⟨1, 2, 10⟩, ⟨5, 9, 3⟩, ⟨9, 12, -7⟩, ⟨12, 5, 2⟩]
  let diffOk := checkNegCycleB csSelf [0] && findNegCycle? csSelf == some [0] && checkNegCycleB csTri [0, 1, 2] && checkNegCycleB csTri [1, 2, 0] &&
    [[], [0, 1], [0, 2, 1], [0, 1, 3]].all (!checkNegCycleB csTri ·) && isSomeP (findNegCycle? csTri) (checkNegCycleB csTri) &&
    !checkNegCycleB csZero [0, 1, 2] && findNegCycle? csZero == none && isSomeP (findNegCycle? csDisc) (checkNegCycleB csDisc) && findNegCycle? #[] == none
  let allBV4 := (List.range 16).map (BitVec.ofNat 4); let mk (a b : BitVec 4) := WInt.mkArc a b
  let arcs : List (WInt 4) := [WInt.bot 4, WInt.top 4, WInt.const 0#4, WInt.const 15#4, mk 1#4 4#4, mk 14#4 2#4, mk 6#4 9#4, mk 10#4 5#4, mk 0#4 10#4, mk 8#4 2#4]
  let w8Add := (WInt.mkArc 250#8 255#8).add (WInt.mkArc 4#8 6#8)
  let wIntOk := arcs.all (fun a => arcs.all fun b =>
      allBV4.all (fun x => allBV4.all fun y => !(a.memB x && b.memB y) || ((a.add b).memB (x + y) && (a.sub b).memB (x - y))) &&
      allBV4.all (fun x => (!(a.memB x) || a.neg.memB (-x)) && (!(a.memB x) || (a.join b).memB x) && (!(b.memB x) || (a.join b).memB x) &&
        (!(a.memB x && b.memB x) || (a.meet b).memB x) && (((a.exactMeet b).any (·.memB x)) == (a.memB x && b.memB x))) &&
      (!a.disjointB b || allBV4.all fun x => !(a.memB x && b.memB x))) &&
    ((mk 0#4 10#4).exactMeet (mk 8#4 2#4)).length == 2 && ((mk 0#4 10#4).join (mk 8#4 2#4)).isTop &&
    (mk 1#4 4#4).disjointB (mk 6#4 9#4) && !(mk 14#4 2#4).disjointB (mk 1#4 4#4) &&
    (mk 14#4 2#4).crossUnsignedLimitB && !(mk 14#4 2#4).crossSignedLimitB &&
    (mk 6#4 9#4).crossSignedLimitB && !(mk 6#4 9#4).crossUnsignedLimitB &&
    !(mk 8#4 7#4).crossSignedLimitB && (mk 8#4 7#4).crossUnsignedLimitB && !w8Add.isTop && w8Add.start == 254#8 && w8Add.stop == 5#8
  let c4_1 : Congruence := ⟨4, 1, false⟩; let c4_3 : Congruence := ⟨4, 3, false⟩; let c6_2 : Congruence := ⟨6, 2, false⟩
  let c3 := Congruence.const 3; let c5 := Congruence.const 5
  let red (lo hi : Int) (cong : Congruence) := ({ lo, hi, cong, isBot := false } : IntervalCongruence).reduce
  let r1 := red 2 12 c4_1; let rNeg := red (-6) (-2) c4_1; let rSing := red 4 7 c4_1
  diffOk && wIntOk &&
  c4_1.add c4_3 == ⟨4, 0, false⟩ && c4_1.sub c4_3 == ⟨4, 2, false⟩ && c4_1.add c6_2 == ⟨2, 1, false⟩ &&
  c4_1.mul c4_3 == ⟨4, 3, false⟩ && (⟨4, 2, false⟩ : Congruence).mul ⟨4, 2, false⟩ == ⟨8, 4, false⟩ &&
  c3.mul c4_1 == ⟨12, 3, false⟩ && c5.sub c3 == Congruence.const 2 && c3.sub c5 == Congruence.top &&
  c4_1.join c4_3 == ⟨2, 1, false⟩ && c3.join (Congruence.const 7) == ⟨4, 3, false⟩ &&
  c4_1.disjointB c4_3 && c4_1.disjointB c6_2 && !c4_1.disjointB ⟨6, 3, false⟩ && c3.disjointB c5 && !c3.disjointB c3 &&
  !r1.isBot && r1.lo == 5 && r1.hi == 9 && !rNeg.isBot && rNeg.lo == -3 && rNeg.hi == -3 &&
  !rSing.isBot && rSing.lo == 5 && rSing.hi == 5 && rSing.cong == Congruence.const 5 && (red 2 4 c4_1).isBot && (red 10 20 c5).isBot &&
  (List.range 66).all (fun n => isPow2B n == ([1, 2, 4, 8, 16, 32, 64] : List Nat).contains n) &&
  exactLog2? 0 == none && exactLog2? 1 == some 0 && exactLog2? 32 == some 5 && exactLog2? 48 == none &&
  Pow2Abs.ofNat 16 == .exact 4 && (Pow2Abs.exact 3).mul (.exact 5) == .exact 8 &&
  (Pow2Abs.exact 3).join (.exact 5) == .anyPow2 && (Pow2Abs.exact 4).join (.exact 4) == .exact 4 &&
  (StrideMod.toCongruence 4 1).disjointB (StrideMod.toCongruence 8 3) && !(StrideMod.toCongruence 4 1).disjointB (StrideMod.toCongruence 8 5)

-- 18. checkers-corollaries
open AIRLean.IR AIRLean.Prove AIRLean.Overflow AIRLean.Verdict.FeatureCheck in
private def checkCheckersCorollaries (_ : Unit) : Bool :=
  let chkMat {n : Nat} (T : (Fin n → Fin n → Nat) → (Fin n → Fin n → Nat)) :=
    let M : Fin n → Fin n → Nat := fun r c => r.val * 100 + c.val; let MT := T M; let MTT := T MT; let idxs := List.finRange n
    idxs.all fun r => idxs.all fun c => MT r c == M c r && MTT r c == M r c
  let foldOk := ([8, 16, 32] : List Nat).all (fun w => allIntOps.all fun op =>
      let f (i j : Nat) := BitVec.ofNat w ((i * 37 + j * 13 + 7) ^^^ (i * j * 5))
      let lhs := doubleFoldBV op w 5 7 f; let flat := foldBV op (op.ident w) ((List.range 5).flatMap fun i => (List.range 7).map fun j => f i j)
      lhs == doubleFoldBV op w 7 5 (fun j i => f i j) && lhs == flat && doubleFoldBV op w 0 4 f == op.ident w && doubleFoldBV op w 4 0 f == op.ident w) &&
    chkMat (transpose4x4 (α := Nat)) && chkMat (transpose8x8 (α := Nat)) && chkMat (transposeWxW 4 (α := Nat)) && chkMat (transposeWxW 8 (α := Nat)) && chkMat (transposeWxW 5 (α := Nat))
  let init : BitVec 32 := 0xFFFFFFF0#32; let (fin, rets) := runFetchAddSeq init (List.replicate 16 4)
  let (_, varRets) := runFetchAddSeq (0#16) [1, 3, 2, 5, 7, 11]
  let trace : List (CasStep Nat Nat) := [.cas 0 0 10, .cas 1 0 11, .otherWrite 99, .cas 2 0 12, .cas 3 0 13]
  let r0 : ORun := { base := 10, stride := 4, count := 0 }; let rZero : ORun := { base := 7, stride := 0, count := 3 }; let rStrided : ORun := { base := 16, stride := 4, count := 5 }
  let o1 := ([0, 4, 8, 12, 16] : List Nat).foldl Offs.pushSingle Offs.empty
  let o2 := o1.pushRun { base := 20, stride := 4, count := 3 }; let o3 := o2.pushRun { base := 100, stride := 8, count := 3 }
  let slotsOk := fin == init + BitVec.ofNat 32 64 && rets.length == 16 && rets.eraseDups.length == 16 && varRets.length == 6 && varRets.eraseDups.length == 6 &&
    casWinners 0 trace == [(0, 0)] && casWinners 5 trace == [] && rclassCompatibleB [] && rclassCompatibleB [.add, .add, .add] && rclassCompatibleB [.smax, .smax] &&
    !rclassCompatibleB [.plain] && !rclassCompatibleB [.add, .or] && !rclassCompatibleB [.umin, .smin] &&
    freeKeyB [(0, .plain), (0, .plain)] && !freeKeyB [(0, .plain), (1, .plain)] && freeKeyB [(0, .add), (1, .add), (2, .add)] && !freeKeyB [(0, .add), (1, .xor)] &&
    !r0.contains 10 && rZero.contains 7 && !rZero.contains 8 && (List.range 64).all (fun x => rStrided.contains x == rStrided.expand.contains x) &&
    o1.revRuns.length == 1 && o1.expand == [0, 4, 8, 12, 16] && o2.revRuns.length == 1 && o2.expand == [0, 4, 8, 12, 16, 20, 24, 28] &&
    o3.revRuns.length == 2 && o3.expand == [0, 4, 8, 12, 16, 20, 24, 28, 100, 108, 116] && o3.contains 24 && o3.contains 108 && !o3.contains 26 && !o3.contains 104
  let i32 := Ty.int 32; let i16 := Ty.int 16
  let sLeads := scanShiftCountLeads (mk1FnMod "k_shift" [{ ty := i32, name := "x" }, { ty := i16, name := "y" }] #[
    ins (some "ok1") i32 (.bin .shl (.local "x" i32) (.int i32 31)) 10, ins (some "bad1") i32 (.bin .shl (.local "x" i32) (.int i32 32)) 11,
    ins (some "bad2") i16 (.bin .ashr (.local "y" i16) (.int i16 (-1))) 12, vIns (.ret none) 13])
  let cBuf : BufferBinding := { slot := 0, base := 100, size := 64, isConst := true }; let mOvlp : BufferBinding := { slot := 1, base := 132, size := 64, isConst := false }
  let mDisj : BufferBinding := { slot := 2, base := 164, size := 64, isConst := false }; let cOvlp : BufferBinding := { slot := 3, base := 120, size := 32, isConst := true }
  let mEmpty : BufferBinding := { slot := 4, base := 120, size := 0, isConst := false }
  let aLeads := scanPrivateScopedAtomics (mk1FnMod "k_atomic" [] #[
    ins (some "r0") i32 (.atomicrmw .add (.local "priv" (.ptr i32 0)) (.int i32 1) .monotonic) 20,
    ins (some "r1") i32 (.call "air.atomic.fetch_add.i32" .void [.local "priv" (.ptr i32 0), .int i32 1, .int i32 2] []) 21,
    ins (some "r2") i32 (.atomicrmw .add (.local "dev" (.ptr i32 1)) (.int i32 1) .monotonic) 22,
    ins (some "r3") i32 (.atomicrmw .add (.local "tg" (.ptr i32 3)) (.int i32 1) .monotonic) 23, vIns (.ret none) 24])
  let shiftOk := !shiftCountOobB 32 (0#32) && !shiftCountOobB 32 (31#32) && shiftCountOobB 32 (32#32) && shiftCountOobB 32 (63#32) &&
    shiftCountOobB 16 (16#16) && !shiftCountOobB 16 (15#16) && sLeads.length == 2 && sLeads.all (·.tier == "SUSPECT") && sLeads.map (·.line) == [11, 12] &&
    loopCounterCanWrap32B 2147483647 256 && !loopCounterCanWrap32B 2147483392 256 && loopCounterCanWrap32B 2147483393 256 && !loopCounterCanWrap32B 0 256 &&
    !loopCounterCanWrap32B 2147483647 0 && !loopCounterCanWrap32B 1000000 256 && !alignOkB 0 0 && alignOkB 0 4 && alignOkB 16 4 && !alignOkB 18 4 &&
    sliceAlignOkB 16 12 4 && !sliceAlignOkB 16 2 4 && constMutOverlapB cBuf mOvlp && constMutOverlapB mOvlp cBuf && !constMutOverlapB cBuf mDisj &&
    !constMutOverlapB cBuf cOvlp && !constMutOverlapB cBuf mEmpty && (checkConstMutBindings [cBuf, mOvlp, mDisj, cOvlp, mEmpty]).length == 2 &&
    privateScopedAtomicB 0 1 && privateScopedAtomicB 0 2 && !privateScopedAtomicB 0 0 && !privateScopedAtomicB 1 1 && !privateScopedAtomicB 3 2 &&
    aLeads.length == 2 && aLeads.all (·.tier == "SUSPECT") && aLeads.map (·.line) == [20, 21]
  let f32 := Ty.float .float
  let cleanMod := mk1FnMod "k_clean" [{ ty := .ptr f32 1, name := "out" }, { ty := .ptr f32 3, name := "smem" }, { ty := .int 32, name := "tid" }]
    #[ins (some "v") f32 (.load f32 (.local "smem" (.ptr f32 3)) (some 4)) 1, vIns (.store (.local "v" f32) (.local "out" (.ptr f32 1)) (some 4)) 2, vIns (.ret none) 3]
    [{ name := "k_clean", args := [{ index := 0, kind := .buffer, addressSpace := some 1 }, { index := 1, kind := .threadgroup, addressSpace := some 3 }, { index := 2, kind := .builtin, builtin := some "air.thread_position_in_grid" }] }]
  let optEq (v : Bool) : Option Bool → Bool | none => true | some e => v == e
  let featCases : List (Module × Option Bool × Option Bool × Option Bool × Option Bool × Option Bool × Option Bool × Bool) := [
    (cleanMod, none, none, none, none, none, some true, true),
    (mk1FnMod "k_exp" [{ ty := f32, name := "x" }] #[ins (some "y") f32 (.call "air.fast_exp.f32" (.func f32 [f32] false) [.local "x" f32] []) 5, vIns (.ret none) 6], some true, some false, some false, some true, some true, some false, false),
    (mk1FnMod "k_ind" [] #[vIns (.call "%fp" (.func .void [] false) [] []) 7, vIns (.ret none) 8], some false, some false, some false, some false, some false, none, false),
    ({ globals := [{ name := "g_closure", ty := .int 32, as := 8, init := none, isConst := false }] }, some false, none, some false, none, none, some false, false),
    (mk1FnMod "k_asm" [] #[vIns (.call "asm" (.func .void [] false) [] []) 9, vIns (.ret none) 10], some false, none, some false, none, none, some false, false),
    (mk1FnMod "k_i2p" [{ ty := .int 64, name := "raw" }] #[ins (some "p") (.ptr i32 1) (.cast .inttoptr (.local "raw" (.int 64)) (.ptr i32 1)) 11, vIns (.ret none) 12], some true, some false, some false, some false, some true, none, false)]
  foldOk && slotsOk && shiftOk && isClean cleanMod &&
  featCases.all fun (m, sb, sc, pr, ov, na, allS, dqEmpty) =>
    let s := checkModuleFeatures m
    optEq s.stageB sb && optEq s.stageC sc && optEq s.prove pr && optEq s.overflow ov && optEq s.nan na && optEq s.allSupported allS && s.disqualifiers.isEmpty == dqEmpty

-- 19. prove-trust
open Lean AIRLean.IR AIRLean.Prove AIRLean.Prove.RealBridge AIRLean.Prove.RedundantBarrier
  AIRLean.Symb AIRLean.Sem.Group AIRLean.Verdict AIRLean.Verdict.Assumptions AIRLean.Verdict.Trust AIRLean.Cmd.ProveCheck in
private def checkProveTrust (_ : Unit) : Bool :=
  let x := dv 1 4; let posNorm := dv 1 2; let nearZero := dv (-1) 1; let sA := dv 2 3; let sB := dv 2 3
  let noisyA : DyEst := { lo := dy 2, hi := dy 3, absErr := dy 3, relErr := Dy.zero }
  let p05Ok :=
    Dy.appleRoundEta .bfloat false == Dy.ftzTau .bfloat && Dy.appleRoundEta .bfloat true == Dy.ftzTau .bfloat &&
    Dy.appleRoundEta .half false == Dy.subnormalEta .half && Dy.appleRoundEta .half true == Dy.subnormalEta .half &&
    Dy.appleRoundEta .float false == Dy.subnormalEta .float && Dy.appleRoundEta .float true == Dy.ftzTau .float &&
    (Dy.rneOverflow .half).toRat == (65520 : Rat) && ((dv 0 65504).roundFmtChecked? .half false).isSome && ((dv 0 65520).roundFmtChecked? .half false).isNone &&
    (x.roundFmt .bfloat true).relErr.ltB (x.fmaRoundFmt .bfloat false).relErr && (x.fmaRoundFmtChecked? .bfloat false).isSome &&
    ((DyEst.var (dy 0) (Dy.rneOverflow .float)).fmaRoundFmtChecked? .bfloat false).isNone &&
    posNorm.subnormalFreeB .float && (posNorm.flushInput .float true).absErr == Dy.zero &&
    !nearZero.subnormalFreeB .float && (nearZero.flushInput .float true).absErr == Dy.ftzTau .float && (nearZero.flushInput .half true).absErr == Dy.zero &&
    (x.roundAddFmt .float false).absErr == Dy.zero && (x.roundAddFmt .half true).absErr == Dy.zero &&
    (x.roundAddFmt .float true).absErr == Dy.ftzTau .float && (x.roundAddFmt .bfloat false).absErr == Dy.ftzTau .bfloat &&
    (DyEst.select (dv 0 1) (dv 10 11) true).absErr == Dy.zero && (dy 11).leB (DyEst.select (dv 0 1) (dv 10 11) false).absErr &&
    DyEst.sterbenzExactB sA sB .float false && DyEst.sterbenzExactB sA sB .half true && !DyEst.sterbenzExactB sA sB .float true &&
    !DyEst.sterbenzExactB sA sB .bfloat false && !DyEst.sterbenzExactB noisyA sB .float false && (DyEst.subRoundFmt sA sB .float false).relErr == Dy.zero &&
    Dy.intToFloatCanOverflow 16 .half && !Dy.intToFloatCanOverflow 15 .half && !Dy.intToFloatCanOverflow 64 .float &&
    Dy.intToFloatCanOverflow 128 .float && !Dy.intToFloatCanOverflow 1023 .double && Dy.intToFloatCanOverflow 1024 .double
  let p06Ok :=
    let qnan32 : Nat := 0x7fc00000; let dEmpty : Dag := {}
    let (d0, inp) := dEmpty.inputByte (loc 1 0 0)
    let (dDia, cur) := (List.range 24).foldl (fun (d, c) _ => d.opaque (.fbin .add .float false) c c) (d0, inp)
    let x0 := ExpRealExpr.var 0; let x1 := ExpRealExpr.var 1; let m1 := ExpRealExpr.var 2; let m2 := ExpRealExpr.var 3
    let rFold1 : ExpRat := ⟨ExpPoly.const 1, (ExpPoly.const 2).mul (ExpPoly.mkExp (ExpPoly.var 0))⟩
    let rFold2 : ExpRat := ⟨(ExpPoly.const (1 / 2)).mul (ExpPoly.mkExp (ExpPoly.var 0).neg), ExpPoly.const 1⟩
    let smNum1 := ExpPoly.ofExpr (.exp (.sub x0 m1)); let smDen1 := ExpPoly.ofExpr (.add (.exp (.sub x0 m1)) (.exp (.sub x1 m1)))
    let smNum2 := ExpPoly.ofExpr (.exp (.sub x0 m2)); let smDen2 := ExpPoly.ofExpr (.add (.exp (.sub x0 m2)) (.exp (.sub x1 m2)))
    let la := LatticeExpr.leaf x0; let lb := LatticeExpr.leaf x1; let lc := LatticeExpr.leaf m1
    let maxTree1 := LatticeExpr.bin .fmax (.bin .fmax la lb) lc; let maxTree2 := LatticeExpr.bin .fmax lc (.bin .fmax lb (.bin .fmax la la))
    let mkMax3 (f : Dag → Arg → Arg → Arg → Dag × Arg) :=
      let (d, a) := ({} : Dag).inputByte (loc 1 0 0); let (d, b) := d.inputByte (loc 1 0 1); let (d, c) := d.inputByte (loc 1 0 2); f d a b c
    let (dm1, dabc1) := mkMax3 fun d a b c => let (d, ab) := d.opaque (.fminmax true .float false) a b; d.opaque (.fminmax true .float false) ab c
    let (dm2, dabc2) := mkMax3 fun d a b c => let (d, cb) := d.opaque (.fminmax true .float false) c b; let (d, aa) := d.opaque (.fminmax true .float false) a a; d.opaque (.fminmax true .float false) cb aa
    let seeds := ProveCheck.defaultExpSeeds 8; let eExpA := ExpRealExpr.exp x0; let eExpB := ExpRealExpr.exp x1
    let eExp2A := ExpRealExpr.exp2 x0; let eExp2B := ExpRealExpr.exp2 x1
    AtomKey.fuelLimit false 7 != AtomKey.fuelLimit true 7 &&
    [("air.exp", "air.fast_exp"), ("air.exp2", "air.fast_exp2"), ("air.rsqrt", "air.fast_rsqrt")].all (fun (a, b) => transcendentalAtomKey a [] != transcendentalAtomKey b []) &&
    !(dagToExpReal? dEmpty (.imm qnan32) (some .float)).isOk && !dagIdealRealEquivB dEmpty (.imm qnan32) dEmpty (.imm qnan32) (some .float) &&
    !(dagToExpReal? dEmpty (.node 99) (some .float)).isOk && !dagIdealRealEquivB dEmpty (.node 99) dEmpty (.node 99) (some .float) &&
    !(dagToExpRealAux dEmpty false 0 (some .float) {} {} (.imm 0)).isOk && (dagToExpReal? dDia cur (some .float)).isOk &&
    expRatEquivB rFold1 rFold2 && (smDen1.monoQuotient? smDen2).isSome && expRatEquivB ⟨smNum1, smDen1⟩ ⟨smNum2, smDen2⟩ &&
    !expRatEquivB ⟨smNum1, smDen1⟩ ⟨ExpPoly.ofExpr (.exp (.sub x1 m2)), smDen2⟩ && !expRatEquivB ⟨ExpPoly.const 1, ExpPoly.zero⟩ ⟨ExpPoly.const 1, ExpPoly.zero⟩ &&
    latticeEquivB .fmax maxTree1 maxTree2 && latticeEquivB .fmin (.bin .fmin la (.bin .fmin lb lc)) (.bin .fmin (.bin .fmin lc lb) la) &&
    !latticeEquivB .fmax maxTree1 (.bin .fmax la lb) && dagIdealRealEquivB dm1 dabc1 dm2 dabc2 (some .float) &&
    [(eExpA, eExpB), (eExp2A, eExp2B), (eExpA, eExp2A), (.mul eExpA eExpA, .sub (.mul (.const 2) eExpA) (.const 1))].all
      (fun (a, b) => (schwartzZippelRefuteExpDualB a b seeds).isSome) &&
    (schwartzZippelRefuteExpDualB (.mul (.exp (.sub x0 m1)) (.exp (.sub m1 m2))) (.exp (.sub x0 m2)) seeds).isNone
  let l := loc 1 0 0
  let sUnique := mkTSum [] [(l, .imm 1)] #[(l, .imm 7), (l, .imm 7)]
  let sConflict := mkTSum [] [(l, .imm 1)] #[(l, .imm 5), (l, .imm 7)]
  let sOther := mkTSum [] [(l, .imm 1)] #[(l, .imm 7)]
  let e1DynW : IntervalFp := #[{ writeRegions := [(3, 0)] }, {}]; let e1Dev : IntervalFp := #[{ writes := [l] }, {}]; let e2Dev : IntervalFp := #[{}, { reads := [l] }]
  let p08Ok := (writeValMap sUnique).get? l == some (some (Arg.imm 7)) && (writeValMap sConflict).get? l == some none &&
    ((writeValMap sConflict).get? l).join == none && isOkP ((benignRaceCheck #[sUnique, sOther]).run {}) (·.1.isEmpty) &&
    !((benignRaceCheck #[sConflict, sOther]).run {}).isOk &&
    [#[{}, { reads := [loc 3 0 8] }], #[{}, { writes := [loc 3 0 8] }], #[{}, { regions := [(3, 0)] }], #[{}, { writeRegions := [(3, 0)] }]].all (!barrierRedundantB e1DynW ·) &&
    barrierRedundantB e1DynW #[{}, { reads := [loc 3 1 0], writeRegions := [(3, 1)] }] && !barrierRedundantB e1Dev e2Dev &&
    barrierRedundantForSpaceB (memFlagsMatchSpace 2) e1Dev e2Dev && !barrierRedundantForSpaceB (memFlagsMatchSpace 1) e1Dev e2Dev &&
    !barrierRedundantForSpaceB (memFlagsMatchSpace 3) e1Dev e2Dev && barrierRedundantForSpaceB (fun _ => true) e1Dev e2Dev == barrierRedundantB e1Dev e2Dev
  let trIdeal := Trust.forFinding "prove" "equiv" "ideal-real"; let trExact := Trust.forFinding "prove" "prove" "prove"
  let proveClaim : Seal.Claim := { source := "prove", kind := "equiv", tier := Seal.DEFINITE, kernel := "k", line := none, rule := "ideal-real", observed := "", hasThread := false }
  let rfAliased : RuntimeFacts := { aliasedBuffers := true, multiBackingBufs := true }
  let trViolated := Trust.forFindingWith "prove" "equiv" "ideal-real" false (some rfAliased)
  let fDef : Finding := { kind := "equiv", tier := DEFINITE, kernel := "k", message := "m", origin := "", address := .null, thread := .null, otherThread := .null, details := jo [("trust", trViolated.toJson)] }
  let fConf := { fDef with tier := CONFIRMED }
  let bA : Buf := { slot := 0, name := "a", ty := .int 32 false, count := 1 }; let bOut : Buf := { slot := 1, name := "out", ty := .int 32 false, count := 1 }
  let spTwo : Spec := { bufs := #[bA, bOut], aliases := [("out_view", "out", 0)] }; let spOne : Spec := { bufs := #[bA, bOut], aliases := [("out", "a", 0)] }
  p05Ok && p06Ok && p08Ok && Assumptions.registry.length == 25 && Assumptions.isKnown "A-OPAQUE-POINTWISE" &&
  TriggerState.violated.toJson == Json.str "violated" && trIdeal.decider == "proveCheck" && trIdeal.assumptions.contains "A-IDEAL-REAL" &&
  trIdeal.assumptions.contains "A-PROVE-DISJOINT-BUFS" && trIdeal.assumptions.contains "A-OPAQUE-POINTWISE" &&
  trExact.decider == "proveCheck" && trExact.assumptions.contains "A-PROVE-DISJOINT-BUFS" && trExact.assumptions.contains "A-OPAQUE-POINTWISE" &&
  Seal.allowed proveClaim == [("proveCheck", "prove")] &&
  Trust.refineOne rfAliased "A-PROVE-DISJOINT-BUFS" .triggered == .violated &&
  Trust.refineOne { aliasedBuffers := false, multiBackingBufs := false } "A-PROVE-DISJOINT-BUFS" .triggered == .notApplicable &&
  Trust.refineOne { aliasedBuffers := false, multiBackingBufs := true } "A-PROVE-DISJOINT-BUFS" .triggered == .triggered &&
  Trust.gateTier trViolated CONFIRMED == SUSPECT && Trust.gateTier trViolated DEFINITE == SUSPECT &&
  assumptionGate fDef trViolated.assumptionStates == (true, SUSPECT) && assumptionGate fConf trViolated.assumptionStates == (true, SUSPECT) &&
  assumptionGateJson fDef == (true, SUSPECT) && assumptionGateJson fConf == (true, SUSPECT) &&
  (ProveCheck.backingBufs spTwo).size == 2 && !(ProveCheck.assumptionFields spTwo).isEmpty &&
  (ProveCheck.backingBufs spOne).size == 1 && (ProveCheck.assumptionFields spOne).isEmpty

-- 20. roundoff-ext
open AIRLean.Prove AIRLean.IR AIRLean.Sem in
private def checkRoundoffExt (_ : Unit) : Bool :=
  let x := DyAffine.var 0 (dy (-1)) (dy 1); let y := DyAffine.var 1 (dy 2) (dy 6); let z := DyAffine.var 0 (dy 0) (dy 2); let w := DyAffine.var 2 (dy (-1)) (dy 1)
  let diffXX := x.sub x; let cancelXY := (x.add y).sub x; let xSq := x.mul x; let zSq := z.mul z; let xw := x.mul w
  let ivEq (a : DyAffine) (l h : Rat) := a.toInterval.1.toRat == l && a.toInterval.2.toRat == h
  let affOk := diffXX.x0.toRat == 0 && diffXX.noise.isEmpty && diffXX.rem == Dy.zero && ivEq diffXX 0 0 && ivEq cancelXY 2 6 && cancelXY.noise.length == 1 &&
    xSq.x0.toRat == (1 / 2 : Rat) && xSq.rem.toRat == (1 / 2 : Rat) && xSq.noise.isEmpty && ivEq xSq 0 1 &&
    zSq.x0.toRat == (3 / 2 : Rat) && zSq.rem.toRat == (1 / 2 : Rat) && ivEq zSq (-1) 4 && xw.x0.toRat == 0 && xw.rem.toRat == 1 && ivEq xw (-1) 1 &&
    ivEq y.neg (-6) (-2) && ivEq (DyAffine.const (dy 3)) 3 3
  let pos := dv 2 4; let straddle := dv (-1) 1; let num := DyEst.var Dy.one (dy 2)
  let noisyZero : DyEst := { lo := ⟨1, -4⟩, hi := Dy.one, absErr := ⟨1, -3⟩, relErr := Dy.zero }
  let narrow : DyEst := { lo := dy 4, hi := ⟨65, -4⟩, absErr := Dy.zero, relErr := Dy.pow2 (-20) }
  let zeroTouch : DyEst := { lo := Dy.zero, hi := dy 4, absErr := Dy.pow2 (-20), relErr := Dy.zero }
  let invOk :=
    isSomeP (pos.inv? 32) (fun e => e.lo.leB ⟨1, -2⟩ && (⟨1, -2⟩ : Dy).leB e.lo && e.hi.leB ⟨1, -1⟩ && (⟨1, -1⟩ : Dy).leB e.hi && e.absErr.toRat == 0 && e.relErr.toRat == 0) &&
    isSomeP ((dv (-4) (-2)).inv? 32) (fun e => e.lo.toRat == (-1 / 2 : Rat) && e.hi.toRat == (-1 / 4 : Rat)) &&
    straddle.inv?.isNone && (DyEst.var Dy.zero (dy 2)).inv?.isNone && noisyZero.inv?.isNone &&
    isSomeP (num.div? (pos.roundFmt .float false) 48) (fun q => q.lo.leB ⟨1, -2⟩ && Dy.one.leB q.hi && q.withinTolB (Dy.pow2 (-20)) (Dy.pow2 (-20))) &&
    (num.div? straddle).isNone && isSomeP ((dv 4 9).sqrt? 24) (fun s => s.lo.toRat == 2 && s.hi.toRat == 3) &&
    isSomeP (narrow.sqrt? 24) (fun s => s.relErr.ltB ⟨3, -22⟩) &&
    isSomeP ((DyEst.var Dy.zero (dy 4)).sqrt? 16) (fun s => s.lo.toRat == 0 && s.hi.toRat == 2 && s.absErr.toRat == 0) &&
    zeroTouch.sqrt?.isNone && (dv (-1) 4).sqrt?.isNone
  let e1 := (dv 1 2).roundFmt .float false; let e2 := (dv 3 5).roundFmt .float false; let e3 := (dv (-2) 4).roundFmt .float false
  let u := Dy.unitRoundoff .float; let eta := Dy.appleRoundEta .float true; let s123 := DyEst.permInvariantSum [e1, e2, e3] u eta
  let r1 := e1.approxUlpFmt 1 .float true; let r4 := e1.approxUlpFmt 4 .float true; let rBase := e1.appleRoundFmt .float true
  let noisy : DyEst := { lo := dy 4, hi := dy 8, absErr := Dy.pow2 (-20), relErr := Dy.pow2 (-22) }
  let tRel := noisy.tighten true 32; let tAbs := noisy.tighten false 32
  let (aDual, rDual) := noisy.tightenDual (dy 10) (Dy.pow2 (-10)) 32; let (aDual2, rDual2) := noisy.tightenDual (Dy.pow2 (-16)) (dy 1) 32
  let x12 := dv 1 2; let dRne := x12.roundDir .rne .half false; let dRtz := x12.roundDir .rtz .half false
  let lo := dy 0; let hi := dy 1; let half : Dy := ⟨1, -1⟩; let qtr : Dy := ⟨1, -2⟩; let threeQtr : Dy := ⟨3, -2⟩
  let alwaysTrue : Dy → Dy → Bool := fun _ _ => true
  let build a b : DyEst := let x16 := (DyEst.var a b).roundFmt .half false; match x16.inv? 32 with | some invX => (x16.mul invX).roundFmt .half false | none => dv (-100) 100
  let tightAtol : Dy := ⟨5, -10⟩
  let comboOk := [[e1, e3, e2], [e2, e1, e3], [e2, e3, e1], [e3, e1, e2], [e3, e2, e1]].all (fun ps => DyEst.permInvariantSum ps u eta == s123) &&
    s123.lo.toRat == 2 && s123.hi.toRat == 11 && s123.withinTolB (Dy.pow2 (-18)) Dy.zero && !s123.withinTolB (Dy.pow2 (-30)) Dy.zero &&
    r1.relErr.toRat == rBase.relErr.toRat && r1.absErr.toRat == rBase.absErr.toRat && r1.relErr.ltB r4.relErr &&
    r4.withinTolB (Dy.pow2 (-120)) (Dy.pow2 (-20)) && !r4.withinTolB (Dy.pow2 (-120)) (Dy.pow2 (-23)) &&
    tRel.absErr == Dy.zero && tRel.relErr.toRat == (Dy.pow2 (-22)).toRat + (Dy.pow2 (-22)).toRat &&
    tAbs.relErr == Dy.zero && tAbs.absErr.toRat == noisy.totalErr.toRat && e3.tighten true 32 == e3 &&
    aDual.ltB (dy 1) && rDual.ltB (Dy.pow2 (-10)) && aDual2.ltB (Dy.pow2 (-16)) && rDual2.ltB (Dy.pow2 (-18)) &&
    (Dy.dirUnitRoundoff .rne .half).toRat == (Dy.unitRoundoff .half).toRat &&
    ([.rtz, .rtp, .rtn] : List RoundDir).all (fun d => (Dy.dirUnitRoundoff d .half).toRat == 2 * (Dy.unitRoundoff .half).toRat) &&
    dRne.withinTolB (Dy.pow2 (-24)) (Dy.pow2 (-11)) && !dRtz.withinTolB (Dy.pow2 (-24)) (Dy.pow2 (-11)) &&
    dRtz.withinTolB (Dy.pow2 (-23)) (Dy.pow2 (-10)) && x12.roundDir .rtp .half false == dRtz && x12.roundDir .rtn .half false == dRtz &&
    checkDichotomyB lo hi [(lo, half), (half, hi)] alwaysTrue && checkDichotomyB lo hi [(⟨-1, -2⟩, threeQtr), (qtr, ⟨5, -2⟩)] alwaysTrue &&
    [[], [(lo, qtr), (half, hi)], [(qtr, hi)], [(lo, threeQtr)], [(lo, half), (hi, half), (half, hi)]].all (!checkDichotomyB lo hi · alwaysTrue) &&
    !checkDichotomyB lo hi [(lo, half), (half, hi)] (fun a _ => a.leB lo) && !(build (dy 1) (dy 4)).withinTolB tightAtol Dy.zero &&
    checkDichotomyB (dy 1) (dy 4) [(dy 1, ⟨3, -1⟩), (⟨3, -1⟩, dy 2), (dy 2, dy 3), (dy 3, dy 4)] (fun a b => (build a b).withinTolB tightAtol Dy.zero)
  let bfBits := Float.roundBf false 1 (-127) false; let x127 := signedDyRat false 1 (-127); let err127 := (0 - x127).abs
  let roundECases : List (FKind × Bool × UInt64 × Int) := [
    (.half, false, 3, -1), (.half, true, 4095, -11), (.half, false, 1, -25), (.half, false, 65519, 0),
    (.bfloat, false, 511, -8), (.float, true, 16777217, -23), (.double, false, 9007199254740993, -52)]
  affOk && invOk && comboOk && bfBits == 0 && floatBitsToRat? .bfloat bfBits == some (0 : Rat) &&
  decide (err127 ≤ (Dy.unitRoundoff .bfloat).toRat * x127.abs + (Dy.appleRoundEta .bfloat false).toRat) &&
  !decide (err127 ≤ (Dy.unitRoundoff .bfloat).toRat * x127.abs + (Dy.subnormalEta .bfloat).toRat) &&
  roundECases.all (fun (fk, ng, m, e) => isSomeP (floatBitsToRat? fk (Float.roundE fk ng m e false)) fun impl' =>
    let x := signedDyRat ng m.toNat e; decide ((impl' - x).abs ≤ (Dy.unitRoundoff fk).toRat * x.abs + (Dy.subnormalEta fk).toRat)) &&
  ((DyEst.const (dy 65519)).roundFmtChecked? .half false).isSome && ((DyEst.const (dy 65520)).roundFmtChecked? .half false).isNone &&
  ((dv 1 100).fmaRoundFmtChecked? .bfloat true).isSome && ((DyEst.const (Dy.rneOverflow .bfloat)).fmaRoundFmtChecked? .bfloat true).isNone

-- Suite registry & CLI entrypoint

private def suites : List (String × (Unit → Bool)) :=
  [ ("relsim", checkRelSim), ("fpcert", checkFpCert), ("universal-safety", checkUniversalSafety)
  , ("verified-rewrites", checkVerifiedRewrites), ("report-lint-diff", checkReportLintDiff)
  , ("opt-gate", checkOptGate), ("dag-packing", checkDagPacking), ("atomic-benign", checkAtomicBenign)
  , ("replay-affine", checkReplayAffine), ("segment-census", checkSegmentCensus)
  , ("fold-ideal-real", checkFoldIdealReal), ("redundant-barrier", checkRedundantBarrier)
  , ("tensor-bridge", checkTensorBridge), ("loops-divmod", checkLoopsDivmod)
  , ("prove-wiring", checkProveWiring), ("roundoff-precision", checkRoundoffPrecision)
  , ("abstract-domains", checkAbstractDomains), ("checkers-corollaries", checkCheckersCorollaries)
  , ("prove-trust", checkProveTrust), ("roundoff-ext", checkRoundoffExt) ]

private def ioSuites : List (String × (Unit → IO Bool)) :=
  suites.map (fun (name, fn) => (name, fun () => pure (fn ()))) ++ AIRLean.Cmd.NativeSuiteWaves.waveAndCoreSuites

private def matchesFilter (filters : List String) (name : String) : Bool :=
  filters.isEmpty || filters.any fun pat => !pat.isEmpty && (name == pat || AIRLean.Verdict.contains name pat)

def main (args : List String) : IO UInt32 := do
  let selected := ioSuites.filter fun (name, _) => matchesFilter args name
  if selected.isEmpty then
    IO.eprintln s!"native-suite: no suites matched {args} (available: {String.intercalate ", " (ioSuites.map Prod.fst)})"
    return 2
  let results : List (String × Bool) ←
    if selected.length ≤ 1 then selected.mapM fun (name, run) => do
      let ok ← try run () catch _ => pure false
      pure (name, ok)
    else do
      let tasks ← selected.mapM fun (name, run) => do
        let t ← IO.asTask (prio := .dedicated) (run ())
        pure (name, t)
      tasks.mapM fun (name, t) => pure (name, match t.get with | .ok ok => ok | .error _ => false)
  let mut passed : Nat := 0
  for (name, ok) in results do
    if ok then IO.println s!"PASS {name}"; passed := passed + 1 else IO.println s!"FAIL {name}"
  IO.println s!"native-suite: {passed}/{selected.length} passed"
  return if passed == selected.length then 0 else 1

end AIRLean.Cmd.NativeSuite
