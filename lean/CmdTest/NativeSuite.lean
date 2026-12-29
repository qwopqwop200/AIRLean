import Lean.Data.Json
import AIRLean.IR.Parse
import AIRLean.IR.Devirt
import AIRLean.Hazard.HeapAlias
import AIRLean.Hazard.RaytraceCheckDefs
import AIRLean.Hazard.RenderPassCheckDefs
import AIRLean.Hazard.TraceExtract
import AIRLean.JsonUtil
import AIRLean.Overflow.ShiftAlignCheck
import AIRLean.Prove.FastDivmodDefs
import AIRLean.Prove.PrecisionGate
import AIRLean.Sem.AffineRun
import AIRLean.Sem.EvalDriver
import AIRLean.Sem.Float
import AIRLean.Sem.MeshCheckDefs
import AIRLean.Sem.QuadUniformDefs
import AIRLean.Sem.RaceDet
import AIRLean.Sem.ReplayPrefix
import AIRLean.Sem.Texture
import AIRLean.Symb.Congruence
import AIRLean.Symb.DiffBound
import AIRLean.Symb.WrappedInterval
import AIRLean.Verdict.Assumptions
import AIRLean.Verdict.DiffCheck
import AIRLean.Verdict.FeatureCheck
import AIRLean.Verdict.Guards
import AIRLean.Verdict.PrecisionLint
import AIRLean.Verdict.ReportLint
import AIRLean.Verdict.Seal
import AIRLean.Verdict.Trust
import CmdTest.NativeSuiteWaves

namespace AIRLean.Cmd.NativeSuite

/-! # Compiled Native Lean 4 Test Harness (`lake exe airlean-test native-suite`, 16 core suites) -/

private abbrev jo := Lean.Json.mkObj
private def loc (sp al off : Nat) : AIRLean.Sem.Group.Loc := ⟨sp, al, off⟩
private def isOkP {α ε} (r : Except ε α) (p : α → Bool) : Bool := match r with | .ok x => p x | .error _ => false
private def isSomeP {α} (o : Option α) (p : α → Bool) : Bool := match o with | some x => p x | none => false
private def ins (res : Option String) (ty : AIRLean.IR.Ty) (op : AIRLean.IR.Op) (line : Nat := 1) : AIRLean.IR.Instr := { res, ty, op, line }
private def vIns (op : AIRLean.IR.Op) (line : Nat := 1) : AIRLean.IR.Instr := { res := none, ty := .void, op, line }
private def mk1FnMod (name : String) (params : List AIRLean.IR.Param) (instrs : Array AIRLean.IR.Instr)
    (kernels : List AIRLean.IR.KernelInfo := []) : AIRLean.IR.Module :=
  { kernels, functions := [{ name, ret := .void, params, blocks := #[{ label := "entry", instrs }] }] }
private def mkFindingsDoc (findings : Array Lean.Json) (extra : List (String × Lean.Json) := []) : Lean.Json :=
  jo ([("schema", .str "airlean-findings"), ("schema_version", .num 1), ("findings", .arr findings)] ++ extra)

-- 1. report-lint-diff
open Lean (Json) in
open AIRLean.JsonUtil AIRLean.Verdict.ReportLint AIRLean.Verdict.DiffCheck in
private def checkReportLintDiff (_ : Unit) : Bool :=
  let sha64 (c : Char) := String.ofList (List.replicate 64 c)
  let _ := sha64
  let findingsDoc := mkFindingsDoc
    #[jo [("tier", .str "definite"), ("kind", .str "oob"), ("kernel", .str "k_add"), ("group", .num 1)],
      jo [("tier", .str "suspect"), ("kind", .str "race"), ("kernel", .str "k_red"), ("group", .num 2)]]
    [("exit_code", .num 1), ("coverage", jo [("launches", .num 4), ("full", .num 3)])]
  let untestedDoc := mkFindingsDoc #[] [("untested_hardware", .bool true)]
  let cleanReport := "Summary: 0 CONFIRMED, 1 DEFINITE, 1 SUSPECT. Coverage: 3/4 launches. Exit code 1. Relies on A-LLVM14.\n```text\nA-FAKE-CODE-BLOCK\n```\n"
  let lintOk :=
    isOkP (extractGroundTruth findingsDoc) (fun gt => gt.confirmed == 0 && gt.definite == 1 && gt.suspect == 1 && gt.launches == 4 && gt.full == 3 && gt.exitCode == 1 && !gt.hasUntestedHardware) &&
    isOkP (checkReport cleanReport findingsDoc) (·.isEmpty) &&
    isOkP (checkReport "Relies on A-NOT-A-REAL-ASSUMPTION." findingsDoc) (·.any (·.code == "unknown-assumption-id")) &&
    isOkP (checkReport "Summary: 5 CONFIRMED, 0 DEFINITE." findingsDoc) (·.any (·.code == "tier-count-mismatch")) &&
    isOkP (checkReport "Clean run, no issues." untestedDoc) (·.any (·.code == "missing-untested-hardware-caveat"))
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

-- 2. replay-affine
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

-- 3. fast-divmod-float
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Float AIRLean.Prove.FastDivmod in
private def checkFastDivmodFloat (_ : Unit) : Bool :=
  let dividends := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 63, 64, 65, 127, 128, 129, 65535, 65536, 0x7FFFFFFF, 0x80000000, 0xFFFFFFF9, 0xFFFFFFFB, 0xFFFFFFFE, 0xFFFFFFFF]
  let samples : List (FKind × List UInt64) := [
    (.half, [0x0000, 0x8000, 0x0001, 0x03FF, 0x8001, 0x83FF, 0x0400, 0x3C00, 0xBC00, 0x7BFF, 0xFBFF, 0x7C00, 0xFC00, 0x7E00, 0xFE01, 0x7C01]),
    (.bfloat, [0x0000, 0x8000, 0x0001, 0x007F, 0x8001, 0x807F, 0x0080, 0x3F80, 0xBF80, 0x7F7F, 0xFF7F, 0x7F80, 0xFF80, 0x7FC0, 0xFFC1, 0x7F81]),
    (.float, [0x00000000, 0x80000000, 0x00000001, 0x007FFFFF, 0x80000001, 0x00800000, 0x80800000, 0x3F800000, 0xBF800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC01234, 0x7F800001]),
    (.double, [0x0000000000000000, 0x8000000000000000, 0x0000000000000001, 0x8000000000000001, 0x0010000000000000, 0x3FF0000000000000, 0xBFF0000000000000, 0x7FEFFFFFFFFFFFFF, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0xFFF8000000000042])]
  let xBad : Nat := 2 ^ 32 - 5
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

-- 4. precision-gate-lint
open Lean AIRLean.IR AIRLean.Prove AIRLean.Verdict.PrecisionLint in
private def checkPrecisionGateLint (_ : Unit) : Bool :=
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
  buggyOk && cleanOk && answerOk

-- 5. abstract-domains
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

-- 6a. v2.1.0 checkers (RenderPassCheck, QuadUniform, MeshCheck, RaytraceCheck) buggy/fixed pairs
open AIRLean.IR AIRLean.Hazard.RenderPassCheck AIRLean.Hazard.RaytraceCheck AIRLean.Sem.QuadUniform AIRLean.Sem.MeshCheck in
private def checkV21Checkers (_ : Unit) : Bool :=
  -- 1. RenderPassCheck.checkRenderPasses (buggy vs fixed)
  let rpPassBuggy : RenderPassInfo := {
    cb := 1, enc := 1, n := 1,
    attachments := [
      { uid := 10, slot := "color0", storageMode := 3, loadAction := 1, storeAction := 0 },
      { uid := 20, slot := "color1", storageMode := 2, sampleCount := 4, storeAction := 2, resolveUid := 0 },
      { uid := 30, slot := "color2", storageMode := 0, loadAction := 0, storeAction := 1 },
      { uid := 40, slot := "color3", storageMode := 0, loadAction := 0, storeAction := 1 }
    ],
    draws := [{ n := 5, seq := some 1, kernel := "frag_fb", readTexs := [30] }],
    barriers := [] }
  let rpCompBuggy : ComputeTouchInfo := {
    cb := 1, enc := 2, n := 10, seq := some 2, kernel := "comp_post",
    res := [40], untrackedRes := [40] }
  let rpBuggy := checkRenderPasses [rpPassBuggy] [rpCompBuggy] []
  let rpPassFixed : RenderPassInfo := {
    cb := 1, enc := 1, n := 1,
    attachments := [
      { uid := 10, slot := "color0", storageMode := 0, loadAction := 1, storeAction := 1 },
      { uid := 20, slot := "color1", storageMode := 2, sampleCount := 4, storeAction := 2, resolveUid := 21 },
      { uid := 30, slot := "color2", storageMode := 0, loadAction := 0, storeAction := 1 },
      { uid := 40, slot := "color3", storageMode := 0, loadAction := 0, storeAction := 1 }
    ],
    draws := [{ n := 5, seq := some 1, kernel := "frag_fb", readTexs := [30] }],
    barriers := [{ n := 3, scopeRenderTargets := true }] }
  let rpFixed := checkRenderPasses [rpPassFixed] [rpCompBuggy] [{ cb := 1, fromEnc := 1, toEnc := 2 }]
  -- Round 1 RenderPassCheck counterexamples:
  -- read-only depth attachment read, multi-mip attachment (level = 1),
  -- single-sampled attachment with resolveUid != 0 and storeAction = 1 (Store),
  -- and 2-hop transitive fence (enc1 -> enc2 -> enc3).
  let rpDepthRo : RenderPassInfo := {
    cb := 2, enc := 1, n := 1,
    attachments := [
      { uid := 50, slot := "depth", storageMode := 2, loadAction := 1, storeAction := 0 },
      { uid := 51, slot := "color0", storageMode := 2, loadAction := 0, storeAction := 1, level := 1 },
      { uid := 52, slot := "color1", storageMode := 2, sampleCount := 1, resolveUid := 99, storeAction := 1 }
    ],
    draws := [{ n := 5, seq := some 10, kernel := "frag_ro", readTexs := [50, 51] }],
    barriers := [] }
  let rpCompHop : ComputeTouchInfo := {
    cb := 2, enc := 3, n := 10, seq := some 11, kernel := "comp_hop",
    res := [51], untrackedRes := [51] }
  let rpHopSyncs : List SyncEdgeInfo := [
    { cb := 2, fromEnc := 1, toEnc := 2 },
    { cb := 2, fromEnc := 2, toEnc := 3 }]
  let rpCounterexamplesClean := checkRenderPasses [rpDepthRo] [rpCompHop] rpHopSyncs
  -- Round 2 RenderPassCheck counterexamples & positive subresource overlap:
  -- MSAA self-resolve with storeAction = 0 (DontCare) -> 0 msaa-resolve-conflict;
  -- disjoint readTexRanges (levelLo=1, levelHi=2 vs attachment level=0) -> 0 render-feedback-loop;
  -- colorWriteMask = 0 (MTLColorWriteMaskNone) -> 0 render-feedback-loop;
  -- overlapping readTexRanges (levelLo=0, levelHi=8 vs attachment level=2) with colorWriteMask = 1 -> 1 render-feedback-loop.
  let rpR2Clean : RenderPassInfo := {
    cb := 3, enc := 1, n := 1,
    attachments := [
      { uid := 60, slot := "color0", storageMode := 2, sampleCount := 4, resolveUid := 60, storeAction := 0 },
      { uid := 61, slot := "color1", storageMode := 2, loadAction := 0, storeAction := 1, level := 0, slice := 0 },
      { uid := 62, slot := "color2", storageMode := 2, loadAction := 0, storeAction := 1, level := 0, slice := 0 }
    ],
    draws := [
      { n := 5, seq := some 20, kernel := "frag_disj",
        readTexs := [61],
        readTexRanges := [{ uid := 61, levelLo := 1, levelHi := 2, sliceLo := 0, sliceHi := 1 }],
        colorWriteMask := 0xFF },
      { n := 6, seq := some 21, kernel := "frag_nomask",
        readTexs := [62],
        readTexRanges := [{ uid := 62, levelLo := 0, levelHi := 1, sliceLo := 0, sliceHi := 1 }],
        colorWriteMask := 0 }
    ],
    barriers := [] }
  let rpR2Overlap : RenderPassInfo := {
    cb := 4, enc := 1, n := 1,
    attachments := [
      { uid := 63, slot := "color0", storageMode := 2, loadAction := 0, storeAction := 1, level := 2, slice := 0 }
    ],
    draws := [
      { n := 5, seq := some 22, kernel := "frag_ovlp",
        readTexs := [63],
        readTexRanges := [{ uid := 63, levelLo := 0, levelHi := 8, sliceLo := 0, sliceHi := 1 }],
        colorWriteMask := 1 }
    ],
    barriers := [] }
  let rpR2CleanFs := checkRenderPasses [rpR2Clean] [] []
  let rpR2OverlapFs := checkRenderPasses [rpR2Overlap] [] []
  let rpOk :=
    rpBuggy.length == 4 &&
    ["memoryless-load-store", "msaa-resolve-conflict", "render-feedback-loop", "render-compute-barrier"].all
      (fun k => rpBuggy.any (·.kind == k)) &&
    rpFixed.isEmpty &&
    rpCounterexamplesClean.isEmpty &&
    rpR2CleanFs.isEmpty &&
    rpR2OverlapFs.length == 1 &&
    rpR2OverlapFs.all (fun f => f.kind == "render-feedback-loop" && f.resourceUid == 63)
  -- 2. QuadUniform.findings (buggy vs fixed + Round 1 counterexamples)
  let i1 := Ty.int 1; let i8 := Ty.int 8; let i32 := Ty.int 32; let f32 := Ty.float .float
  let p32 := Ty.ptr i32 1
  let sampleArgs (explicitLod : Int) : List Value :=
    [.local "tex" p32, .local "s" p32, .local "uv" f32, .int i1 0, .int i32 0, .int i1 explicitLod]
  let quadBuggyMod := mk1FnMod "frag_buggy" [{ ty := f32, name := "x" }] #[
    vIns (.call "air.discard_fragment" .void [] []) 10,
    ins (some "dx") f32 (.call "air.dfdx.f32" .void [.local "x" f32] []) 11,
    ins (some "smp") f32 (.call "air.sample_texture_2d.v4f32" .void (sampleArgs 0) []) 12,
    vIns (.ret none) 13]
  let quadFixedMod := mk1FnMod "frag_fixed" [{ ty := f32, name := "x" }] #[
    ins (some "dx0") f32 (.call "air.dfdx.f32" .void [.local "x" f32] []) 5,
    vIns (.call "air.discard_fragment" .void [] []) 10,
    ins (some "smp1") f32 (.call "air.sample_texture_2d.v4f32" .void (sampleArgs 1) []) 11,
    ins (some "smp2") f32 (.call "air.sample_texture_2d_grad.v4f32" .void (sampleArgs 0) []) 12,
    vIns (.ret none) 13]
  let quad1dMod := mk1FnMod "frag_1d" [{ ty := f32, name := "x" }] #[
    vIns (.call "air.discard_fragment" .void [] []) 10,
    ins (some "smp1d") f32 (.call "air.sample_texture_1d.v4f32" .void (sampleArgs 0) []) 11,
    vIns (.ret none) 12]
  let quadCondDiscMod : Module := {
    functions := [{
      name := "frag_cond_disc", ret := .void,
      params := [{ ty := f32, name := "x" }],
      blocks := #[
        { label := "entry", instrs := #[
            ins (some "c") i1 (.fcmp .olt (.local "x" f32) (.zero f32)) 5,
            vIns (.condbr (.local "c" i1) "disc" "merge") 6] },
        { label := "disc", instrs := #[
            vIns (.call "air.discard_fragment" .void [] []) 7,
            vIns (.br "merge") 8] },
        { label := "merge", instrs := #[
            ins (some "dx") f32 (.call "air.dfdx.f32" .void [.local "x" f32] []) 9,
            vIns (.ret none) 10] }
      ] }] }
  let quadNonEntryDiscMod : Module := {
    functions := [{
      name := "frag_non_entry_disc", ret := .void,
      params := [{ ty := f32, name := "x" }],
      blocks := #[
        { label := "entry", instrs := #[
            ins (some "c") i1 (.fcmp .olt (.local "x" f32) (.zero f32)) 5,
            vIns (.condbr (.local "c" i1) "cond" "done") 6] },
        { label := "cond", instrs := #[
            vIns (.call "air.discard_fragment" .void [] []) 7,
            ins (some "dx") f32 (.call "air.dfdx.f32" .void [.local "x" f32] []) 8,
            vIns (.br "done") 9] },
        { label := "done", instrs := #[vIns (.ret none) 10] }
      ] }] }
  let quadEntryDiscCondDfdxMod : Module := {
    functions := [{
      name := "frag_entry_disc_cond_dfdx", ret := .void,
      params := [{ ty := f32, name := "x" }],
      blocks := #[
        { label := "entry", instrs := #[
            vIns (.call "air.discard_fragment" .void [] []) 5,
            ins (some "c") i1 (.fcmp .olt (.local "x" f32) (.zero f32)) 6,
            vIns (.condbr (.local "c" i1) "then" "done") 7] },
        { label := "then", instrs := #[
            ins (some "dx") f32 (.call "air.dfdx.f32" .void [.local "x" f32] []) 8,
            vIns (.br "done") 9] },
        { label := "done", instrs := #[vIns (.ret none) 10] }
      ] }] }
  let quadBuggy := AIRLean.Sem.QuadUniform.findings quadBuggyMod
  let quadFixed := AIRLean.Sem.QuadUniform.findings quadFixedMod
  let quad1d := AIRLean.Sem.QuadUniform.findings quad1dMod
  let quadCondDisc := AIRLean.Sem.QuadUniform.findings quadCondDiscMod
  let quadNonEntryDisc := AIRLean.Sem.QuadUniform.findings quadNonEntryDiscMod
  let quadEntryDiscCondDfdx := AIRLean.Sem.QuadUniform.findings quadEntryDiscCondDfdxMod
  let quadOk :=
    quadBuggy.length == 2 &&
    quadBuggy.all (fun f => f.definite && f.kind == "quad-derivative-after-discard" && f.discardLine == some 10) &&
    quadBuggy.any (·.callee == "air.dfdx.f32") &&
    quadBuggy.any (·.callee == "air.sample_texture_2d.v4f32") &&
    quadFixed.isEmpty &&
    quad1d.isEmpty &&
    !quadCondDisc.isEmpty &&
    quadCondDisc.all (fun f => !f.definite && f.kind == "quad-derivative-divergent") &&
    !quadNonEntryDisc.isEmpty &&
    quadNonEntryDisc.all (fun f => !f.definite && f.kind == "quad-derivative-divergent") &&
    !quadEntryDiscCondDfdx.isEmpty &&
    quadEntryDiscCondDfdx.all (fun f => !f.definite && f.kind == "quad-derivative-divergent")
  -- 3. MeshCheck.findings (buggy OOB + prim-count race vs fixed in-bounds + uint8 + guarded lid == 0 + Round 1 counterexamples)
  let mkMeshKi (nm : String) (maxV maxP : Nat) (extra : List KernelArg := []) : KernelInfo :=
    let meshArg : KernelArg :=
      { index := 0, kind := .builtin, builtin := some "air.mesh",
        typeName := s!"mesh<MVert, MPrim, {maxV}, {maxP}, triangle>" }
    { name := nm, args := meshArg :: extra }
  let meshOobMod := mk1FnMod "mesh_oob" [{ ty := p32, name := "m" }] #[
    vIns (.call "air.set_position_mesh" .void [.local "m" p32, .int i32 4, .zero f32] []) 10,
    vIns (.call "air.set_index_mesh" .void [.local "m" p32, .int i32 6, .int i8 0] []) 11,
    vIns (.call "air.set_primitive_count_mesh" .void [.local "m" p32, .int i32 3] []) 12,
    vIns (.ret none) 13] [mkMeshKi "mesh_oob" 4 2]
  let lidArg : KernelArg := { index := 1, kind := .builtin, builtin := some "air.thread_index_in_threadgroup" }
  let tposArg : KernelArg := { index := 1, kind := .builtin, builtin := some "air.thread_position_in_threadgroup" }
  let meshRaceMod := mk1FnMod "mesh_race" [{ ty := p32, name := "m" }, { ty := i32, name := "lid" }] #[
    ins (some "cnt") i32 (.bin .add (.local "lid" i32) (.int i32 1)) 20,
    vIns (.call "air.set_primitive_count_mesh" .void [.local "m" p32, .local "cnt" i32] []) 21,
    vIns (.ret none) 22] [mkMeshKi "mesh_race" 4 64 [lidArg]]
  let meshCondOobMod : Module := {
    kernels := [mkMeshKi "mesh_cond_oob" 4 2 [lidArg]],
    functions := [{
      name := "mesh_cond_oob", ret := .void,
      params := [{ ty := p32, name := "m" }, { ty := i32, name := "lid" }],
      blocks := #[
        { label := "entry", instrs := #[
            ins (some "c") i1 (.icmp .eq (.local "lid" i32) (.int i32 99)) 1,
            vIns (.condbr (.local "c" i1) "then" "done") 2] },
        { label := "then", instrs := #[
            vIns (.call "air.set_position_mesh" .void [.local "m" p32, .int i32 4, .zero f32] []) 3,
            vIns (.br "done") 4] },
        { label := "done", instrs := #[vIns (.ret none) 5] }
      ] }] }
  let meshXPosRaceMod := mk1FnMod "mesh_xpos" [{ ty := p32, name := "m" }, { ty := i32, name := "tid" }] #[
    vIns (.call "air.set_primitive_count_mesh" .void [.local "m" p32, .local "tid" i32] []) 25,
    vIns (.ret none) 26] [mkMeshKi "mesh_xpos" 4 64 [tposArg]]
  let meshFixedMod : Module := {
    kernels := [mkMeshKi "mesh_fixed" 256 2 [lidArg]],
    functions := [{
      name := "mesh_fixed", ret := .void,
      params := [{ ty := p32, name := "m" }, { ty := i32, name := "lid" }],
      blocks := #[
        { label := "entry", instrs := #[
            ins (some "is0") i1 (.icmp .eq (.local "lid" i32) (.int i32 0)) 28,
            vIns (.condbr (.local "is0" i1) "then" "done") 29] },
        { label := "then", instrs := #[
            vIns (.call "air.set_position_mesh" .void [.local "m" p32, .int i32 200, .zero f32] []) 30,
            vIns (.call "air.set_index_mesh" .void [.local "m" p32, .int i32 5, .int i8 (-56)] []) 31,
            vIns (.call "air.set_primitive_count_mesh" .void [.local "m" p32, .int i32 2] []) 32,
            vIns (.br "done") 33] },
        { label := "done", instrs := #[vIns (.ret none) 34] }
      ] }] }
  let meshShadowArgMod := mk1FnMod "mesh_shadow_arg"
    [{ ty := p32, name := "buf" }, { ty := p32, name := "m" }]
    #[vIns (.call "air.set_position_mesh" .void [.local "m" p32, .int i32 3, .zero f32] []) 40,
      vIns (.ret none) 41]
    [{ name := "mesh_shadow_arg",
       args := [
         { index := 0, kind := .buffer, addressSpace := some 1,
           typeName := "ns::mesh<A, B, 2, 1, triangle>*" },
         { index := 1, kind := .builtin, builtin := some "air.mesh",
           typeName := "metal::mesh<MVert, MPrim, 64, 32, triangle>" }
       ] }]
  let meshOobFs := AIRLean.Sem.MeshCheck.findings meshOobMod 1 1 1
  let meshRaceFs := AIRLean.Sem.MeshCheck.findings meshRaceMod 32 1 1
  let meshFixedFs := AIRLean.Sem.MeshCheck.findings meshFixedMod 32 1 1
  let meshCondOobFs := AIRLean.Sem.MeshCheck.findings meshCondOobMod 1 1 1
  let meshXPosYOnlyFs := AIRLean.Sem.MeshCheck.findings meshXPosRaceMod 1 16 1
  let meshXPosXAxisFs := AIRLean.Sem.MeshCheck.findings meshXPosRaceMod 16 1 1
  let meshShadowArgFs := AIRLean.Sem.MeshCheck.findings meshShadowArgMod 1 1 1
  let meshOk :=
    meshOobFs.length == 3 &&
    meshOobFs.all (·.kind == "mesh-output-oob") &&
    meshOobFs.map (·.line) == [10, 11, 12] &&
    meshRaceFs.length == 1 &&
    meshRaceFs.all (fun f => f.kind == "mesh-prim-count-race" && f.line == 21) &&
    meshFixedFs.isEmpty &&
    meshCondOobFs.isEmpty &&
    meshXPosYOnlyFs.isEmpty &&
    meshXPosXAxisFs.length == 1 &&
    meshXPosXAxisFs.all (fun f => f.kind == "mesh-prim-count-race" && f.line == 25) &&
    !(meshShadowArgFs.any (·.kind == "mesh-output-oob")) &&
    meshShadowArgFs.isEmpty
  -- 4. RaytraceCheck.checkRaytrace (buggy vs fixed + Round 1 counterexamples)
  let rtOp1 : AccelOpInfo := {
    n := 1, cb := 1, enc := 1, op := "build", accelUid := 100,
    scratchUid := 500, scratchOff := 0, scratchLen := 256,
    accelUntracked := true, scratchUntracked := true }
  let rtOp2Buggy : AccelOpInfo := {
    n := 2, cb := 1, enc := 1, op := "build", accelUid := 101,
    scratchUid := 500, scratchOff := 128, scratchLen := 256,
    accelUntracked := true, scratchUntracked := true }
  let rtOp3 : AccelOpInfo := {
    n := 3, cb := 1, enc := 2, op := "build", accelUid := 200,
    refUids := [100], accelUntracked := true, scratchUntracked := false }
  let rtDisp : RtDispatchRead := {
    n := 4, cb := 1, enc := 3, seq := some 5, kernel := "rt_trace",
    accelUids := [100], untrackedUids := [100] }
  let rtIfts : List IftInfo := [{ uid := 300, capacity := 4 }]
  let rtIftBad : List IftAccessInfo := [{ n := 5, cb := 1, enc := 3, seq := some 5, kernel := "rt_trace", iftUid := 300, slot := 4 }]
  let rtBuggy := checkRaytrace [rtOp1, rtOp2Buggy, rtOp3] [rtDisp] rtIfts rtIftBad []
  let rtOp2Fixed : AccelOpInfo := { rtOp2Buggy with scratchOff := 256 }
  let rtIftGood : List IftAccessInfo := [{ n := 5, cb := 1, enc := 3, seq := some 5, kernel := "rt_trace", iftUid := 300, slot := 3 }]
  let rtSyncs : List RtSyncEdge := [{ cb := 1, fromEnc := 1, toEnc := 2 }, { cb := 1, fromEnc := 1, toEnc := 3 }]
  let rtFixed := checkRaytrace [rtOp1, rtOp2Fixed, rtOp3] [rtDisp] rtIfts rtIftGood rtSyncs
  -- Round 1 RaytraceCheck counterexamples:
  -- tracked scratch + untracked accel -> no rt-scratch-race;
  -- tracked accel + untracked scratch -> no rt-blas-tlas-hazard;
  -- unsynced build -> compact (srcUid) -> rt-blas-tlas-hazard;
  -- 2-hop transitive sync (enc1 -> enc2 -> enc3) -> [].
  let rtTrackedScratch1 : AccelOpInfo := {
    n := 1, cb := 2, enc := 1, op := "build", accelUid := 400,
    scratchUid := 600, scratchOff := 0, scratchLen := 256,
    accelUntracked := true, scratchUntracked := false }
  let rtTrackedScratch2 : AccelOpInfo := {
    n := 2, cb := 2, enc := 1, op := "build", accelUid := 401,
    scratchUid := 600, scratchOff := 0, scratchLen := 256,
    accelUntracked := true, scratchUntracked := false }
  let rtNoScratchRace := checkRaytrace [rtTrackedScratch1, rtTrackedScratch2] [] [] [] []
  let rtTrackedAccel1 : AccelOpInfo := {
    n := 1, cb := 3, enc := 1, op := "build", accelUid := 410,
    scratchUid := 610, scratchOff := 0, scratchLen := 256,
    accelUntracked := false, scratchUntracked := true }
  let rtTrackedAccel2 : AccelOpInfo := {
    n := 2, cb := 3, enc := 2, op := "build", accelUid := 411,
    refUids := [410], accelUntracked := false, scratchUntracked := true }
  let rtNoBlasHazard := checkRaytrace [rtTrackedAccel1, rtTrackedAccel2] [] [] [] []
  let rtCompactBuild : AccelOpInfo := {
    n := 1, cb := 4, enc := 1, op := "build", accelUid := 420,
    accelUntracked := true, scratchUntracked := false }
  let rtCompactOp : AccelOpInfo := {
    n := 2, cb := 4, enc := 3, op := "compact", accelUid := 421, srcUid := 420,
    accelUntracked := true, scratchUntracked := false }
  let rtCompactUnsynced := checkRaytrace [rtCompactBuild, rtCompactOp] [] [] [] []
  let rtCompactTwoHopSynced := checkRaytrace [rtCompactBuild, rtCompactOp] [] [] [] [
    { cb := 4, fromEnc := 1, toEnc := 2 },
    { cb := 4, fromEnc := 2, toEnc := 3 }]
  -- Round 2 RaytraceCheck counterexamples:
  -- tracked BLAS (accelUntracked=false) + untracked TLAS (accelUntracked=true) -> 0 rt-blas-tlas-hazard;
  -- iftUid == 0 -> 0 rt-ift-slot-oob.
  let rtTrackedBlas : AccelOpInfo := {
    n := 1, cb := 5, enc := 1, op := "build", accelUid := 430,
    accelUntracked := false, scratchUntracked := false }
  let rtUntrackedTlas : AccelOpInfo := {
    n := 2, cb := 5, enc := 2, op := "build", accelUid := 431, refUids := [430],
    accelUntracked := true, scratchUntracked := false }
  let rtTrackedBlasUntrackedTlas := checkRaytrace [rtTrackedBlas, rtUntrackedTlas] [] [] [] []
  let rtZeroIftFs := checkRaytrace [] [] [{ uid := 0, capacity := 0 }]
    [{ n := 1, cb := 5, enc := 1, seq := some 9, kernel := "rt_zero_ift", iftUid := 0, slot := 4 }] []
  let rtOk :=
    rtBuggy.length == 4 &&
    (rtBuggy.filter (·.kind == "rt-scratch-race")).length == 1 &&
    (rtBuggy.filter (·.kind == "rt-blas-tlas-hazard")).length == 2 &&
    (rtBuggy.filter (·.kind == "rt-ift-slot-oob")).length == 1 &&
    rtFixed.isEmpty &&
    !(rtNoScratchRace.any (·.kind == "rt-scratch-race")) &&
    !(rtNoBlasHazard.any (·.kind == "rt-blas-tlas-hazard")) &&
    rtCompactUnsynced.length == 1 &&
    rtCompactUnsynced.all (·.kind == "rt-blas-tlas-hazard") &&
    rtCompactTwoHopSynced.isEmpty &&
    !(rtTrackedBlasUntrackedTlas.any (·.kind == "rt-blas-tlas-hazard")) &&
    rtTrackedBlasUntrackedTlas.isEmpty &&
    !(rtZeroIftFs.any (·.kind == "rt-ift-slot-oob")) &&
    rtZeroIftFs.isEmpty
  rpOk && quadOk && meshOk && rtOk

-- 6b. v2.2.0 core regressions (Devirt, TraceExtract, HeapAlias, RaceDet, Texture, Parse)
open Lean AIRLean.IR AIRLean.IR.Devirt AIRLean.Hazard.TraceExtract AIRLean.HeapAlias AIRLean.CmdOrder AIRLean.HazardPairs AIRLean.Sem in
private def checkV22Core (_ : Unit) : Bool :=
  let ll (ls : List String) := String.intercalate "\n" ls ++ "\n"
  -- 1. Devirt.mergeLinkedAirChecked
  let main1 := ll [
    "%T1 = type { i32 }",
    "%T2 = type { %T1 }",
    "declare void @helper()",
    "define void @main_fn(%T2* %p) #0 {",
    "entry:",
    "  call void @helper(), !dbg !0",
    "  ret void",
    "}",
    "attributes #0 = { nounwind }",
    "!0 = !{!\"main_md\"}"
  ]
  let linked1 := ll [
    "%T1 = type { float }",
    "%T2 = type { %T1 }",
    "define internal void @helper() #0 {",
    "entry:",
    "  ret void, !dbg !0",
    "}",
    "define void @linked_fn(%T2* %q) #0 {",
    "entry:",
    "  call void @helper(), !dbg !0",
    "  ret void",
    "}",
    "attributes #0 = { alwaysinline }",
    "!0 = !{!\"linked_md\"}"
  ]
  let merge1Ok := isOkP (mergeLinkedAirChecked main1 [linked1]) fun merged =>
    AIRLean.Verdict.contains merged "attributes #1 = { alwaysinline }" &&
    AIRLean.Verdict.contains merged "!1 = !{!\"linked_md\"}" &&
    AIRLean.Verdict.contains merged "%__airlean_link_0_T1 = type { float }" &&
    AIRLean.Verdict.contains merged "%__airlean_link_0_T2 = type { %__airlean_link_0_T1 }" &&
    AIRLean.Verdict.contains merged "define internal void @__airlean_link_0_helper() #1" &&
    AIRLean.Verdict.contains merged "declare void @helper()"
  -- Implicit entry block %k numeric parameter collision fails closed
  let mainNum := ll ["%1 = type { i32 }", "define void @m() {", "entry:", "  ret void", "}"]
  let linkedNum := ll [
    "%1 = type { float }",
    "define void @f(i32) {",
    "  ret void",
    "}"
  ]
  let mergeNumFail := match mergeLinkedAirChecked mainNum [linkedNum] with | .error _ => true | .ok _ => false
  -- External define colliding with internal define in main fails closed
  let mainPriv := ll ["define internal void @foo() {", "entry:", "  ret void", "}"]
  let linkedExt := ll ["define void @foo() {", "entry:", "  ret void", "}"]
  let mergePrivExtFail := match mergeLinkedAirChecked mainPriv [linkedExt] with | .error _ => true | .ok _ => false
  let devirtOk := merge1Ok && mergeNumFail && mergePrivExtFail

  -- 2. TraceExtract: Metal 4 MTLStages q_barrier Render->Compute, RT stage separation & ordering, partial render_pass upsert
  let stFrag : Nat := 1 <<< 1
  let stDisp : Nat := 1 <<< 27
  let stBlit : Nat := 1 <<< 28
  let stAccel : Nat := 1 <<< 29
  let rcBaseEvs : List Json := [
    jo [("ev", .str "buffer"), ("n", .num 1), ("uid", .num 10), ("hazard", .str "untracked"), ("tex", .bool true)],
    jo [("ev", .str "render_pass"), ("n", .num 2), ("cb", .num 1), ("enc", .num 1),
        ("attachments", .arr #[jo [("slot", .str "color0"), ("uid", .num 10), ("load_action", .num 1), ("store_action", .num 0), ("storage_mode", .num 2)]])],
    -- Partial upsert omitting uid/load_action must preserve uid=10 and load_action=1 while updating store_action=1
    jo [("ev", .str "render_pass"), ("n", .num 3), ("cb", .num 1), ("enc", .num 1),
        ("attachments", .arr #[jo [("slot", .str "color0"), ("store_action", .num 1)]])],
    jo [("ev", .str "render_draw"), ("n", .num 4), ("cb", .num 1), ("enc", .num 1), ("seq", .num 1), ("kernel", .str "frag_k")],
    jo [("ev", .str "dispatch"), ("n", .num 10), ("cb", .num 1), ("enc", .num 2), ("seq", .num 2), ("kernel", .str "comp_k"),
        ("bufs", .arr #[.arr #[.num 0, .num 10]])]
  ]
  let trRcNoBar := parseTraceEvents rcBaseEvs
  let attPreserved := match trRcNoBar.renderPasses with
    | [rp] => match rp.attachments with
      | [a] => a.uid == 10 && a.slot == "color0" && a.loadAction == 1 && a.storeAction == 1 && a.storageMode == 2
      | _ => false
    | _ => false
  let rcNoBarFs := extractRenderPassHazards trRcNoBar
  let trRcWrongStage := parseTraceEvents (rcBaseEvs ++ [
    jo [("ev", .str "q_barrier"), ("n", .num 8), ("cb", .num 1), ("enc", .num 2), ("kind", .str "consumer"),
        ("after", .num stFrag), ("before", .num stBlit), ("vis", .num 1)]])
  let trRcLateBar := parseTraceEvents (rcBaseEvs ++ [
    jo [("ev", .str "q_barrier"), ("n", .num 12), ("cb", .num 1), ("enc", .num 2), ("kind", .str "consumer"),
        ("after", .num stFrag), ("before", .num stDisp), ("vis", .num 1)]])
  let trRcGoodBar := parseTraceEvents (rcBaseEvs ++ [
    jo [("ev", .str "q_barrier"), ("n", .num 8), ("cb", .num 1), ("enc", .num 2), ("kind", .str "consumer"),
        ("after", .num stFrag), ("before", .num stDisp), ("vis", .num 1)]])
  let rcBarOk :=
    attPreserved &&
    rcNoBarFs.any (·.kind == "render-compute-barrier") &&
    (extractRenderPassHazards trRcWrongStage).any (·.kind == "render-compute-barrier") &&
    (extractRenderPassHazards trRcLateBar).any (·.kind == "render-compute-barrier") &&
    (extractRenderPassHazards trRcGoodBar).isEmpty
  -- RT Accel->Accel vs Accel->Dispatch stage separation & op-ordering
  let rtBaseEvs : List Json := [
    jo [("ev", .str "accel_op"), ("n", .num 1), ("cb", .num 1), ("enc", .num 1), ("op", .str "build"),
        ("accel_uid", .num 100), ("scratch_uid", .num 500), ("scratch_off", .num 0), ("scratch_len", .num 256),
        ("accel_untracked", .bool true), ("scratch_untracked", .bool true)],
    jo [("ev", .str "accel_op"), ("n", .num 5), ("cb", .num 1), ("enc", .num 2), ("op", .str "build"),
        ("accel_uid", .num 101), ("ref_uids", .arr #[.num 100]), ("scratch_uid", .num 500), ("scratch_off", .num 0), ("scratch_len", .num 256),
        ("accel_untracked", .bool true), ("scratch_untracked", .bool true)],
    jo [("ev", .str "dispatch"), ("n", .num 9), ("cb", .num 1), ("enc", .num 3), ("seq", .num 1), ("kernel", .str "rt_k"),
        ("accel_uids", .arr #[.num 100]), ("untracked_accel_uids", .arr #[.num 100])]
  ]
  -- q_barrier covering Accel->Dispatch only (at n=3) clears dispatch hazard (opN=9) but NOT Accel->Accel (opN=5)
  let trRtDispOnly := parseTraceEvents (rtBaseEvs ++ [
    jo [("ev", .str "q_barrier"), ("n", .num 3), ("cb", .num 1), ("enc", .num 1), ("kind", .str "producer"),
        ("after", .num stAccel), ("before", .num stDisp), ("vis", .num 1)]])
  let fsRtDispOnly := extractRaytraceHazards trRtDispOnly
  -- q_barrier covering Accel->Accel only (at n=3) clears scratch + BLAS->TLAS (opN=5) but NOT Accel->Dispatch (opN=9)
  let trRtAccelOnly := parseTraceEvents (rtBaseEvs ++ [
    jo [("ev", .str "q_barrier"), ("n", .num 3), ("cb", .num 1), ("enc", .num 1), ("kind", .str "producer"),
        ("after", .num stAccel), ("before", .num stAccel), ("vis", .num 1)]])
  let fsRtAccelOnly := extractRaytraceHazards trRtAccelOnly
  -- q_barrier placed AFTER second accel_op (n=7) does NOT clear n=1 -> n=5 Accel->Accel race (op-ordering)
  let trRtLateAccel := parseTraceEvents (rtBaseEvs ++ [
    jo [("ev", .str "q_barrier"), ("n", .num 7), ("cb", .num 1), ("enc", .num 1), ("kind", .str "producer"),
        ("after", .num stAccel), ("before", .num stAccel), ("vis", .num 1)]])
  let fsRtLateAccel := extractRaytraceHazards trRtLateAccel
  let rtStageOk :=
    fsRtDispOnly.any (fun f => f.kind == "rt-scratch-race" && f.opN == 5) &&
    fsRtDispOnly.any (fun f => f.kind == "rt-blas-tlas-hazard" && f.opN == 5) &&
    !(fsRtDispOnly.any (fun f => f.kind == "rt-blas-tlas-hazard" && f.opN == 9)) &&
    !(fsRtAccelOnly.any (fun f => f.kind == "rt-scratch-race" && f.opN == 5)) &&
    !(fsRtAccelOnly.any (fun f => f.kind == "rt-blas-tlas-hazard" && f.opN == 5)) &&
    fsRtAccelOnly.any (fun f => f.kind == "rt-blas-tlas-hazard" && f.opN == 9) &&
    fsRtLateAccel.any (fun f => f.kind == "rt-scratch-race" && f.opN == 5) &&
    fsRtLateAccel.any (fun f => f.kind == "rt-blas-tlas-hazard" && f.opN == 5)

  -- 3. HeapAlias.aliasPairsChecked truncation flag
  let haTrace : CmdOrder.Trace := {
    cbs := [(1, { q := 1, commit := some 100, host := none, complete := some 101, enqueue := none })],
    encs := [(1, { cb := 1, n := 1, compute := true, concurrent := true })],
    ops := [
      { n := 2, enc := 1, cb := 1, bufs := [10] },
      { n := 3, enc := 1, cb := 1, bufs := [20] },
      { n := 4, enc := 1, cb := 1, bufs := [20] }
    ],
    barriers := [], untracked := fun _ => true,
    fenceUpd := [], fenceWait := [], signals := [], waits := [],
    hostEv := [], hostSig := [], mlx := [] }
  let haObs : Obs := { mode := {}, fword := {} }
  let haRanges : List BufRange := [
    { uid := 10, heapUid := 99, heapType := 1, addr := 0x1000, heapOff := 0, len := 64, aliasable := true, untracked := true },
    { uid := 20, heapUid := 99, heapType := 1, addr := 0x1000, heapOff := 0, len := 64, aliasable := true, untracked := true }
  ]
  let (haTruncPairs, haTruncFlag) := aliasPairsChecked haTrace (fun _ _ => false) haObs haRanges 1 100
  let (haFullPairs, haFullFlag) := aliasPairsChecked haTrace (fun _ _ => false) haObs haRanges 10 100
  let heapAliasOk := haTruncFlag && haTruncPairs.length == 1 && !haFullFlag && haFullPairs.length == 2

  -- 4. RaceDet: bit 8 (mem_threadgroup_imageblock) vs bit 2 (mem_threadgroup) on ibAllocs
  let ibAlloc : Nat := 77
  let ibCfg : RaceDet.Cfg := { usesAtomics := true, ibAllocs := ({} : Std.HashSet Nat).insert ibAlloc }
  let mkIbAcc (th : Nat) (wr : Bool) (line : Nat) : RaceDet.Access :=
    { th, wit := (⟨0, 0, 0⟩, ⟨th, 0, 0⟩), write := wr, atomic := false, line, taint := false, plain := !wr }
  let s0 := ({ hasIb := true } : RaceDet.St).start 0 64
  -- Barrier test: write by th0, barrier with all=2 (mem_threadgroup only) vs all=8 (mem_threadgroup_imageblock), read by th32
  let ibBarOk := isOkP (RaceDet.access ibCfg s0 (mkIbAcc 0 true 10) 3 ibAlloc 0 4 (fun _ => 1)) fun (s1, _) =>
    let sBar2 := s1.barrier 2 false [0, 32] 2
    let sBar8 := s1.barrier 8 false [0, 32] 8
    isOkP (RaceDet.access ibCfg sBar2 (mkIbAcc 32 false 11) 3 ibAlloc 0 4 (fun _ => 0)) (fun (_, outs2) =>
      outs2.any (·.info.tmpl == .memflags)) &&
    isOkP (RaceDet.access ibCfg sBar8 (mkIbAcc 32 false 11) 3 ibAlloc 0 4 (fun _ => 0)) (fun (_, outs8) =>
      outs8.isEmpty)
  -- Atomic HB test: write by th0, release-acquire atomic with flags=2 vs flags=8, read by th32
  let ibAtomOk := isOkP (RaceDet.access ibCfg s0 (mkIbAcc 0 true 20) 3 ibAlloc 0 4 (fun _ => 1)) fun (s1, _) =>
    let sem2 : RaceDet.Sem := (4, 1, 2, false) -- acq_rel, threadgroup scope, mem_threadgroup only
    let sem8 : RaceDet.Sem := (4, 1, 8, false) -- acq_rel, threadgroup scope, mem_threadgroup_imageblock
    let sA2 := (s1.syncAtomic 0 (1, 1, 0) .store sem2).syncAtomic 32 (1, 1, 0) .load sem2
    let sA8 := (s1.syncAtomic 0 (1, 1, 0) .store sem8).syncAtomic 32 (1, 1, 0) .load sem8
    isOkP (RaceDet.access ibCfg sA2 (mkIbAcc 32 false 21) 3 ibAlloc 0 4 (fun _ => 0)) (fun (_, outs2) =>
      !outs2.isEmpty) &&
    isOkP (RaceDet.access ibCfg sA8 (mkIbAcc 32 false 21) 3 ibAlloc 0 4 (fun _ => 0)) (fun (_, outs8) =>
      outs8.isEmpty)
  let raceDetIbOk := ibBarOk && ibAtomOk

  -- 5. Texture.call: null texture handle with tainted shadow does NOT launder taint to .exact
  let nullPtr : Val := .ptr 1 ⟨0, 0⟩
  let taintedSh : Shadow.Shd := .one { lvl := .gen }
  let zFn : Ty → Option Val := fun | .int w => some (.int w 0) | _ => none
  let texNullOk :=
    isOkP (Texture.call #[] {} {} "air.is_null_texture_2d" (.int 1) #[nullPtr] #[taintedSh] false zFn) (fun o =>
      match o.ans with | .now (some (.int 1 1)) sh => !sh.clean | _ => false) &&
    isOkP (Texture.call #[] {} {} "air.get_width_texture_2d" (.int 32) #[nullPtr] #[taintedSh] false zFn) (fun o =>
      match o.ans with | .now (some (.int 32 0)) sh => !sh.clean | _ => false) &&
    isOkP (Texture.call #[] {} {} "air.is_null_texture_2d" (.int 1) #[nullPtr] #[.exact] false zFn) (fun o =>
      match o.ans with | .now (some (.int 1 1)) sh => sh.clean | _ => false)

  -- 6. IR/Parse: air.max_work_group_size 3-element product & malformed rejection
  let mkMwgIr (mwgMd : String) := ll [
    "define void @k_mwg() {",
    "entry:",
    "  ret void",
    "}",
    "!air.kernel = !{!0}",
    "!0 = !{void ()* @k_mwg, !1, !2, !3}",
    "!1 = !{}",
    "!2 = !{}",
    s!"!3 = {mwgMd}"
  ]
  let parseMwg (mwgMd : String) : Option (Option Nat) :=
    match Parse.parseModule (mkMwgIr mwgMd).toUTF8 with
    | .ok m => (m.kernels.find? (·.name == "k_mwg")).map (·.maxWorkGroupSize)
    | .error _ => none
  let parseMwgOk :=
    parseMwg "!{!\"air.max_work_group_size\", i32 1, i32 64, i32 1}" == some (some 64) &&
    parseMwg "!{!\"air.max_work_group_size\", i32 2, i32 8, i32 4}" == some (some 64) &&
    parseMwg "!{!\"air.max_work_group_size\", i32 0, i32 64, i32 1}" == some none &&
    parseMwg "!{!\"air.max_work_group_size\", i32 -1, i32 64, i32 1}" == some none &&
    parseMwg "!{!\"air.max_work_group_size\", !\"bad\", i32 64, i32 1}" == some none &&
    parseMwg "!{!\"air.max_work_group_size\"}" == some none

  devirtOk && rcBarOk && rtStageOk && heapAliasOk && raceDetIbOk && texNullOk && parseMwgOk

-- 6c. v2.2.0 EvalDriver IO checks (EvalCache.new, groupSpec mesh_threads, trackedAllocs space=2)
open Lean in
private def checkV22EvalDriverIO (_ : Unit) : IO Bool := do
  let cache ← LeanEval.EvalCache.new
  let irTxt :=
    "define void @k_mesh() {\nentry:\n  ret void\n}\n" ++
    "!air.kernel = !{!0}\n!0 = !{void ()* @k_mesh, !1, !2}\n!1 = !{}\n!2 = !{}\n"
  let mod ← match AIRLean.IR.Parse.parseModule irTxt.toUTF8 with
    | .ok m => pure m
    | .error _ => return false
  let mkMeshCase (drawKind : String) : Json := jo [
    ("kernel", .str "k_mesh"),
    ("dispatch", .str "render"),
    ("grid", .arr #[.num 12, .num 1, .num 1]),
    ("threadgroup_size", .arr #[.num 4, .num 1, .num 1]),
    ("threadgroups_per_grid", .arr #[.num 3, .num 1, .num 1]),
    ("threadgroups", .arr #[.arr #[.num 0, .num 0, .num 0]]),
    ("render", jo [("draw_kind", .str drawKind)]),
    ("options", jo [("ftz", .bool false)]),
    ("function_constants", jo []),
    ("threadgroup_memory", jo []),
    ("allocs", .arr #[]),
    ("bindings", .arr #[]),
    ("max_steps_per_thread", .num 100)
  ]
  let gsThreadsOk ← match ← (do
    let c ← LeanEval.loadInMemory (mkMeshCase "mesh_threads") {} mod "sha-v22-mesh" .null none none false (some cache)
    LeanEval.groupSpec c).run with
    | .ok gs => pure (gs.threads && gs.G.x == 12 && gs.G.y == 1 && gs.G.z == 1)
    | .error _ => pure false
  let gsTgsOk ← match ← (do
    let c ← LeanEval.loadInMemory (mkMeshCase "mesh_threadgroups") {} mod "sha-v22-mesh" .null none none false (some cache)
    LeanEval.groupSpec c).run with
    | .ok gs => pure (!gs.threads && gs.G.x == 48 && gs.G.y == 1 && gs.G.z == 1)
    | .error _ => pure false
  let trackCase := jo [
    ("allocs", .arr #[
      jo [("id", .num 1), ("space", .num 1)],
      jo [("id", .num 2), ("space", .num 2)],
      jo [("id", .num 3), ("space", .num 3)],
      jo [("id", .num 4), ("space", .num 1), ("resource", .bool true)]
    ]),
    ("bindings", .arr #[
      jo [("kind", .str "buffer"), ("alloc", .num 1)],
      jo [("kind", .str "buffer"), ("alloc", .num 2)],
      jo [("kind", .str "buffer"), ("alloc", .num 3)]
    ])
  ]
  let trackedOk ← match ← (LeanEval.trackedAllocs trackCase).run with
    | .ok ids => pure (ids.contains 1 && ids.contains 2 && !ids.contains 3 && ids.contains 4)
    | .error _ => pure false
  pure (gsThreadsOk && gsTgsOk && trackedOk)

-- 6. checkers-corollaries
open AIRLean.IR AIRLean.Overflow AIRLean.Verdict.FeatureCheck in
private def checkCheckersCorollaries (_ : Unit) : Bool :=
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
  shiftOk && isClean cleanMod && checkV21Checkers () && checkV22Core () &&
  featCases.all fun (m, sb, sc, pr, ov, na, allS, dqEmpty) =>
    let s := checkModuleFeatures m
    optEq s.stageB sb && optEq s.stageC sc && optEq s.prove pr && optEq s.overflow ov && optEq s.nan na && optEq s.allSupported allS && s.disqualifiers.isEmpty == dqEmpty

-- 7. core-trust-assumptions
open Lean AIRLean.Verdict AIRLean.Verdict.Assumptions AIRLean.Verdict.Trust in
private def checkCoreTrust (_ : Unit) : Bool :=
  let trSem := Trust.forFinding "sem" "oob-write" "out-of-bounds"
  let trViolated : TrustRecord := { trSem with assumptionStates := [("A-MEM", .violated)] }
  let fDef : Finding := { kind := "oob-write", tier := DEFINITE, kernel := "k", message := "m", origin := "", address := .null, thread := .null, otherThread := .null, details := jo [("trust", trViolated.toJson)] }
  let fConf := { fDef with tier := CONFIRMED }
  Assumptions.registry.length == 22 && Assumptions.isKnown "A-MEM" && Assumptions.isKnown "A-LLVM14" &&
  TriggerState.violated.toJson == Json.str "violated" &&
  trSem.decider == "airlean-check" && trSem.assumptions.contains "A-REPLAY" &&
  Trust.refineOne { atomicsFree := true } "A-RLX" .triggered == .notApplicable &&
  Trust.refineOne { atomicsFree := false } "A-RLX" .triggered == .triggered &&
  Trust.gateTier trViolated CONFIRMED == SUSPECT && Trust.gateTier trViolated DEFINITE == SUSPECT &&
  assumptionGate fDef trViolated.assumptionStates == (true, SUSPECT) && assumptionGate fConf trViolated.assumptionStates == (true, SUSPECT) &&
  assumptionGateJson fDef == (true, SUSPECT) && assumptionGateJson fConf == (true, SUSPECT)

-- Suite registry & CLI entrypoint

private def suites : List (String × (Unit → Bool)) :=
  [ ("report-lint-diff", checkReportLintDiff)
  , ("replay-affine", checkReplayAffine)
  , ("fast-divmod-float", checkFastDivmodFloat)
  , ("precision-gate-lint", checkPrecisionGateLint)
  , ("abstract-domains", checkAbstractDomains)
  , ("checkers-corollaries", checkCheckersCorollaries)
  , ("core-trust-assumptions", checkCoreTrust) ]

private def ioSuites : List (String × (Unit → IO Bool)) :=
  suites.map (fun (name, fn) =>
    if name == "checkers-corollaries" then
      (name, fun () => do let ok1 := fn (); let ok2 ← checkV22EvalDriverIO (); pure (ok1 && ok2))
    else (name, fun () => pure (fn ()))) ++ AIRLean.Cmd.NativeSuiteWaves.waveAndCoreSuites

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
