"""Wave 3C (Item 2.5) regression tests for:
- Guided counterexample schedule replay (`Sem/ReplayPrefix.lean`): JSON roundtrip,
  `interleavePair` / `alternatePair` schedule builders on `Group.loop`, and determinism on clean
  runs (`replayWithPrefix_clean_det`),
- Affine run compression (`Sem/AffineRun.lean`): 512-thread lossless compression into 1 run
  preventing `RaceDet.maxRecs = 256` saturation, exact O(runs) `hasConflictWith` parity with
  `expandSlot.any (recConflicts ...)` across plain/atomic/mixed-size/narrow-scope cases, and
  lossless `AffineTraceRun` compression.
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


def test_replay_prefix_json_roundtrip():
    """`ReplayPrefix.toJson` / `fromJson` roundtrip verbatim across empty, mixed `.run`/`.fire`,
    and builder-generated prefixes, match the wire format `["run", t]` / `["fire", sg]`, and
    fail closed on malformed JSON."""
    snippet = """
import AIRLean.Sem.ReplayPrefix

open Lean AIRLean.Sem AIRLean.Sem.ReplayPrefix AIRLean.Sem.Group

#eval do
  let pEmpty : ReplayPrefix := { targetTg := 0, witnessLine := 0, choices := [] }
  let pMixed : ReplayPrefix := {
    targetTg := 3
    witnessLine := 42
    choices := [.run 0, .run 32, .fire 0, .run 1, .fire 1]
  }
  let pBuilt : ReplayPrefix := {
    targetTg := 7
    witnessLine := 99
    choices := interleavePair 2 5 3 2 ++ alternatePair 0 1 3
  }

  let eqOk (r : Except String ReplayPrefix) (p : ReplayPrefix) : Bool :=
    match r with | .ok q => q == p | .error _ => false

  let rtEmpty := eqOk (ReplayPrefix.fromJson pEmpty.toJson) pEmpty
  let rtMixed := eqOk (ReplayPrefix.fromJson pMixed.toJson) pMixed
  let rtBuilt := eqOk (ReplayPrefix.fromJson pBuilt.toJson) pBuilt

  -- Wire format check through Json.parse
  let wireStr := "{\\"targetTg\\":3,\\"witnessLine\\":42,\\"choices\\":[[\\"run\\",0],[\\"run\\",32],[\\"fire\\",0],[\\"run\\",1],[\\"fire\\",1]]}"
  let wireOk := match Json.parse wireStr with
    | .ok j => eqOk (ReplayPrefix.fromJson j) pMixed
    | .error _ => false
  let compressOk := match Json.parse pMixed.toJson.compress with
    | .ok j => eqOk (ReplayPrefix.fromJson j) pMixed
    | .error _ => false

  -- Malformed JSON must fail closed
  let badTag := match Json.parse "{\\"targetTg\\":0,\\"witnessLine\\":1,\\"choices\\":[[\\"jump\\",0]]}" with
    | .ok j => match ReplayPrefix.fromJson j with | .error _ => true | .ok _ => false
    | .error _ => false
  let badNeg := match Json.parse "{\\"targetTg\\":0,\\"witnessLine\\":1,\\"choices\\":[[\\"run\\",-1]]}" with
    | .ok j => match ReplayPrefix.fromJson j with | .error _ => true | .ok _ => false
    | .error _ => false
  let badMissing := match Json.parse "{\\"targetTg\\":0,\\"witnessLine\\":1}" with
    | .ok j => match ReplayPrefix.fromJson j with | .error _ => true | .ok _ => false
    | .error _ => false

  IO.println s!"RESULT:{rtEmpty},{rtMixed},{rtBuilt},{wireOk},{compressOk},{badTag},{badNeg},{badMissing}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true,true,true,true,true,true" in out, out


def test_replay_prefix_interleave_and_alternate_on_group_loop():
    """`interleavePair` and `alternatePair` steer `Group.loop` to distinct final values on a
    racy threadgroup while yielding identical memory on a clean race-free threadgroup."""
    snippet = """
import AIRLean.Sem.ReplayPrefix

open AIRLean.Sem AIRLean.Sem.ReplayPrefix AIRLean.Sem.Group

-- Program 1 (racy): thread 0 writes 1 then 2 to loc0; thread 1 writes 10 then 20 to loc0.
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

-- Program 2 (clean race-free): disjoint writes before barrier, cross reads after barrier.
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

#eval do
  let mem0 : Loc → UInt8 := fun _ => 0

  -- Verify schedule builder shapes
  let buildersOk :=
    interleavePair 1 0 2 2 == [Choice.run 1, .run 1, .run 0, .run 0] &&
    alternatePair 1 0 2 == [Choice.run 1, .run 0, .run 1, .run 0] &&
    alternatePair 0 1 2 == [Choice.run 0, .run 1, .run 0, .run 1]

  -- Racy threadgroup: schedule determines last writer at loc0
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

  -- Clean race-free threadgroup: every valid prefix yields identical final memory (7, 9, 10, 9)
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

  IO.println s!"RESULT:{buildersOk},{rDef},{rInterleave},{rAlt10},{rAlt01},{cleanAllMatch}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true,true,true,true" in out, out


def test_compressed_word_slot_512_threads_and_trace_compression():
    """512 uniform (and strided) `RaceDet.Rec` records compress into 1 single `AffineWordRun`
    with exact lossless `expandSlot`, non-affine records split cleanly without loss, and 512
    `Group.Event` trace entries compress into 1 single `AffineTraceRun`."""
    snippet = """
import AIRLean.Sem.AffineRun

open AIRLean.Sem AIRLean.Sem.RaceDet AIRLean.Sem.AffineRun AIRLean.Sem.Group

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

private def mkRec (th off : Nat) (wr at_ : Bool) (sz sc : Nat) : RaceDet.Rec :=
  { tg := 0, th, wit := (⟨0, 0, 0⟩, ⟨th, 0, 0⟩), epoch := 1, mask := 0xF,
    write := wr, atomic := at_, line := 42, taint := false, phase := 0,
    snap := 0x12345678, mep := 1, clk := 0, off, size := sz, scope := sc }

#eval do
  -- 1. 512 uniform thread records compress into 1 single run (well past RaceDet.maxRecs = 256)
  let mut slot512 : CompressedWordSlot := #[]
  let mut flat512 : Array RaceDet.Rec := #[]
  for th in [0:512] do
    let r := mkRec th 0 true false 4 2
    slot512 := pushRec slot512 r
    flat512 := flat512.push r
  let exp512 := slot512.expandSlot
  let mut match512 := slot512.size == 1 && slot512.totalRecords == 512 && exp512.size == 512
  for i in [0:512] do
    if !recEq exp512[i]! flat512[i]! then
      match512 := false

  -- 2. 512 strided (th = 2*i, off = 4*i) records compress into 1 single run
  let mut slotStride : CompressedWordSlot := #[]
  let mut flatStride : Array RaceDet.Rec := #[]
  for i in [0:512] do
    let r := mkRec (i * 2) (i * 4) true true 4 2
    slotStride := pushRec slotStride r
    flatStride := flatStride.push r
  let expStride := slotStride.expandSlot
  let mut matchStride := slotStride.size == 1 && expStride.size == 512
  for i in [0:512] do
    if !recEq expStride[i]! flatStride[i]! then
      matchStride := false

  -- 3. Non-affine sequence splits cleanly without losing any record
  let nonAffine : Array RaceDet.Rec := #[
    mkRec 5 0 true false 4 2,
    mkRec 3 0 true false 4 2,
    mkRec 4 0 true false 4 2,
    mkRec 5 0 true false 4 2,
    mkRec 6 0 false false 4 2
  ]
  let slotNA := nonAffine.foldl pushRec #[]
  let expNA := slotNA.expandSlot
  let mut matchNA := slotNA.size == 3 && expNA.size == nonAffine.size
  for i in [0:nonAffine.size] do
    if !recEq expNA[i]! nonAffine[i]! then
      matchNA := false

  -- 4. AffineTraceRun compresses 512 strided Group.Event loads into 1 run + lossless expandTrace
  let mut evs : Array Group.Event := #[]
  for i in [0:512] do
    evs := evs.push {
      tg := 0, thread := some i, kind := .load, loc := ⟨1, 0, i * 4⟩,
      read := ByteArray.mk #[1, 2, 3, 4], wrote := .empty, line := 77
    }
  let cTr := compressTrace evs
  let expTr := expandTrace cTr
  let matchTr := cTr.size == 1 && expTr.size == 512 && (Array.zipWith evEq expTr evs).all id

  -- 5. Barrier events (thread = none) compress losslessly too
  let bars : Array Group.Event := #[
    { tg := 0, thread := none, kind := .barrier, loc := default, read := .empty, wrote := .empty, line := 10 },
    { tg := 0, thread := none, kind := .barrier, loc := default, read := .empty, wrote := .empty, line := 10 }
  ]
  let cBars := compressTrace bars
  let expBars := expandTrace cBars
  let matchBars := cBars.size == 1 && expBars.size == 2 && (Array.zipWith evEq expBars bars).all id

  IO.println s!"RESULT:{match512},{matchStride},{matchNA},{matchTr},{matchBars}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true,true,true" in out, out


def test_compressed_word_slot_has_conflict_with_matrix():
    """`CompressedWordSlot.hasConflictWith` matches `expandSlot.any (recConflicts ...)` across
    512-thread plain, device/threadgroup/thread-scope atomic, mixed-size, mixed-offset,
    read-only, disjoint-mask, and simultaneous `(th, off)` exclusion cases."""
    snippet = """
import AIRLean.Sem.AffineRun

open AIRLean.Sem AIRLean.Sem.RaceDet AIRLean.Sem.AffineRun

private def mkRec (tg th off : Nat) (mask : UInt8) (wr at_ : Bool) (sz sc : Nat) : RaceDet.Rec :=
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

#eval do
  -- 512-thread uniform slots (each compresses to 1 single run!)
  let mut plainWr : CompressedWordSlot := #[]
  let mut plainRd : CompressedWordSlot := #[]
  let mut devAt4 : CompressedWordSlot := #[]
  let mut tgAt4 : CompressedWordSlot := #[]
  let mut thAt4 : CompressedWordSlot := #[]
  let mut lowMaskWr : CompressedWordSlot := #[]
  for th in [0:512] do
    plainWr := pushRec plainWr (mkRec 0 th 0 0xF true false 4 2)
    plainRd := pushRec plainRd (mkRec 0 th 0 0xF false false 4 2)
    devAt4 := pushRec devAt4 (mkRec 0 th 0 0xF true true 4 2)
    tgAt4 := pushRec tgAt4 (mkRec 0 th 0 0xF true true 4 1)
    thAt4 := pushRec thAt4 (mkRec 0 th 0 0xF true true 4 0)
    lowMaskWr := pushRec lowMaskWr (mkRec 0 th 0 0x3 true false 2 2)

  let allSingleRun :=
    plainWr.size == 1 && plainRd.size == 1 && devAt4.size == 1 &&
    tgAt4.size == 1 && thAt4.size == 1 && lowMaskWr.size == 1

  -- Plain conflicts, self-thread exemption, read-read, disjoint mask
  let singleTh : CompressedWordSlot := pushRec #[] (mkRec 0 7 0 0xF true false 4 2)
  let plainOk :=
    checkPair plainWr 0 (mkAcc 0 0 false false 4 2) 0xF true &&
    checkPair plainWr 0 (mkAcc 600 0 false false 4 2) 0xF true &&
    checkPair singleTh 0 (mkAcc 7 0 true false 4 2) 0xF false &&
    checkPair singleTh 1 (mkAcc 7 0 true false 4 2) 0xF true &&
    checkPair plainRd 0 (mkAcc 5 0 false false 4 2) 0xF false &&
    checkPair plainRd 0 (mkAcc 5 0 true false 4 2) 0xF true &&
    checkPair lowMaskWr 0 (mkAcc 5 2 false false 2 2) 0xC false &&
    checkPair lowMaskWr 0 (mkAcc 5 1 false false 2 2) 0x6 true

  -- Atomic-vs-atomic exact scope / size / offset exemption
  let atomicOk :=
    -- Device-scope same off & size: exempt both intra-TG and cross-TG
    checkPair devAt4 0 (mkAcc 0 0 true true 4 2) 0xF false &&
    checkPair devAt4 1 (mkAcc 0 0 true true 4 2) 0xF false &&
    -- Atomic vs plain write/read: NOT exempt
    checkPair devAt4 0 (mkAcc 0 0 false false 4 2) 0xF true &&
    checkPair plainWr 0 (mkAcc 0 0 false true 4 2) 0xF true &&
    -- Mixed size (4B vs 8B): NOT exempt
    checkPair devAt4 0 (mkAcc 0 0 true true 8 2) 0xF true &&
    checkPair devAt4 1 (mkAcc 0 0 true true 8 2) 0xF true &&
    -- Mixed offset (0 vs 2): NOT exempt
    checkPair devAt4 0 (mkAcc 0 2 true true 4 2) 0xF true &&
    -- Narrow scope: TG-scope exempt intra-TG, NOT exempt cross-TG
    checkPair tgAt4 0 (mkAcc 0 0 true true 4 1) 0xF false &&
    checkPair tgAt4 1 (mkAcc 0 0 true true 4 1) 0xF true &&
    checkPair tgAt4 1 (mkAcc 0 0 true true 4 2) 0xF true &&
    -- Narrow scope: thread-scope (0) NOT exempt even intra-TG
    checkPair thAt4 0 (mkAcc 0 0 true true 4 2) 0xF true &&
    checkPair devAt4 0 (mkAcc 0 0 true true 4 0) 0xF true

  -- Simultaneous (th, off) exclusion edge case:
  -- run2 = [(th=0, off=0), (th=1, off=4)] vs (curTg=0, th=0, off=4) -> i=0 self, i=1 exempt -> false
  -- run3 = run2 + [(th=2, off=8)] vs (curTg=0, th=0, off=4) -> i=2 conflicts -> true
  let run2 := pushRec (pushRec #[] (mkRec 0 0 0 0xF true true 4 2)) (mkRec 0 1 4 0xF true true 4 2)
  let run3 := pushRec run2 (mkRec 0 2 8 0xF true true 4 2)
  let simExclOk :=
    run2.size == 1 && run3.size == 1 &&
    checkPair run2 0 (mkAcc 0 4 true true 4 2) 0xF false &&
    checkPair run3 0 (mkAcc 0 4 true true 4 2) 0xF true

  -- Multi-run slot combining non-conflicting runs with a narrow-scope atomic run
  let multiSlot := devAt4 ++ plainRd ++ tgAt4
  let multiOk :=
    multiSlot.size == 3 &&
    checkPair multiSlot 0 (mkAcc 0 0 false true 4 1) 0xF false &&
    checkPair multiSlot 1 (mkAcc 0 0 false true 4 1) 0xF true

  IO.println s!"RESULT:{allSingleRun},{plainOk},{atomicOk},{simExclOk},{multiOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true,true,true" in out, out
