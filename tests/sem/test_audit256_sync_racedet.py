"""Audit-25/26/27 soundness tests for SyncRace, Race, RaceDet, BarrierLint, and EvalDriver.

Covers:
- P0-11a: Same-thread `po-loc` atomic writes in `ReleaseSeq`/`OverReleaseSeq` and certified closure.
- P0-11b: Exact canonical footprint `(loc, size)` in `SyncRace` (blocks mixed-size sync while
  preserving aliased-view synchronization with distinct `via`).
- P0-11c: Participating-thread bitmap `part` on `SyncEv.bar` / `SyncItem.bar` (Volta).
- P0-11d: `Po`-only `Release`/`Acquire` in `SyncHb` vs `ExecIntraOrd` in `OverHb`.
- P0-11e: `mem_texture` (`space == 4`, bit 2) in `Race.flagsCover`.
- P0-13: `sameSimdAtomicConflict` helper in `Race` and `SyncRace` (never promoted to CONFIRMED).
- P0-12: `RaceDet.St.barrier` `tgm` clearing on `all &&& 2 != 0`, `St.collective` `isMemBar`,
  `usesAtomics` alignment, and fail-closed `hasOrdering`.
- P0-17: `BarrierLint` missing-participant leads and atomic/volatile/loop-device varying seeds.
- P0-10: `EvalDriver` content-hashed `airCache` and globals/`MathTab`-fingerprinted `prepCache`.
"""
from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path

import pytest

LEAN_DIR = Path(__file__).resolve().parents[2] / "lean"

pytestmark = pytest.mark.lean


def _run_lean_stdin(snippet: str) -> str:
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


def test_p0_11a_po_loc_release_sequence():
    """Same-thread `po-loc` atomic writes continue a release sequence and upgrade scope, while
    cross-thread non-RMW relaxed stores still break the release sequence."""
    snippet = """
import AIRLean.Check.SyncRace

open AIRLean.Check.SyncRace AIRLean.Check.Race AIRLean.Sem.Group

#eval do
  let dataLoc : Loc := ⟨1, 0, 0⟩
  let flagLoc : Loc := ⟨1, 1, 0⟩
  let mk (tg th line : Nat) (loc : Loc) (wr at_ : Bool) : Acc :=
    { tg, th, line, loc, size := 4, write := wr, atomic := at_,
      val := ByteArray.mk #[1, 0, 0, 0], via := 0 }
  let cl : Claim := ⟨0, 0, 10, (· == 0), some (0, 1, 14)⟩

  -- Valid po-loc scope upgrade: TG0 th0 release(tg) -> TG0 th0 plain relaxed store(dev) -> TG1 th0 acquire(dev)
  let uPoLocUpgrade : Array SyncItem := #[
    .acc (mk 0 0 10 dataLoc true false) .notatomic .device false,
    .acc (mk 0 0 11 flagLoc true true) .release .threadgroup false,
    .acc (mk 0 0 12 flagLoc true true) .monotonic .device false,
    .acc (mk 1 0 13 flagLoc false true) .acquire .device false,
    .acc (mk 1 0 14 dataLoc false false) .notatomic .device false
  ]
  -- Valid TG RMW -> same-thread po-loc dev store -> cross-TG dev acquire
  let uRmwThenPoLoc : Array SyncItem := #[
    .acc (mk 0 0 10 dataLoc true false) .notatomic .device false,
    .acc (mk 0 0 11 flagLoc true true) .release .threadgroup false,
    .acc (mk 0 1 12 flagLoc true true) .monotonic .threadgroup true,
    .acc (mk 0 1 15 flagLoc true true) .monotonic .device false,
    .acc (mk 1 0 13 flagLoc false true) .acquire .device false,
    .acc (mk 1 0 14 dataLoc false false) .notatomic .device false
  ]
  -- Broken twin: different thread in TG0 does non-RMW dev store after TG0 th0 release(tg)
  let uDiffThreadBroken : Array SyncItem := #[
    .acc (mk 0 0 10 dataLoc true false) .notatomic .device false,
    .acc (mk 0 0 11 flagLoc true true) .release .threadgroup false,
    .acc (mk 0 1 12 flagLoc true true) .monotonic .device false,
    .acc (mk 1 0 13 flagLoc false true) .acquire .device false,
    .acc (mk 1 0 14 dataLoc false false) .notatomic .device false
  ]

  let okUpgrade := match judgeSync uPoLocUpgrade true cl with | .ordered _ => true | _ => false
  let okRmwPoLoc := match judgeSync uRmwThenPoLoc true cl with | .ordered _ => true | _ => false
  let okDiffBroken := match judgeSync uDiffThreadBroken true cl with
    | .confirmed p => p.i == 0 && p.k == 4
    | _ => false
  IO.println s!"POLOC:{okUpgrade},{okRmwPoLoc},{okDiffBroken}"
"""
    out = _run_lean_stdin(snippet)
    assert "POLOC:true,true,true" in out, out


def test_p0_11b_same_footprint_and_aliased_views():
    """Exact canonical footprint `(loc, size)` blocks mixed-size atomic synchronization while
    preserving synchronization across aliased views with distinct `via` (zero false positives)."""
    snippet = """
import AIRLean.Check.SyncRace

open AIRLean.Check.SyncRace AIRLean.Check.Race AIRLean.Sem.Group

#eval do
  let dataLoc : Loc := ⟨1, 0, 0⟩
  let flagLoc : Loc := ⟨1, 1, 0⟩
  let mk (tg th line : Nat) (loc : Loc) (sz : Nat) (wr at_ : Bool) (via : Nat := 0) : Acc :=
    { tg, th, line, loc, size := sz, write := wr, atomic := at_,
      val := ByteArray.mk #[1, 0, 0, 0], via }
  let cl : Claim := ⟨0, 0, 10, (· == 0), some (0, 1, 13)⟩

  -- Mixed-size flag (8B release store vs 4B acquire load) does NOT synchronize
  let uMixedSize : Array SyncItem := #[
    .acc (mk 0 0 10 dataLoc 4 true false) .notatomic .device,
    .acc (mk 0 0 11 flagLoc 8 true true) .release .device,
    .acc (mk 1 0 12 flagLoc 4 false true) .acquire .device,
    .acc (mk 1 0 13 dataLoc 4 false false) .notatomic .device
  ]
  -- Aliased views of the same MTLBuffer (same canonical loc & size, distinct via) DO synchronize
  let uAliasedViews : Array SyncItem := #[
    .acc (mk 0 0 10 dataLoc 4 true false 0) .notatomic .device,
    .acc (mk 0 0 11 flagLoc 4 true true 10) .release .device,
    .acc (mk 1 0 12 flagLoc 4 false true 11) .acquire .device,
    .acc (mk 1 0 13 dataLoc 4 false false 0) .notatomic .device
  ]

  let okMixed := match judgeSync uMixedSize true cl with
    | .confirmed p => p.i == 0 && p.k == 3
    | _ => false
  let okAliased := match judgeSync uAliasedViews true cl with
    | .ordered _ => true
    | _ => false
  IO.println s!"FP:{okMixed},{okAliased}"
"""
    out = _run_lean_stdin(snippet)
    assert "FP:true,true" in out, out


def test_p0_11c_barrier_participating_threads():
    """Participating-thread bitmap `part` on `.bar` prevents early-exited threads from being
    ordered by a barrier they did not execute, and `Group.fireBarrier` populates `part`."""
    snippet = """
import AIRLean.Check.SyncRace
import AIRLean.Check.Replay

open AIRLean.Check.SyncRace AIRLean.Check.Race AIRLean.Sem.Group

#eval do
  let tgLoc : Loc := ⟨3, 0, 0⟩
  let mk (tg th line : Nat) (wr : Bool) : Acc :=
    { tg, th, line, loc := tgLoc, size := 4, write := wr, atomic := false,
      val := ByteArray.mk #[1, 0, 0, 0], via := 0 }
  let cl : AIRLean.Check.Race.Claim := ⟨0, 0, 10, (· == 0), some (32, 0, 11)⟩
  let partNoTh0 := (Array.replicate 64 true).set! 0 false
  let partAll := Array.replicate 64 true

  -- Thread 0 exited before the barrier (part[0] = false): race with thread 32 is NOT ordered
  let uExited : Array SyncItem := #[
    .acc (mk 0 0 10 true) .notatomic .device,
    .bar 0 3 (some partNoTh0),
    .acc (mk 0 32 11 false) .notatomic .device
  ]
  -- Both thread 0 and thread 32 participated (part[0] = true, part[32] = true): ordered
  let uBothPart : Array SyncItem := #[
    .acc (mk 0 0 10 true) .notatomic .device,
    .bar 0 3 (some partAll),
    .acc (mk 0 32 11 false) .notatomic .device
  ]

  let okExited := match judgeSync uExited true cl with
    | .confirmed p => p.i == 0 && p.k == 2
    | _ => false
  let okBothPart := match judgeSync uBothPart true cl with
    | .ordered _ => true
    | _ => false

  -- Group.fireBarrier records `part = some #[false, true]` when thread 0 already returned
  let stExit : AIRLean.Sem.Group.St Unit Unit := {
    ths := #[.done (), .barrier 1 1 3 ()],
    mem := (), tg := 0, epoch := 0, log := #[], notes := #[], syncs := 0, cur := 0,
    traceCap := 16
  }
  let fbOk := match AIRLean.Sem.Group.fireBarrier (fun _ => .done ()) stExit with
    | .ok st' =>
      match st'.syncTrace[0]? with
      | some (SyncEv.bar 0 3 (some ps)) => ps == #[false, true]
      | _ => false
    | .error _ => false

  -- Replay.syncItemOf and relaxMemFlags preserve `part`
  let it := AIRLean.Check.Replay.syncItemOf #[] {} (.bar 0 2 (some #[false, true]))
  let relaxed := AIRLean.Check.Replay.relaxMemFlags #[it]
  let replayOk := match relaxed[0]? with
    | some (SyncItem.bar 0 3 (some ps)) => ps == #[false, true]
    | _ => false

  IO.println s!"PART:{okExited},{okBothPart},{fbOk},{replayOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "PART:true,true,true,true" in out, out


def test_p0_11d_po_only_release_vs_over_release():
    """Verify P0-11d: `Release`/`Acquire` in `SyncHb` require program order (`Po`) for fences,
    whereas `OverRelease`/`OverAcquire` in `OverHb` retain cross-thread `ExecBarOrd`/`ExecSgBarOrd`
    (keeping `last_block_wide` `.ordered` with zero false positives)."""
    snippet = """
import AIRLean.Check.SyncRace

open AIRLean.Check.SyncRace AIRLean.Check.Race AIRLean.Sem.Group

-- Cross-thread fence + barrier + atomic is in OverRelease, NOT in exact Po-only Release.
def crossThreadFenceTrace : Array SyncItem := #[
  .fence 0 1 .seq_cst .device 1,
  .bar 0 1,
  .acc { tg := 0, th := 0, line := 11, loc := ⟨1, 1, 0⟩, size := 4,
         write := true, atomic := true, val := .empty, via := 0 } .monotonic .device true
]

example : OverRelease crossThreadFenceTrace 1 0 2 .device := by
  refine ⟨_, .monotonic, .device, true, rfl, rfl, .inr ⟨.inr (.inl ?_), 0, 1, .seq_cst, 1, rfl, rfl, rfl⟩⟩
  exact ⟨1, _, _, 1, none, by omega, by omega, rfl, rfl, rfl, rfl, rfl, rfl⟩

example : ¬ Release crossThreadFenceTrace 1 0 2 .device := by
  rintro ⟨a, o, s0, rmw, hu, _, hcase⟩
  cases hu
  rcases hcase with ⟨h02, _, _⟩ | ⟨⟨_, p, hp0, hp2⟩, _⟩
  · omega
  · simp [crossThreadFenceTrace, SyncItem.thread?] at hp0 hp2
    rw [← hp0] at hp2
    cases hp2

#eval do
  let devLoc : Loc := ⟨1, 0, 0⟩
  let flagLoc : Loc := ⟨1, 1, 0⟩
  let mk (tg th line : Nat) (loc : Loc) (wr at_ : Bool) : Acc :=
    { tg, th, line, loc, size := 4, write := wr, atomic := at_,
      val := ByteArray.mk #[1, 0, 0, 0], via := 0 }
  let cl : Claim := ⟨0, 1, 10, (· == 0), some (1, 1, 13)⟩
  let uLastBlock : Array SyncItem := #[
    .acc (mk 0 1 10 devLoc true false) .notatomic .device,
    .fence 0 1 .seq_cst .device 1,
    .bar 0 1,
    .acc (mk 0 0 11 flagLoc true true) .monotonic .device true,
    .acc (mk 1 0 12 flagLoc true true) .monotonic .device true,
    .bar 1 2,
    .fence 1 1 .seq_cst .device 1,
    .acc (mk 1 1 13 devLoc false false) .notatomic .device
  ]
  let orderedOk := match judgeSync uLastBlock true cl with | .ordered _ => true | _ => false
  IO.println s!"P11D:{orderedOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "P11D:true" in out, out


def test_p0_11e_and_p0_13_flags_and_same_simd_atomic():
    """Verify `Race.flagsCover` for `mem_texture` (`space == 4`) and `sameSimdAtomicConflict` in
    both `Race` and `SyncRace` (never promoted to `racyB` / `racySyncB`)."""
    snippet = """
import AIRLean.Check.SyncRace

open AIRLean.Check.Race AIRLean.Check.SyncRace AIRLean.Sem.Group

#eval do
  -- P0-11e: mem_texture flag (bit 2, value 4) covers space 4
  let texOk :=
    flagsCover 4 4 && flagsCover 7 4 && !flagsCover 3 4 && !flagsCover 0 4 &&
    flagsCover 1 1 && !flagsCover 2 1 && flagsCover 2 3 && !flagsCover 1 3

  let loc0 : Loc := ⟨1, 0, 0⟩
  let plain0 : Acc := { tg := 0, th := 0, line := 10, loc := loc0, size := 4,
                        write := true, atomic := false, val := ByteArray.mk #[1,0,0,0], via := 0 }
  let plain1 : Acc := { tg := 0, th := 1, line := 11, loc := loc0, size := 4,
                        write := false, atomic := false, val := .empty, via := 0 }
  let atom1 : Acc := { tg := 0, th := 1, line := 12, loc := loc0, size := 4,
                       write := false, atomic := true, val := .empty, via := 0, scope := 1 }
  let atom0 : Acc := { tg := 0, th := 0, line := 10, loc := loc0, size := 4,
                       write := true, atomic := true, val := .empty, via := 0, scope := 1 }
  let atomWide1 : Acc := { atom1 with size := 8 }
  let atomThScope1 : Acc := { atom1 with scope := 0 }

  -- Race.sameSimdAtomicConflict vs Race.racyB
  let tPlain : Array Item := #[.acc plain0, .acc plain1]
  let tAtPlain : Array Item := #[.acc plain0, .acc atom1]
  let tMixed : Array Item := #[.acc atom0, .acc atomWide1]
  let tThSc : Array Item := #[.acc atom0, .acc atomThScope1]
  let tExempt : Array Item := #[.acc atom0, .acc atom1]
  let raceOk :=
    !AIRLean.Check.Race.sameSimdAtomicConflict tPlain 0 1 loc0 && !racyB tPlain 0 1 loc0 &&
    AIRLean.Check.Race.sameSimdAtomicConflict tAtPlain 0 1 loc0 && !racyB tAtPlain 0 1 loc0 &&
    AIRLean.Check.Race.sameSimdAtomicConflict tMixed 0 1 loc0 && !racyB tMixed 0 1 loc0 &&
    AIRLean.Check.Race.sameSimdAtomicConflict tThSc 0 1 loc0 && !racyB tThSc 0 1 loc0 &&
    !AIRLean.Check.Race.sameSimdAtomicConflict tExempt 0 1 loc0 && !racyB tExempt 0 1 loc0

  -- SyncRace.sameSimdAtomicConflict vs SyncRace.racySyncB
  let uAtPlain : Array SyncItem := #[.acc plain0 .notatomic .device, .acc atom1 .acquire .threadgroup]
  let uMixed : Array SyncItem := #[.acc atom0 .release .threadgroup, .acc atomWide1 .acquire .threadgroup]
  let uThSc : Array SyncItem := #[.acc atom0 .release .threadgroup, .acc atom1 .acquire .thread]
  let uExempt : Array SyncItem := #[.acc atom0 .release .threadgroup, .acc atom1 .acquire .threadgroup]
  let syncOk :=
    AIRLean.Check.SyncRace.sameSimdAtomicConflict uAtPlain 0 1 loc0 && !racySyncB uAtPlain 0 1 loc0 &&
    AIRLean.Check.SyncRace.sameSimdAtomicConflict uMixed 0 1 loc0 && !racySyncB uMixed 0 1 loc0 &&
    AIRLean.Check.SyncRace.sameSimdAtomicConflict uThSc 0 1 loc0 && !racySyncB uThSc 0 1 loc0 &&
    !AIRLean.Check.SyncRace.sameSimdAtomicConflict uExempt 0 1 loc0 && !racySyncB uExempt 0 1 loc0

  IO.println s!"P13:{texOk},{raceOk},{syncOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "P13:true,true,true" in out, out


def test_p0_12_racedet_barrier_collective_ordering_and_uses_atomics():
    """Verify P0-12 in `Sem/RaceDet.lean`:
    - `St.barrier` clears `tgm` only when `all &&& 2 != 0` (and `!strict`).
    - `St.collective` only suppresses same-SIMD conflicts in `conflict` when `isMemBar = true`.
    - `usesAtomics` returns `true` on unknown external declarations.
    - `hasOrdering` fails closed on unrecognized `air.atomic.*` and checks cmpxchg fail order."""
    snippet = """
import AIRLean.Sem.RaceDet
import AIRLean.IR.Parse

open AIRLean.Sem.RaceDet AIRLean.IR

#eval do
  -- 1. St.barrier tgm clearing
  let dummyRec : Rec := { tg := 0, th := 0, wit := (⟨0,0,0⟩, ⟨0,0,0⟩), epoch := 0, mask := 0xF,
                          write := true, atomic := false, line := 1, taint := false, phase := 0, snap := 1 }
  let S0 : St := ({} : St).start 0 64
  let S0 := { S0 with tgm := S0.tgm.insert (key 0 0) (.one dummyRec) }
  let SdevOnly := S0.barrier 1 false [0, 1] 1 false
  let StgBar := S0.barrier 2 false [0, 1] 2 false
  let StgStrict := S0.barrier 2 false [0, 1] 2 true
  let barOk := !SdevOnly.tgm.isEmpty && StgBar.tgm.isEmpty && !StgStrict.tgm.isEmpty

  -- 2. St.collective isMemBar=false vs isMemBar=true in conflict
  let C : Cfg := {}
  let a1 : Access := { th := 1, wit := (⟨0,0,0⟩, ⟨1,0,0⟩), write := false, atomic := false,
                       line := 2, taint := false, plain := true }
  let Sval := (({} : St).start 0 32).collective 0 0x3 false
  let Sbar := (({} : St).start 0 32).collective 0 0x3 true
  let valConflicts := match conflict C Sval 1 0 0 dummyRec a1 0xF 0 with
    | .ok (_, some o) => o.info.tmpl == Tmpl.tgSg && !o.definite
    | _ => false
  let barOrders := match conflict C Sbar 1 0 0 dummyRec a1 0xF 0 with
    | .ok (_, none) => true
    | _ => false
  -- Earlier membar (phase 1) followed by value collective (phase 2):
  -- record at phase 0 is still ordered, record at phase 1 conflicts across phase 2!
  let SbarThenVal := Sbar.collective 0 0x3 false
  let recPh1 : Rec := { dummyRec with phase := 1 }
  let chainOk :=
    (match conflict C SbarThenVal 1 0 0 dummyRec a1 0xF 0 with | .ok (_, none) => true | _ => false) &&
    (match conflict C SbarThenVal 1 0 0 recPh1 a1 0xF 0 with | .ok (_, some o) => o.info.tmpl == Tmpl.tgSg | _ => false)

  -- 3. usesAtomics alignment on unknown external declaration vs defined helper
  let extMod : Module := {
    functions := [{ name := "custom_ext_sync", ret := .void, params := [], blocks := #[] }]
  }
  let defMod : Module := {
    functions := [{
      name := "pure_helper", ret := .void, params := [],
      blocks := #[{ label := "entry", instrs := #[{ res := none, ty := .void, op := .ret none, line := 1 }] }]
    }]
  }
  let usesOk := usesAtomics extMod && !usesAtomics defMod

  -- 4. hasOrdering fail-closed on unrecognized air.atomic.* and cmpxchg fail ordering
  let mkCall (n : String) (args : List Value) : Instr :=
    { res := some "r", ty := .int 32, op := .call n (.int 32) args [], line := 1 }
  let p0 : Value := .null (.ptr (.int 32) 1)
  let z : Value := .int (.int 32) 0
  let acq : Value := .int (.int 32) 2
  let ordOk :=
    !hasOrdering (mkCall "air.atomic.global.load.i32" [p0, z]) &&
    hasOrdering (mkCall "air.atomic.global.load.i32" [p0, acq]) &&
    !hasOrdering (mkCall "air.atomic.global.add.i32" [p0, z, z]) &&
    !hasOrdering (mkCall "air.atomic.global.cmpxchg.weak.i32" [p0, p0, z, z, z]) &&
    hasOrdering (mkCall "air.atomic.global.cmpxchg.weak.i32" [p0, p0, z, z, acq]) &&
    hasOrdering (mkCall "air.atomic.global.unknown_op.i32" [p0, z, z]) &&
    hasOrdering (mkCall "air.atomic.weirdspace.load.i32" [p0, z]) &&
    hasOrdering (mkCall "air.atomic.mystery" [z, z, z])

  IO.println s!"P12:{barOk},{valConflicts},{barOrders},{chainOk},{usesOk},{ordOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "P12:true,true,true,true,true,true" in out, out


def test_p0_17_barrier_lint_missing_participant_and_varying_seeds():
    """Verify P0-17 in `Verdict/BarrierLint.lean`:
    - `if (tid < 16) barrier(); else return;` emits a missing-participant lead.
    - Non-builtin varying seeds (`atomicrmw`, `cmpxchg`, volatile load, loop-carried device load)
      emit leads even when the kernel takes no thread-position builtin.
    - Uniform constant-space loop emits 0 leads."""
    early_ir = """
declare void @air.wg.barrier(i32, i32)
define void @early_bar(i32 %tid) {
entry:
  %c = icmp ult i32 %tid, 16
  br i1 %c, label %bar, label %exit
bar:
  call void @air.wg.barrier(i32 2, i32 1)
  br label %exit
exit:
  ret void
}
!air.kernel = !{!0}
!0 = !{void (i32)* @early_bar, !1, !2}
!1 = !{}
!2 = !{!3}
!3 = !{i32 0, !"air.thread_index_in_threadgroup"}
"""
    rmw_ir = """
declare void @air.wg.barrier(i32, i32)
define void @rmw_bar(i32 addrspace(1)* %p) {
entry:
  %v = atomicrmw add i32 addrspace(1)* %p, i32 1 monotonic
  %c = icmp eq i32 %v, 0
  br i1 %c, label %bar, label %exit
bar:
  call void @air.wg.barrier(i32 2, i32 1)
  br label %exit
exit:
  ret void
}
!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*)* @rmw_bar, !1, !2}
!1 = !{}
!2 = !{!3}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
"""
    loop_dev_ir = """
declare void @air.wg.barrier(i32, i32)
define void @loop_dev_bar(i32 addrspace(1)* %p) {
entry:
  br label %loop
loop:
  %v = load i32, i32 addrspace(1)* %p, align 4
  %c = icmp eq i32 %v, 0
  br i1 %c, label %body, label %exit
body:
  call void @air.wg.barrier(i32 2, i32 1)
  br label %loop
exit:
  ret void
}
!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*)* @loop_dev_bar, !1, !2}
!1 = !{}
!2 = !{!3}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
"""
    uniform_const_ir = """
declare void @air.wg.barrier(i32, i32)
define void @uniform_const(i32 addrspace(2)* %p) {
entry:
  br label %loop
loop:
  %v = load i32, i32 addrspace(2)* %p, align 4
  %c = icmp eq i32 %v, 0
  br i1 %c, label %body, label %exit
body:
  call void @air.wg.barrier(i32 2, i32 1)
  br label %loop
exit:
  ret void
}
!air.kernel = !{!0}
!0 = !{void (i32 addrspace(2)*)* @uniform_const, !1, !2}
!1 = !{}
!2 = !{!3}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
"""
    snippet = f"""
import AIRLean.Verdict.BarrierLint

open AIRLean.Verdict.BarrierLint AIRLean.IR.Parse

#eval do
  let check (txt k : String) : IO Nat := do
    match parseModule txt.toUTF8 with
    | .ok m => pure (leads m k).length
    | .error e => throw (IO.userError s!"parse {{k}}: {{e.msg}}")
  let nEarly ← check {json.dumps(early_ir)} "early_bar"
  let nRmw ← check {json.dumps(rmw_ir)} "rmw_bar"
  let nLoopDev ← check {json.dumps(loop_dev_ir)} "loop_dev_bar"
  let nUniform ← check {json.dumps(uniform_const_ir)} "uniform_const"
  IO.println s!"LINT:{{nEarly}},{{nRmw}},{{nLoopDev}},{{nUniform}}"
"""
    out = _run_lean_stdin(snippet)
    assert "LINT:1,1,1,0" in out, out


def test_p0_10_eval_driver_cache_invalidation(tmp_path: Path):
    """Verify P0-10 in `Sem/EvalDriver.lean`:
    - `parseAir` includes SHA-256 content hash in `AirKey` (same path/size/mtime rewrite misses).
    - `globalsFingerprint` distinguishes different global allocs, function_constants, and fills."""
    ll_path = tmp_path / "same_size.ll"
    ir1 = (
        "define void @k(i32 addrspace(1)* %out) {\n"
        "entry:\n"
        "  store i32 1111, i32 addrspace(1)* %out, align 4\n"
        "  ret void\n"
        "}\n"
        "!air.kernel = !{!0}\n"
        "!0 = !{void (i32 addrspace(1)*)* @k, !1, !2}\n"
        "!1 = !{}\n"
        "!2 = !{!3}\n"
        '!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", '
        '!"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}\n'
    )
    ir2 = ir1.replace("1111", "2222")
    assert len(ir1.encode()) == len(ir2.encode())
    ll_path.write_text(ir1)
    st = ll_path.stat()

    snippet = f"""
import AIRLean.Sem.EvalDriver

open LeanEval AIRLean.Sem Lean

#eval do
  let p : System.FilePath := {json.dumps(str(ll_path))}
  let res1 ← (parseAir p "k").run
  let (k1, m1) ← match res1 with | .ok x => pure x | .error e => throw (IO.userError e)
  IO.FS.writeFile p {json.dumps(ir2)}
  let res2 ← (parseAir p "k").run
  let (k2, m2) ← match res2 with | .ok x => pure x | .error e => throw (IO.userError e)
  let airKeyChanged := k1 != k2
  let getConst (m : AIRLean.IR.Module) : Int :=
    match m.function? "k" with
    | some f =>
      match f.blocks[0]? with
      | some b =>
        match b.instrs[0]? with
        | some i => match i.op with | .store (.int _ v) _ _ => v | _ => -1
        | none => -1
      | none => -1
    | none => -1
  let parsedUpdated := getConst m1 == 1111 && getConst m2 == 2222

  let g1 : Std.HashMap String Val := ({{}} : Std.HashMap String Val).insert "g" (.ptr 1 ⟨10, 0⟩)
  let g2 : Std.HashMap String Val := ({{}} : Std.HashMap String Val).insert "g" (.ptr 1 ⟨11, 0⟩)
  let fc1 : Json := Json.mkObj [("0", Json.num 1)]
  let fc2 : Json := Json.mkObj [("0", Json.num 2)]
  let fpAllocDiff := globalsFingerprint g1 fc1 "" != globalsFingerprint g2 fc1 ""
  let fpFcDiff := globalsFingerprint g1 fc1 "" != globalsFingerprint g1 fc2 ""
  let fpFillDiff := globalsFingerprint g1 fc1 "" != globalsFingerprint g1 fc1 "ones"
  let fpSame := globalsFingerprint g1 fc1 "" == globalsFingerprint g1 fc1 ""

  IO.println s!"CACHE:{{airKeyChanged}},{{parsedUpdated}},{{fpAllocDiff}},{{fpFcDiff}},{{fpFillDiff}},{{fpSame}}"
"""
    os.utime(ll_path, (st.st_atime, st.st_mtime))
    out = _run_lean_stdin(snippet)
    assert "CACHE:true,true,true,true,true,true" in out, out
