"""Audit-27 synchronization soundness tests (P0-1, P0-2, P0-6, P0-12, T1-6).

Covers:
- P0-2: `device_coherent` / `system_coherent` scope (2 / 3) vs plain non-coherent accesses.
- P0-1: release-sequence propagation through relaxed atomic RMW chains vs broken plain atomic stores.
- P0-6: `mem_flags` space scoping on `threadgroup_barrier`, `simdgroup_barrier`, and `atomic_thread_fence`.
- T1-6: `isMemBarrier` (`air.simdgroup.barrier` only, not `simd_sum`/`quad_*`) and 32-bit `laneMask`
  excluding `.done _` and non-participating lanes.
- P0-12: fail-closed `exitBeforeBarrier` (never `.refuted`) and `mem_none` barrier handling.
"""
from __future__ import annotations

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


def test_p0_2_coherent_scope_and_plain_race():
    """`device_coherent` has scope 2, `system_coherent` has scope 3; matching coherent pairs are
    exempt cross-TG while coherent-vs-plain non-coherent still races."""
    snippet = """
import AIRLean.Sem.GroupEval
import AIRLean.Check.SyncRace

open AIRLean.Sem.Group AIRLean.Sem.GroupEval AIRLean.Check.Race AIRLean.Check.SyncRace

#eval do
  let scOk :=
    coherentScope "air.load.device_coherent.i32" == 2 &&
    coherentScope "air.store.device_coherent.i32" == 2 &&
    coherentScope "air.load.system_coherent.i32" == 3 &&
    coherentScope "air.store.system_coherent.i32" == 3
  let loc0 : Loc := ⟨1, 0, 0⟩
  let cohSt : Acc := { tg := 0, th := 0, line := 10, loc := loc0, size := 4,
                       write := true, atomic := true, val := .empty, via := 0, scope := 2 }
  let cohLd : Acc := { tg := 1, th := 0, line := 11, loc := loc0, size := 4,
                       write := false, atomic := true, val := .empty, via := 0, scope := 2 }
  let plainLd : Acc := { tg := 1, th := 0, line := 12, loc := loc0, size := 4,
                         write := false, atomic := false, val := .empty, via := 0, scope := 2 }
  let narrowSt : Acc := { cohSt with scope := 1 }
  let pairExemptOk :=
    atomicPairExempt cohSt cohLd &&
    !atomicPairExempt cohSt plainLd &&
    !atomicPairExempt narrowSt cohLd
  let cl : Claim := ⟨0, 0, 10, (· == 0), some (0, 1, 11)⟩
  let cohSafe := match AIRLean.Check.Race.judge #[.acc cohSt, .acc cohLd] 0 true cl with
    | .confirmed _ => false
    | _ => true
  let clPlain : Claim := ⟨0, 0, 10, (· == 0), some (0, 1, 12)⟩
  let cohVsPlainRaces := match AIRLean.Check.Race.judge #[.acc cohSt, .acc plainLd] 0 true clPlain with
    | .confirmed p => p.i == 0 && p.k == 1
    | _ => false
  IO.println s!"COH:{scOk},{pairExemptOk},{cohSafe},{cohVsPlainRaces}"
"""
    out = _run_lean_stdin(snippet)
    assert "COH:true,true,true,true" in out, out


def test_p0_1_release_sequence_valid_vs_broken_non_rmw():
    """Release-sequence twin in `SyncRace.judgeSync`:
    - Valid: TG0 device release -> TG1 device relaxed RMW -> TG1 threadgroup acquire => `.ordered`
    - Valid 2-hop scope upgrade: TG0 tg release -> TG0 dev RMW -> TG1 dev RMW -> TG1 tg acquire => `.ordered`
    - Broken non-RMW: TG0 device release -> TG1 device plain relaxed store -> TG1 tg acquire => `.confirmed`
    - Broken scope: TG0 device release -> TG1 threadgroup relaxed RMW -> TG1 tg acquire => `.confirmed`
    """
    snippet = """
import AIRLean.Check.SyncRace

open AIRLean.Check.SyncRace AIRLean.Check.Race AIRLean.Sem.Group

#eval do
  let dataLoc : Loc := ⟨1, 0, 0⟩
  let flagLoc : Loc := ⟨1, 1, 0⟩
  let mk (tg th line : Nat) (loc : Loc) (wr at_ : Bool) : Acc :=
    { tg, th, line, loc, size := 4, write := wr, atomic := at_,
      val := ByteArray.mk #[1, 0, 0, 0], via := 0 }
  let cl : Claim := ⟨0, 0, 10, (· == 0), some (32, 1, 14)⟩

  -- Valid release sequence: TG0 release(dev) -> TG1 relaxed RMW(dev) -> TG1 acquire(tg)
  let uValid : Array SyncItem := #[
    .acc (mk 0 0 10 dataLoc true false) .notatomic .device false,
    .acc (mk 0 0 11 flagLoc true true) .release .device false,
    .acc (mk 1 0 12 flagLoc true true) .monotonic .device true,
    .acc (mk 1 32 13 flagLoc false true) .acquire .threadgroup false,
    .acc (mk 1 32 14 dataLoc false false) .notatomic .device false
  ]
  -- Valid 2-hop scope upgrade: TG0 release(tg) -> TG0 RMW(dev) -> TG1 RMW(dev) -> TG1 acquire(tg)
  let uUpgrade : Array SyncItem := #[
    .acc (mk 0 0 10 dataLoc true false) .notatomic .device false,
    .acc (mk 0 0 11 flagLoc true true) .release .threadgroup false,
    .acc (mk 0 1 12 flagLoc true true) .monotonic .device true,
    .acc (mk 1 0 13 flagLoc true true) .monotonic .device true,
    .acc (mk 1 32 15 flagLoc false true) .acquire .threadgroup false,
    .acc (mk 1 32 14 dataLoc false false) .notatomic .device false
  ]
  -- Broken twin: middle op is a plain relaxed atomic store (isRmw = false), breaking the release seq
  let uBrokenStore : Array SyncItem := #[
    .acc (mk 0 0 10 dataLoc true false) .notatomic .device false,
    .acc (mk 0 0 11 flagLoc true true) .release .device false,
    .acc (mk 1 0 12 flagLoc true true) .monotonic .device false,
    .acc (mk 1 32 13 flagLoc false true) .acquire .threadgroup false,
    .acc (mk 1 32 14 dataLoc false false) .notatomic .device false
  ]
  -- Broken twin: middle RMW has narrow threadgroup scope (does not mutually include TG0)
  let uBrokenScope : Array SyncItem := #[
    .acc (mk 0 0 10 dataLoc true false) .notatomic .device false,
    .acc (mk 0 0 11 flagLoc true true) .release .device false,
    .acc (mk 1 0 12 flagLoc true true) .monotonic .threadgroup true,
    .acc (mk 1 32 13 flagLoc false true) .acquire .threadgroup false,
    .acc (mk 1 32 14 dataLoc false false) .notatomic .device false
  ]

  let okValid := match judgeSync uValid true cl with | .ordered _ => true | _ => false
  let okUpgrade := match judgeSync uUpgrade true cl with | .ordered _ => true | _ => false
  let okBrokenStore := match judgeSync uBrokenStore true cl with
    | .confirmed p => p.i == 0 && p.k == 4
    | _ => false
  let okBrokenScope := match judgeSync uBrokenScope true cl with
    | .confirmed p => p.i == 0 && p.k == 4
    | _ => false
  IO.println s!"RS:{okValid},{okUpgrade},{okBrokenStore},{okBrokenScope}"
"""
    out = _run_lean_stdin(snippet)
    assert "RS:true,true,true,true" in out, out


def test_p0_6_mem_flags_barrier_and_fence_space_scoping():
    """Verify `mem_flags` space scoping in `Race.judge` and `SyncRace.judgeSync`:
    - `mem_none` (0) orders neither device (space 1) nor threadgroup (space 3).
    - `mem_threadgroup` (2) orders space 3, NOT space 1.
    - `mem_device` (1) orders space 1, NOT space 3.
    - `last_block_wide` execution barrier + `DEV_FENCE` remains `.ordered`.
    """
    snippet = """
import AIRLean.Check.SyncRace

open AIRLean.Check.SyncRace AIRLean.Check.Race AIRLean.Sem.Group

#eval do
  let devLoc : Loc := ⟨1, 0, 0⟩
  let tgLoc : Loc := ⟨3, 0, 0⟩
  let flagLoc : Loc := ⟨1, 1, 0⟩
  let mk (tg th line : Nat) (loc : Loc) (wr at_ : Bool) : Acc :=
    { tg, th, line, loc, size := 4, write := wr, atomic := at_,
      val := ByteArray.mk #[1, 0, 0, 0], via := 0 }
  let clIntra : Claim := ⟨0, 0, 10, (· == 0), some (32, 0, 11)⟩
  let clCross : Claim := ⟨0, 0, 10, (· == 0), some (0, 1, 13)⟩

  -- Race.judge barrier flags matrix
  let devNone := match AIRLean.Check.Race.judge #[.acc (mk 0 0 10 devLoc true false), .bar 0 0, .acc (mk 0 32 11 devLoc false false)] 0 true clIntra with
    | .confirmed _ => true | _ => false
  let devTgOnly := match AIRLean.Check.Race.judge #[.acc (mk 0 0 10 devLoc true false), .bar 0 2, .acc (mk 0 32 11 devLoc false false)] 0 true clIntra with
    | .confirmed _ => true | _ => false
  let devDevOk := match AIRLean.Check.Race.judge #[.acc (mk 0 0 10 devLoc true false), .bar 0 1, .acc (mk 0 32 11 devLoc false false)] 0 true clIntra with
    | .none _ => true | _ => false
  let tgDevOnly := match AIRLean.Check.Race.judge #[.acc (mk 0 0 10 tgLoc true false), .bar 0 1, .acc (mk 0 32 11 tgLoc false false)] 0 true clIntra with
    | .confirmed _ => true | _ => false
  let tgTgOk := match AIRLean.Check.Race.judge #[.acc (mk 0 0 10 tgLoc true false), .bar 0 2, .acc (mk 0 32 11 tgLoc false false)] 0 true clIntra with
    | .none _ => true | _ => false

  -- SyncRace.judgeSync fence flags matrix (device memory with mem_threadgroup vs mem_device fence)
  let fenceWrong := match judgeSync #[
      .acc (mk 0 0 10 devLoc true false) .notatomic .device,
      .fence 0 0 .seq_cst .device 2,
      .acc (mk 0 0 11 flagLoc true true) .monotonic .device,
      .acc (mk 1 0 12 flagLoc false true) .monotonic .device,
      .fence 1 0 .seq_cst .device 2,
      .acc (mk 1 0 13 devLoc false false) .notatomic .device
    ] true clCross with
    | .confirmed _ => true | _ => false
  let fenceRight := match judgeSync #[
      .acc (mk 0 0 10 devLoc true false) .notatomic .device,
      .fence 0 0 .seq_cst .device 1,
      .acc (mk 0 0 11 flagLoc true true) .monotonic .device,
      .acc (mk 1 0 12 flagLoc false true) .monotonic .device,
      .fence 1 0 .seq_cst .device 1,
      .acc (mk 1 0 13 devLoc false false) .notatomic .device
    ] true clCross with
    | .ordered _ => true | _ => false

  -- Cross-TG barrier before release atomic: mem_threadgroup fails to order device write, mem_device orders it
  let clCross1 : Claim := ⟨0, 1, 10, (· == 0), some (1, 1, 13)⟩
  let barRelWrong := match judgeSync #[
      .acc (mk 0 1 10 devLoc true false) .notatomic .device,
      .bar 0 2,
      .acc (mk 0 0 11 flagLoc true true) .release .device,
      .acc (mk 1 0 12 flagLoc false true) .acquire .device,
      .bar 1 3,
      .acc (mk 1 1 13 devLoc false false) .notatomic .device
    ] true clCross1 with
    | .confirmed _ => true | _ => false
  let barRelRight := match judgeSync #[
      .acc (mk 0 1 10 devLoc true false) .notatomic .device,
      .bar 0 1,
      .acc (mk 0 0 11 flagLoc true true) .release .device,
      .acc (mk 1 0 12 flagLoc false true) .acquire .device,
      .bar 1 3,
      .acc (mk 1 1 13 devLoc false false) .notatomic .device
    ] true clCross1 with
    | .ordered _ => true | _ => false

  -- last_block_wide: atomic_fetch_add -> threadgroup_barrier(mem_threadgroup) -> DEV_FENCE -> read
  let lastBlockOk := match judgeSync #[
      .acc (mk 0 1 10 devLoc true false) .notatomic .device,
      .fence 0 1 .seq_cst .device 1,
      .bar 0 1,
      .acc (mk 0 0 11 flagLoc true true) .monotonic .device true,
      .acc (mk 1 0 12 flagLoc true true) .monotonic .device true,
      .bar 1 2,
      .fence 1 1 .seq_cst .device 1,
      .acc (mk 1 1 13 devLoc false false) .notatomic .device
    ] true clCross1 with
    | .ordered _ => true | _ => false

  IO.println s!"FLAGS:{devNone},{devTgOnly},{devDevOk},{tgDevOnly},{tgTgOk},{fenceWrong},{fenceRight},{barRelWrong},{barRelRight},{lastBlockOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "FLAGS:true,true,true,true,true,true,true,true,true,true" in out, out


def test_t1_6_non_barrier_simd_sum_and_partial_lanemask():
    """Verify `isMemBarrier` and 32-bit `laneMask` on `SyncEv.sgBar` / `SyncItem.sgBar`:
    - `simd_sum` (`isMemBarrier = false`) never orders memory accesses.
    - `simdgroup_barrier` with `mem_none` (flags = 0) never orders device accesses.
    - `simdgroup_barrier` with `laneMask` excluding an endpoint lane (e.g. `.done _` lane) never orders it.
    - `simdgroup_barrier` with `mem_device` and both endpoints in `laneMask` orders them.
    - `Group.fireSg` sets `isMemBarrier = true` only for `.sync`, excludes `.done _` lanes from
      `laneMask`, and splits `quad_*` collectives into 4-lane masks.
    """
    snippet = """
import AIRLean.Check.SyncRace

open AIRLean.Check.SyncRace AIRLean.Check.Race AIRLean.Sem.Group AIRLean.Sem AIRLean.IR

#eval do
  let devLoc : Loc := ⟨1, 0, 0⟩
  let flagLoc : Loc := ⟨1, 1, 0⟩
  let mk (tg th line : Nat) (loc : Loc) (wr at_ : Bool) : Acc :=
    { tg, th, line, loc, size := 4, write := wr, atomic := at_,
      val := ByteArray.mk #[1, 0, 0, 0], via := 0 }
  let cl : Claim := ⟨0, 0, 10, (· == 0), some (0, 1, 13)⟩

  let simdSumRaces := match judgeSync #[
      .acc (mk 0 0 10 devLoc true false) .notatomic .device,
      .sgBar 0 0 3 false 0xFFFFFFFF,
      .acc (mk 0 1 11 flagLoc true true) .release .device,
      .acc (mk 1 0 12 flagLoc false true) .acquire .device,
      .acc (mk 1 0 13 devLoc false false) .notatomic .device
    ] true cl with
    | .confirmed _ => true | _ => false

  let sgBarMemNoneRaces := match judgeSync #[
      .acc (mk 0 0 10 devLoc true false) .notatomic .device,
      .sgBar 0 0 0 true 0xFFFFFFFF,
      .acc (mk 0 1 11 flagLoc true true) .release .device,
      .acc (mk 1 0 12 flagLoc false true) .acquire .device,
      .acc (mk 1 0 13 devLoc false false) .notatomic .device
    ] true cl with
    | .confirmed _ => true | _ => false

  let sgBarExcludedLaneRaces := match judgeSync #[
      .acc (mk 0 0 10 devLoc true false) .notatomic .device,
      .sgBar 0 0 1 true 0xFFFFFFFE,  -- bit 0 clear: lane 0 did not participate
      .acc (mk 0 1 11 flagLoc true true) .release .device,
      .acc (mk 1 0 12 flagLoc false true) .acquire .device,
      .acc (mk 1 0 13 devLoc false false) .notatomic .device
    ] true cl with
    | .confirmed _ => true | _ => false

  let sgBarValidOrdered := match judgeSync #[
      .acc (mk 0 0 10 devLoc true false) .notatomic .device,
      .sgBar 0 0 1 true 0x00000003,  -- lanes 0 & 1 both participate, mem_device
      .acc (mk 0 1 11 flagLoc true true) .release .device,
      .acc (mk 1 0 12 flagLoc false true) .acquire .device,
      .acc (mk 1 0 13 devLoc false false) .notatomic .device
    ] true cl with
    | .ordered _ => true | _ => false

  -- Check Group.sgBarInfo and Group.sgQuadMasks directly
  let syncCs : List (Nat × (Coll × Array Val)) := [
    (1, ({ kind := .sync }, #[.int 32 2, .int 32 4])),
    (2, ({ kind := .sync }, #[.int 32 2, .int 32 4]))
  ]
  let (flS, imbS, qS, maskS) := sgBarInfo syncCs
  let syncInfoOk := flS == 2 && imbS && !qS && maskS == (0x6 : UInt32)

  let sumCs : List (Nat × (Coll × Array Val)) := [
    (0, ({ kind := .reduce .sum false }, #[.int 32 1])),
    (1, ({ kind := .reduce .sum false }, #[.int 32 2]))
  ]
  let (flR, imbR, qR, maskR) := sgBarInfo sumCs
  let sumInfoOk := flR == 0 && !imbR && !qR && maskR == (0x3 : UInt32)

  let quadCs : List (Nat × (Coll × Array Val)) := [
    (0, ({ kind := .shuffle, quad := true }, #[.int 32 1, .int 32 1])),
    (1, ({ kind := .shuffle, quad := true }, #[.int 32 2, .int 32 0])),
    (4, ({ kind := .shuffle, quad := true }, #[.int 32 3, .int 32 1])),
    (5, ({ kind := .shuffle, quad := true }, #[.int 32 4, .int 32 0]))
  ]
  let (_, imbQ, qQ, maskQ) := sgBarInfo quadCs
  let qMasks := sgQuadMasks maskQ
  let quadOk := !imbQ && qQ && qMasks == [(0x3 : UInt32), (0x30 : UInt32)]

  IO.println s!"SGBAR:{simdSumRaces},{sgBarMemNoneRaces},{sgBarExcludedLaneRaces},{sgBarValidOrdered},{syncInfoOk},{sumInfoOk},{quadOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "SGBAR:true,true,true,true,true,true,true" in out, out


def test_p0_12_fire_barrier_preserves_flags_and_exit_before_barrier_note():
    """Verify `Group.fireBarrier` preserves `mem_flags` in both `Event` and `SyncEv.bar`,
    and records `Note.exitBeforeBarrier` when a thread exits before reaching the barrier."""
    snippet = """
import AIRLean.Sem.Group
import AIRLean.Check.Race

open AIRLean.Sem.Group AIRLean.Check.Race

#eval do
  -- Thread 0 exits early (.done); threads 1..3 wait at barrier with mem_flags = 0 (mem_none).
  let ths : Array (Yield Unit Unit) := #[
    .done (),
    .barrier 10 10 0 (),
    .barrier 10 10 0 (),
    .barrier 10 10 0 ()
  ]
  let st0 : St Unit Unit := {
    ths, mem := (), tg := 0, epoch := 0, log := #[], notes := #[], syncs := 0, cur := 0,
    trace := #[], traceCap := 16, syncTrace := #[]
  }
  let ok := match fireBarrier (fun _ => .done ()) st0 with
    | .ok st1 =>
      let hasExitNote := st1.notes.any (· == Note.exitBeforeBarrier 0 0 1 3)
      let evFlagOk := match (st1.trace[0]? : Option Event) with
        | some ev => ev.kind == EvKind.barrier && ev.flags == 0
        | none => false
      let sevFlagOk := match (st1.syncTrace[0]? : Option SyncEv) with
        | some (.bar 0 0 (some #[false, true, true, true])) => true
        | _ => false
      let itemFlagOk := match items st1.trace st1.log with
        | some #[.bar 0 0] => true
        | _ => false
      hasExitNote && evFlagOk && sevFlagOk && itemFlagOk
    | .error _ => false
  IO.println s!"P012:{ok}"
"""
    out = _run_lean_stdin(snippet)
    assert "P012:true" in out, out
