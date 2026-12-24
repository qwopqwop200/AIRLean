"""Wave 4C regression tests for:
- Formally proved redundant-barrier analysis in `Prove/RedundantBarrier.lean`
  (`ThreadFp`, `IntervalFp`, `mergeThreadFp`, `mergeIntervalFp`, `pairDisjointB`,
  `intervalRaceFreeB`, `barrierRedundantB`, `barrierRedundantObls`,
  `pairDisjointB_sound`, `barrierRedundantB_sound`,
  `barrierRedundant_preserves_epoch_raceFree`),
- Non-tiered `perf-redundant-barrier` advisory notes in `airlean/report/perf.py`
  (`redundant_barrier_notes`, `PerfNote`, `write`/`load`, `section`).
"""
from __future__ import annotations

import subprocess
from pathlib import Path

import pytest
from conftest import lean_bin

from airlean.report import perf

LEAN_DIR = Path(__file__).resolve().parents[2] / "lean"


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


@pytest.mark.lean
def test_concrete_redundant_and_essential_barriers():
    """Buggy/fixed pairs for `barrierRedundantB`:
    1. Disjoint per-thread accesses `tile[tid] = a[tid]; barrier(); out[tid] = tile[tid]` -> true.
    2. Empty / consecutive double barrier `barrier(); barrier()` -> true.
    3. Essential RAW barrier `tile[tid] = a[tid]; barrier(); out[tid] = tile[tid ^ 1]` -> false.
    4. Essential WAR barrier `x = tile[tid ^ 1]; barrier(); tile[tid] = y` -> false.
    5. Dynamic read region conflicting with another thread's write across barrier -> false.
    6. Essential WAW barrier across distinct threads, mismatched sizes -> false; R-R sharing -> true.
    """
    snippet = """
import AIRLean.Prove.RedundantBarrier

open AIRLean.Sem.Group (Loc)
open AIRLean.Prove.RedundantBarrier

def loc (sp al off : Nat) : Loc := { space := sp, alloc := al, off := off }

#eval do
  -- 4 threads; device buffers: a = (1, 0), out = (1, 1); threadgroup tile = (3, 0)
  let tids := #[0, 1, 2, 3]

  -- Case 1 (REDUNDANT): tile[tid] = a[tid]; barrier(); out[tid] = tile[tid]
  let e1Disjoint : IntervalFp := tids.map fun tid =>
    { reads := [loc 1 0 (tid * 4)], writes := [loc 3 0 (tid * 4)], regions := [] }
  let e2Disjoint : IntervalFp := tids.map fun tid =>
    { reads := [loc 3 0 (tid * 4)], writes := [loc 1 1 (tid * 4)], regions := [] }
  let c1 := barrierRedundantB e1Disjoint e2Disjoint

  -- Case 2 (REDUNDANT): empty / consecutive double barrier `barrier(); barrier()`
  let eEmpty : IntervalFp := tids.map fun _ => { reads := [], writes := [], regions := [] }
  let c2 := barrierRedundantB eEmpty eEmpty

  -- Case 3 (ESSENTIAL RAW): tile[tid] = a[tid]; barrier(); out[tid] = tile[tid ^ 1]
  let e2Raw : IntervalFp := tids.map fun tid =>
    { reads := [loc 3 0 ((tid ^^^ 1) * 4)], writes := [loc 1 1 (tid * 4)], regions := [] }
  let c3 := barrierRedundantB e1Disjoint e2Raw

  -- Case 4 (ESSENTIAL WAR): x = tile[tid ^ 1]; barrier(); tile[tid] = y
  let e1War : IntervalFp := tids.map fun tid =>
    { reads := [loc 3 0 ((tid ^^^ 1) * 4)], writes := [], regions := [] }
  let e2War : IntervalFp := tids.map fun tid =>
    { reads := [], writes := [loc 3 0 (tid * 4)], regions := [] }
  let c4 := barrierRedundantB e1War e2War

  -- Case 5 (ESSENTIAL DYNAMIC REGION): thread 0 writes tile[0] in e1, thread 1 dynamically reads
  -- anywhere in allocation (3, 0) in e2 -> must NEVER be flagged redundant!
  let e1RegW : IntervalFp := #[
    { reads := [], writes := [loc 3 0 0], regions := [] },
    { reads := [], writes := [], regions := [] }
  ]
  let e2RegR : IntervalFp := #[
    { reads := [], writes := [], regions := [] },
    { reads := [], writes := [], regions := [(3, 0)] }
  ]
  let c5 := barrierRedundantB e1RegW e2RegR

  -- Case 5b (REDUNDANT DISJOINT DYNAMIC REGION): thread 0 writes alloc (3, 0), thread 1 reads
  -- dynamic region in different allocation (3, 1) -> disjoint!
  let e2RegOther : IntervalFp := #[
    { reads := [], writes := [], regions := [] },
    { reads := [], writes := [], regions := [(3, 1)] }
  ]
  let c5b := barrierRedundantB e1RegW e2RegOther

  -- Case 6 (ESSENTIAL WAW): thread 0 writes tile[0] in e1, thread 1 writes tile[0] in e2
  let e1Waw : IntervalFp := #[
    { reads := [], writes := [loc 3 0 0], regions := [] },
    { reads := [], writes := [], regions := [] }
  ]
  let e2Waw : IntervalFp := #[
    { reads := [], writes := [], regions := [] },
    { reads := [], writes := [loc 3 0 0], regions := [] }
  ]
  let c6 := barrierRedundantB e1Waw e2Waw

  -- Case 7 (MISMATCHED SIZES): fail closed -> false
  let c7 := barrierRedundantB e1Disjoint e1RegW

  -- Case 8 (READ-ONLY SHARING): both threads read tile[0], neither writes -> redundant!
  let e1Ro : IntervalFp := #[
    { reads := [loc 3 0 0], writes := [], regions := [] },
    { reads := [loc 3 0 0], writes := [], regions := [] }
  ]
  let e2Ro : IntervalFp := #[
    { reads := [loc 3 0 0], writes := [], regions := [] },
    { reads := [loc 3 0 0], writes := [], regions := [] }
  ]
  let c8 := barrierRedundantB e1Ro e2Ro

  IO.println s!"CASES:{c1},{c2},{c3},{c4},{c5},{c5b},{c6},{c7},{c8}"
"""
    out = _run_lean_stdin(snippet)
    assert "CASES:true,true,false,false,false,true,false,false,true" in out, out


@pytest.mark.lean
def test_symbolic_barrier_redundant_obls():
    """`barrierRedundantObls` delegates merged `TSum`s to `Prove.raceCheck`:
    - disjoint accesses produce 0 obligations (`.ok #[]`);
    - unconditional cross-barrier RAW fails closed (`.error`);
    - conditional cross-barrier overlap produces a non-overlap DAG obligation;
    - mismatched thread counts fail closed (`.error`).
    """
    snippet = """
import AIRLean.Prove.RedundantBarrier

open AIRLean.Sem.Group (Loc)
open AIRLean.Symb (Arg)
open AIRLean.Prove (Dag TSum dm)
open AIRLean.Prove.RedundantBarrier

def mkLoc (sp al off : Nat) : Loc := { space := sp, alloc := al, off := off }

def mkTSum (rs ws : List (Loc × Arg)) (regs : Array (Nat × Nat) := #[]) : TSum :=
  let rset := rs.foldl (fun (s : Std.HashSet Loc) (l, _) => s.insert l) {}
  let rcond := rs.foldl (fun (m : Std.HashMap Loc Arg) (l, g) => m.insert l g) {}
  let wset := ws.foldl (fun (s : Std.HashSet Loc) (l, _) => s.insert l) {}
  let wcond := ws.foldl (fun (m : Std.HashMap Loc Arg) (l, g) => m.insert l g) {}
  { endAt := .done
    th := default
    writes := #[]
    reads := rset
    wset := wset
    wcond := wcond
    rcond := rcond
    regions := regs
    obls := #[] }

#eval do
  let d0 : Dag := default

  -- 1. Disjoint per-thread accesses -> ok with 0 obligations
  let ts1Disj : Array TSum := #[
    mkTSum [(mkLoc 1 0 0, .imm 1)] [(mkLoc 3 0 0, .imm 1)],
    mkTSum [(mkLoc 1 0 4, .imm 1)] [(mkLoc 3 0 4, .imm 1)]
  ]
  let ts2Disj : Array TSum := #[
    mkTSum [(mkLoc 3 0 0, .imm 1)] [(mkLoc 1 1 0, .imm 1)],
    mkTSum [(mkLoc 3 0 4, .imm 1)] [(mkLoc 1 1 4, .imm 1)]
  ]
  let okDisj := match (barrierRedundantObls ts1Disj ts2Disj).run d0 with
    | .ok (obls, _) => obls.isEmpty
    | .error _ => false

  -- 2. Unconditional cross-barrier RAW (tid 0 writes tile[0], tid 1 reads tile[0]) -> error
  let ts2Raw : Array TSum := #[
    mkTSum [(mkLoc 3 0 4, .imm 1)] [(mkLoc 1 1 0, .imm 1)],
    mkTSum [(mkLoc 3 0 0, .imm 1)] [(mkLoc 1 1 4, .imm 1)]
  ]
  let errRaw := match (barrierRedundantObls ts1Disj ts2Raw).run d0 with
    | .ok _ => false
    | .error _ => true

  -- 3. Conditional cross-barrier conflict -> ok with >= 1 symbolic non-overlap obligation
  let condOk := match (do
      let b0 ← dm (·.inputByte (mkLoc 1 9 0))
      let b1 ← dm (·.inputByte (mkLoc 1 9 1))
      let g0 ← dm (·.eq 8 b0 (.imm 1))
      let g1 ← dm (·.eq 8 b1 (.imm 1))
      let t1 : Array TSum := #[
        mkTSum [] [(mkLoc 3 0 0, g0)],
        mkTSum [] []
      ]
      let t2 : Array TSum := #[
        mkTSum [] [],
        mkTSum [(mkLoc 3 0 0, g1)] []
      ]
      barrierRedundantObls t1 t2).run d0 with
    | .ok (obls, _) => obls.size == 1
    | .error _ => false

  -- 4. Mismatched thread count -> error (fail closed)
  let errMismatch := match (barrierRedundantObls ts1Disj #[ts2Disj[0]!]).run d0 with
    | .ok _ => false
    | .error _ => true

  IO.println s!"SYMB:{okDisj},{errRaw},{condOk},{errMismatch}"
"""
    out = _run_lean_stdin(snippet)
    assert "SYMB:true,true,true,true" in out, out


def test_perf_redundant_barrier_notes_schema_and_non_tiered(tmp_path: Path):
    """`perf.redundant_barrier_notes` emits valid non-tiered `perf-redundant-barrier` notes
    with no `"tier"` field, round-trips via `perf.write`/`perf.load`, and renders in `perf.section`."""
    sites = [
        {
            "line": 42,
            "proved": True,
            "pc": 17,
            "threads": 32,
            "interval": 1,
            "obligations": 0,
            "seq": 3,
            "pid": 1001,
            "coverage": "threadgroup 0, all inputs",
            "src": "kernel.metal:18",
            "tier": "CONFIRMED",  # must NEVER leak into non-tiered perf notes!
        },
        {
            "line": 68,
            "proved": False,
            "threads": 32,
            "reason": "symbolic guard unproved",
        },
    ]
    rows = perf.redundant_barrier_notes("tile_copy_kernel", sites)
    assert len(rows) == 2

    first, second = rows
    assert first["kind"] == "perf-redundant-barrier"
    assert first["kernel"] == "tile_copy_kernel"
    assert first["quantity"] == {
        "line": 42,
        "proved": True,
        "pc": 17,
        "threads": 32,
        "interval": 1,
        "obligations": 0,
    }
    assert first["seq"] == 3
    assert first["pid"] == 1001
    assert first["coverage"] == "threadgroup 0, all inputs"
    assert first["extra"] == {"src": "kernel.metal:18"}
    assert "RedundantBarrier" in first["method"]
    assert "tier" not in first
    assert "tier" not in first["quantity"]
    assert "tier" not in first["extra"]

    assert second["kind"] == "perf-redundant-barrier"
    assert second["kernel"] == "tile_copy_kernel"
    assert second["quantity"] == {"line": 68, "proved": False, "threads": 32}
    assert second["extra"] == {"reason": "symbolic guard unproved"}
    assert "tier" not in second

    # Empty input produces empty list
    assert perf.redundant_barrier_notes("tile_copy_kernel", []) == []

    # Round-trip through PerfNote -> write -> load -> section without any tier field
    note_objs = [
        perf.PerfNote(
            kind=r["kind"],
            kernel=r["kernel"],
            quantity=r["quantity"],
            method=r["method"],
            seq=r.get("seq"),
            pid=r.get("pid", 0),
            coverage=r.get("coverage", ""),
            extra=r.get("extra", {}),
        )
        for r in rows
    ]
    rec = tmp_path / "sample.rec"
    out_path = perf.write(rec, note_objs, [], {"gpu": "Apple M4"})
    head, loaded = perf.load(out_path)
    assert head["schema"] == "airlean-perf"
    assert len(loaded) == 2
    assert [n.kind for n in loaded] == ["perf-redundant-barrier", "perf-redundant-barrier"]
    assert [n.quantity["proved"] for n in loaded] == [True, False]
    assert all("tier" not in n.to_dict() for n in loaded)

    lines = perf.section(loaded, [])
    text = "\n".join(lines)
    assert "redundant barrier:" in text
    assert "AIR line 42 (kernel.metal:18) [proved]" in text
    assert "AIR line 68 [candidate]" in text
