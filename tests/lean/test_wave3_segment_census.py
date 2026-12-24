"""Wave 3B regression tests for:
- Symbolic address disjointness algebra in `Prove/SegmentCensus.lean`
  (`BoundedPtr`, `AffineDomain`, `hullDisjointB`, `gcdDisjointB`, `censusDisjointB`,
  `TensorPropertyFact`, `slotsSeparatedB`, `digitsSeparatedB`),
- `property` declarations and validation in `Prove/Spec.lean` (`BufProp`, `Spec.parse`).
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


def test_bounded_ptr_disjoint():
    """`boundedPtrDisjointB` separates distinct allocations, adjacent/gapped sub-allocations,
    and empty extents, while failing closed on overlapping or nested regions."""
    snippet = """
import AIRLean.Prove.SegmentCensus

open AIRLean.Prove.SegmentCensus

#eval do
  let p0 : BoundedPtr := { alloc := 0, base := 0, extent := 16 }
  let p1 : BoundedPtr := { alloc := 0, base := 16, extent := 16 }
  let pGap : BoundedPtr := { alloc := 0, base := 24, extent := 16 }
  let pOther : BoundedPtr := { alloc := 1, base := 0, extent := 16 }
  let pEmpty : BoundedPtr := { alloc := 0, base := 8, extent := 0 }
  let pOverlap : BoundedPtr := { alloc := 0, base := 15, extent := 16 }
  let pNested : BoundedPtr := { alloc := 0, base := 4, extent := 4 }

  let okPos :=
    boundedPtrDisjointB p0 p1 &&
    boundedPtrDisjointB p1 p0 &&
    boundedPtrDisjointB p0 pGap &&
    boundedPtrDisjointB p0 pOther &&
    boundedPtrDisjointB p0 pEmpty &&
    boundedPtrDisjointB pEmpty p0

  let okNeg :=
    !boundedPtrDisjointB p0 pOverlap &&
    !boundedPtrDisjointB pOverlap p0 &&
    !boundedPtrDisjointB p0 pNested &&
    !boundedPtrDisjointB p0 p0

  IO.println s!"RESULT:{okPos},{okNeg}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true" in out, out


def test_hull_gcd_and_census_disjointness():
    """`hullDisjointB` separates whole byte hulls; `gcdDisjointB` separates strided
    interleavings (`2*i` vs `2*j+1`, `8*i` vs `8*j+4`, wraparound modular arcs) and rejects
    overlapping residues (`8*i` vs `8*j+2` with 4B elements); `censusDisjointB` combines both."""
    snippet = """
import AIRLean.Prove.SegmentCensus

open AIRLean.Prove.SegmentCensus

#eval do
  -- Hull-separated domains (same alloc, non-overlapping byte hulls)
  let lo : AffineDomain := { alloc := 0, base := 0, stride := 4, count := 8, elemBytes := 4 }
  let hi : AffineDomain := { alloc := 0, base := 32, stride := 4, count := 8, elemBytes := 4 }
  let diffAlloc : AffineDomain := { alloc := 1, base := 0, stride := 4, count := 8, elemBytes := 4 }
  let emptyDom : AffineDomain := { alloc := 0, base := 4, stride := 4, count := 0, elemBytes := 4 }

  -- Interleaved lanes: even/odd 1B (`2*i` vs `2*j + 1`)
  let even1 : AffineDomain := { alloc := 0, base := 0, stride := 2, count := 64, elemBytes := 1 }
  let odd1 : AffineDomain := { alloc := 0, base := 1, stride := 2, count := 64, elemBytes := 1 }

  -- Bank-interleaved 4B writes: `8*i` vs `8*j + 4` (disjoint) vs `8*j + 2` (overlapping)
  let bank0 : AffineDomain := { alloc := 0, base := 0, stride := 8, count := 32, elemBytes := 4 }
  let bank4 : AffineDomain := { alloc := 0, base := 4, stride := 8, count := 32, elemBytes := 4 }
  let bank2 : AffineDomain := { alloc := 0, base := 2, stride := 8, count := 32, elemBytes := 4 }

  -- Wraparound modular arcs modulo g = 8: {6,7,0,1} vs {2,3,4,5} (disjoint) and {1,2,3,4} (overlap)
  let wrapA : AffineDomain := { alloc := 0, base := 6, stride := 8, count := 16, elemBytes := 4 }
  let wrapB : AffineDomain := { alloc := 0, base := 2, stride := 8, count := 16, elemBytes := 4 }
  let wrapBad : AffineDomain := { alloc := 0, base := 1, stride := 8, count := 16, elemBytes := 4 }

  -- Mixed strides: gcd(12, 8) = 4
  let s12a : AffineDomain := { alloc := 0, base := 0, stride := 12, count := 10, elemBytes := 2 }
  let s8b : AffineDomain := { alloc := 0, base := 2, stride := 8, count := 10, elemBytes := 2 }
  let s12wide : AffineDomain := { alloc := 0, base := 0, stride := 12, count := 10, elemBytes := 3 }

  -- Zero-stride single-element accesses
  let z0 : AffineDomain := { alloc := 0, base := 0, stride := 0, count := 1, elemBytes := 4 }
  let z4 : AffineDomain := { alloc := 0, base := 4, stride := 0, count := 1, elemBytes := 4 }
  let z2 : AffineDomain := { alloc := 0, base := 2, stride := 0, count := 1, elemBytes := 4 }

  let hullOk :=
    hullDisjointB lo hi &&
    hullDisjointB hi lo &&
    hullDisjointB lo diffAlloc &&
    hullDisjointB lo emptyDom &&
    !hullDisjointB bank0 bank4 &&
    hullDisjointB z0 z4 &&
    !hullDisjointB z0 z2

  let gcdOk :=
    gcdDisjointB even1 odd1 &&
    gcdDisjointB odd1 even1 &&
    gcdDisjointB bank0 bank4 &&
    gcdDisjointB bank4 bank0 &&
    !gcdDisjointB bank0 bank2 &&
    !gcdDisjointB bank2 bank0 &&
    gcdDisjointB wrapA wrapB &&
    gcdDisjointB wrapB wrapA &&
    !gcdDisjointB wrapA wrapBad &&
    gcdDisjointB s12a s8b &&
    !gcdDisjointB s12wide s8b &&
    !gcdDisjointB lo diffAlloc &&
    !gcdDisjointB z0 z4

  let censusOk :=
    censusDisjointB lo hi &&
    censusDisjointB lo diffAlloc &&
    censusDisjointB bank0 bank4 &&
    !censusDisjointB bank0 bank2 &&
    censusDisjointB z0 z4 &&
    !censusDisjointB z0 z2

  IO.println s!"RESULT:{hullOk},{gcdOk},{censusOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true" in out, out


def test_slots_separated_injective_and_within_rows():
    """`slotsSeparatedB` proves disjointness for global `injective` and same-row prefix
    entries under `injectiveWithinRows`, while rejecting same index, out-of-prefix entries,
    cross-row pairs, overlapping strides, and plain `bounds` facts."""
    snippet = """
import AIRLean.Prove.SegmentCensus

open AIRLean.Prove.SegmentCensus

#eval do
  let fInj : TensorPropertyFact := .injective 0
  let fRow : TensorPropertyFact := .injectiveWithinRows 0 8 4
  let fRowZero : TensorPropertyFact := .injectiveWithinRows 0 0 4
  let fBnd : TensorPropertyFact := .bounds 0 0 100
  let fPaged : TensorPropertyFact := .twoDigits 0 16 4 64

  let injOk :=
    slotsSeparatedB fInj 4 4 0 1 &&
    slotsSeparatedB fInj 16 4 7 3 &&
    !slotsSeparatedB fInj 4 4 5 5 &&
    !slotsSeparatedB fInj 4 8 0 1

  let rowOk :=
    -- Row 0, prefix entries 0 and 3 (< 4)
    slotsSeparatedB fRow 4 4 0 3 &&
    -- Row 2 (indices 16..23), prefix entries 16 (col 0) and 19 (col 3)
    slotsSeparatedB fRow 8 4 16 19 &&
    -- Out-of-prefix entry (col 4 >= 4) must fail closed
    !slotsSeparatedB fRow 4 4 0 4 &&
    !slotsSeparatedB fRow 4 4 16 20 &&
    -- Different rows (row 0 col 1 vs row 1 col 1) must fail closed
    !slotsSeparatedB fRow 4 4 1 9 &&
    !slotsSeparatedB fRow 4 4 0 8 &&
    -- Same index and degenerate rowElems = 0 must fail closed
    !slotsSeparatedB fRow 4 4 2 2 &&
    !slotsSeparatedB fRowZero 4 4 0 1

  let otherOk :=
    !slotsSeparatedB fBnd 4 4 0 1 &&
    slotsSeparatedB fPaged 64 64 0 1 &&
    !slotsSeparatedB fPaged 64 64 2 2

  IO.println s!"RESULT:{injOk},{rowOk},{otherOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true" in out, out


def test_digits_separated_paged_kv_cache():
    """`digitsSeparatedB` discharges mixed-radix `TwoDigits` paged KV-cache separation across
    distinct pages or distinct slots and fails closed on equal coordinates, out-of-range slots,
    or overlapping page strides."""
    snippet = """
import AIRLean.Prove.SegmentCensus

open AIRLean.Prove.SegmentCensus

#eval do
  -- 16 slots/page * 32 bytes/elem = 512 bytes <= pageStride 512
  let okPos :=
    digitsSeparatedB 16 32 512 3 7 9 7 &&
    digitsSeparatedB 16 32 512 3 7 3 8 &&
    digitsSeparatedB 16 32 1024 0 15 1 0

  let okNeg :=
    -- Identical (page, slot)
    !digitsSeparatedB 16 32 512 3 7 3 7 &&
    -- Slot out of range (>= slotsPerPage)
    !digitsSeparatedB 16 32 512 0 16 1 0 &&
    !digitsSeparatedB 16 32 512 0 0 1 16 &&
    -- Overlapping pageStride (500 < 16 * 32 = 512)
    !digitsSeparatedB 16 32 500 0 15 1 0

  IO.println s!"RESULT:{okPos},{okNeg}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true" in out, out


def test_spec_parse_property_declarations():
    """`Spec.parse` parses all four `property` forms (`injective`, `range`,
    `injective_within_rows`, `paged_digits`), preserves backwards compatibility when omitted,
    and rejects malformed or ill-formed `property` declarations without silently ignoring them."""
    snippet = """
import AIRLean.Prove.Spec

open AIRLean.Prove

#eval do
  let validText := String.intercalate "\\n" [
    "kernel kv_scatter",
    "grid 64",
    "threadgroup 32",
    "buffer 0 idx u32[64]",
    "buffer 1 pages u32[16]",
    "buffer 2 out f32[1024]",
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

  let validOk := match Spec.parse validText with
    | .ok sp => sp.properties == expected
    | .error _ => false

  let compatOk := match Spec.parse "kernel noop\\ngrid 1\\n" with
    | .ok sp => sp.properties.isEmpty
    | .error _ => false

  let badLines : List String := [
    "property",
    "property idx",
    "property 123 injective",
    "property idx injective extra",
    "property idx unknown_prop",
    "property idx range 10 5",
    "property idx range -1 5",
    "property idx range 0",
    "property idx range 0 5 9",
    "property idx injective_within_rows 0 0",
    "property idx injective_within_rows 8 0",
    "property idx injective_within_rows 4 5",
    "property pages paged_digits 0 4 64",
    "property pages paged_digits 16 0 64",
    "property pages paged_digits 16 8 64",
    "property pages paged_digits 16 32 512 extra"
  ]

  let allBadRejected := badLines.all fun line =>
    let txt := s!"kernel k\\n{line}\\n"
    match Spec.parse txt with
    | .error _ => true
    | .ok _ => false

  IO.println s!"RESULT:{validOk},{compatOk},{allBadRejected}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true" in out, out
