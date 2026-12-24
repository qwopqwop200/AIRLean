"""Wave 3A regression tests for:
- Cross-TG parametric affine footprint lifting (`AIRLean.Prove.UnitLifting`),
- Analytical affine cross-TG overlap candidate finder for >4,096 TG launches
  (`airlean.engine.sampling.affine_overlap_pairs` & `augment_with_affine_overlaps`).
"""
from __future__ import annotations

import subprocess
from pathlib import Path
from types import SimpleNamespace

import pytest
from conftest import lean_bin

from airlean.engine import sampling
from airlean.engine.runopts import SemOptions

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
def test_unit_lifting_disjoint_and_overlap_eval():
    """`unitDisjointB` decides O(1)-per-pair cross-TG disjointness for N = 100,000 tiled GEMM /
    elementwise kernels, same-alloc multi-field strided tiles, and hull-disjoint distinct strides,
    while rejecting overlapping halos (`span > stride`), adjacent same-stride collisions, and
    writes overlapping `roShared`."""
    snippet = """
import AIRLean.Prove.UnitLifting

open AIRLean.Prove.UnitLifting

#eval do
  -- 1. Tiled GEMM / elementwise on N = 100,000: reads A tile + shared weights B, writes C tile
  let gemmFp : UnitFootprint := {
    reads    := #[{ alloc := 1, base := 0, span := 1024, stride := 1024 }],
    writes   := #[{ alloc := 3, base := 0, span := 1024, stride := 1024 }],
    roShared := #[(2, 0, 1048576)]
  }
  let gemmOk := unitDisjointB gemmFp 100000

  -- 2. Same-alloc two-field strided tile (write [0..16), read [32..48), stride 64)
  let twoFieldFp : UnitFootprint := {
    reads  := #[{ alloc := 1, base := 32, span := 16, stride := 64 }],
    writes := #[{ alloc := 1, base := 0,  span := 16, stride := 64 }]
  }
  let twoFieldOk := unitDisjointB twoFieldFp 100000

  -- 3. Same-alloc distinct strides with disjoint whole-grid hulls (N = 1000)
  --    writes hull: [0, 4*999 + 4) = [0, 4000); reads hull: [4096, ...)
  let hullFp : UnitFootprint := {
    reads  := #[{ alloc := 1, base := 4096, span := 8, stride := 8 }],
    writes := #[{ alloc := 1, base := 0,    span := 4, stride := 4 }]
  }
  let hullOk := unitDisjointB hullFp 1000

  -- 4. Overlapping halo (span = 68 > stride = 64) must be rejected
  let haloFp : UnitFootprint := {
    reads  := #[{ alloc := 1, base := 0, span := 68, stride := 64 }],
    writes := #[{ alloc := 1, base := 0, span := 64, stride := 64 }]
  }
  let haloReject := !unitDisjointB haloFp 100000 && !intervalsDisjointB
    { alloc := 1, base := 0, span := 68, stride := 64 }
    { alloc := 1, base := 0, span := 68, stride := 64 } 100000

  -- 5. Adjacent same-stride collision: w at g1=1 hits [16, 20), r at g2=0 hits [16, 20)
  let adjReject := !intervalsDisjointB
    { alloc := 1, base := 0,  span := 4, stride := 16 }
    { alloc := 1, base := 16, span := 4, stride := 16 } 10

  -- 6. Write overlapping roShared on same alloc must be rejected
  let roConflictFp : UnitFootprint := {
    writes   := #[{ alloc := 2, base := 0, span := 64, stride := 64 }],
    roShared := #[(2, 500, 1000)]
  }
  let roConflictReject := !unitDisjointB roConflictFp 100

  -- 7. Write disjoint from roShared on same alloc via hull ([100, ...) vs [0, 100))
  let roDisjointFp : UnitFootprint := {
    writes   := #[{ alloc := 2, base := 100, span := 64, stride := 64 }],
    roShared := #[(2, 0, 100)]
  }
  let roDisjointOk := unitDisjointB roDisjointFp 100000

  -- 8. Edge cases: empty span, N <= 1, distinct allocs
  let edgeOk :=
    intervalsDisjointB
      { alloc := 1, base := 0, span := 0, stride := 0 }
      { alloc := 1, base := 0, span := 64, stride := 0 } 100 &&
    intervalsDisjointB
      { alloc := 1, base := 0, span := 64, stride := 0 }
      { alloc := 1, base := 0, span := 64, stride := 0 } 1 &&
    intervalsDisjointB
      { alloc := 1, base := 0, span := 64, stride := 0 }
      { alloc := 2, base := 0, span := 64, stride := 0 } 100000

  IO.println s!"RESULT:{gemmOk},{twoFieldOk},{hullOk},{haloReject},{adjReject},{roConflictReject},{roDisjointOk},{edgeOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true,true,true,true,true,true" in out, out


@pytest.mark.lean
def test_unit_lifting_theorems_and_grid_indep():
    """Verify `intervalsDisjointB_sound`, `unitDisjointB_sound`, and `unitDisjoint_implies_gridIndep`
    instantiate cleanly on a concrete 100,000-TG `AIRLean.Grid.Grid`."""
    snippet = """
import AIRLean.Prove.UnitLifting

open AIRLean.Prove.UnitLifting AIRLean.Grid

def demoFp : UnitFootprint := {
  reads    := #[{ alloc := 0, base := 0, span := 64, stride := 64 }],
  writes   := #[{ alloc := 1, base := 0, span := 64, stride := 64 }],
  roShared := #[(2, 0, 4096)]
}

theorem demoFp_disjoint : unitDisjointB demoFp 100000 = true := by decide

theorem demo_grid_indep (Gd : Grid Nat Unit (Nat × Nat) UInt8)
    (L0 : Nat → Unit) (D0 : (Nat × Nat) → UInt8)
    (htgs : ∀ g ∈ Gd.tgs, g < 100000)
    (hR : ∀ g < 100000, ∀ a, Reads Gd L0 D0 g a → demoFp.readsAt g a.1 a.2)
    (hW : ∀ g < 100000, ∀ a, Writes Gd L0 D0 g a → demoFp.writesAt g a.1 a.2) :
    Indep Gd L0 D0 :=
  unitDisjoint_implies_gridIndep Gd L0 D0 Prod.fst Prod.snd demoFp 100000 htgs hR hW demoFp_disjoint

#eval IO.println "THEOREM_OK"
"""
    out = _run_lean_stdin(snippet)
    assert "THEOREM_OK" in out, out


def _lin_idx(tg: tuple[int, int, int], grid: tuple[int, int, int]) -> int:
    X, Y, _Z = grid
    return tg[0] + X * (tg[1] + Y * tg[2])


def test_affine_overlap_pairs_large_grid_and_disjoint():
    """On a >4,096 grid `(8192, 1, 1)`, disjoint strides return `[]`, while overlapping strides
    deterministically yield valid colliding pairs including high-index TGs past 4,095."""
    grid = (8192, 1, 1)

    # Disjoint intervals must produce no candidate pairs
    assert sampling.affine_overlap_pairs(grid, stride_bytes=128, span_bytes=128) == []
    assert sampling.affine_overlap_pairs(grid, stride_bytes=128, span_bytes=64) == []
    assert sampling.affine_overlap_pairs(grid, stride_bytes=64, span_bytes=0) == []
    assert sampling.affine_overlap_pairs(grid, stride_bytes=-4, span_bytes=16) == []
    assert sampling.affine_overlap_pairs((1, 1, 1), stride_bytes=4, span_bytes=8) == []
    assert sampling.affine_overlap_pairs((0, 8, 1), stride_bytes=4, span_bytes=8) == []
    assert sampling.affine_overlap_pairs(grid, stride_bytes=64, span_bytes=128, max_pairs=0) == []

    # Adjacent overlap (span > stride, max_delta = 1)
    pairs = sampling.affine_overlap_pairs(grid, stride_bytes=64, span_bytes=128, max_pairs=8)
    assert pairs == sampling.affine_overlap_pairs(grid, stride_bytes=64, span_bytes=128, max_pairs=8)
    assert 4 <= len(pairs) <= 8
    assert len(set(pairs)) == len(pairs)
    for a, b in pairs:
        ga, gb = _lin_idx(a, grid), _lin_idx(b, grid)
        assert 0 <= ga < gb < 8192
        assert (gb - ga) * 64 < 128
    # Must include high-index pairs straddling / past 4,095
    assert any(_lin_idx(b, grid) >= 4096 for _, b in pairs), pairs
    assert ((4095, 0, 0), (4096, 0, 0)) in pairs
    assert ((8190, 0, 0), (8191, 0, 0)) in pairs

    # Wider strided overlap (max_delta = 3): includes distance-3 high-index collisions
    wide = sampling.affine_overlap_pairs(grid, stride_bytes=64, span_bytes=256, max_pairs=8)
    assert len(wide) == 8
    assert any(_lin_idx(b, grid) - _lin_idx(a, grid) == 3 and _lin_idx(a, grid) >= 4096 for a, b in wide), wide
    for a, b in wide:
        assert (_lin_idx(b, grid) - _lin_idx(a, grid)) * 64 < 256

    # Zero-stride broadcast collision: every pair collides, including (0, N-1) and high-index pairs
    bcast = sampling.affine_overlap_pairs(grid, stride_bytes=0, span_bytes=16, max_pairs=8)
    assert len(bcast) == 8
    assert any(_lin_idx(b, grid) >= 4096 for _, b in bcast)


def test_affine_overlap_pairs_2d_3d_wrap_boundaries():
    """2D and 3D grids >4,096 include row-wrap and plane-wrap colliding TG pairs."""
    grid2 = (64, 128, 1)  # N = 8192
    pairs2 = sampling.affine_overlap_pairs(grid2, stride_bytes=32, span_bytes=64, max_pairs=10)
    assert len(pairs2) == 10
    for a, b in pairs2:
        assert all(0 <= a[k] < grid2[k] and 0 <= b[k] < grid2[k] for k in range(3))
        ga, gb = _lin_idx(a, grid2), _lin_idx(b, grid2)
        assert 0 <= ga < gb < 8192 and (gb - ga) * 32 < 64
    # Row-wrap pair from end of row 0 to start of row 1, and high-index tail row wrap
    assert ((63, 0, 0), (0, 1, 0)) in pairs2
    assert ((63, 126, 0), (0, 127, 0)) in pairs2

    grid3 = (32, 32, 8)  # N = 8192
    pairs3 = sampling.affine_overlap_pairs(grid3, stride_bytes=16, span_bytes=32, max_pairs=12)
    assert len(pairs3) == 12
    assert any(a[2] != b[2] for a, b in pairs3), pairs3
    assert any(_lin_idx(b, grid3) >= 4096 for _, b in pairs3), pairs3


def test_augment_with_affine_overlaps_respects_cap_and_preserves_defaults():
    """`augment_with_affine_overlaps` leaves `tgs` untouched when no overlap hints are passed or
    all strides are disjoint, injects complete post-4,095 colliding pairs when `strides` overlap,
    and never exceeds `limit`."""
    grid = (8192, 1, 1)
    saturated = [(i, 0, 0) for i in range(4096)]

    # No hints or disjoint hints -> 100% unchanged
    assert sampling.augment_with_affine_overlaps(saturated, grid) == saturated
    assert sampling.augment_with_affine_overlaps(saturated, grid, strides=[(128, 128), (64, 32)]) == saturated

    # Overlapping stride on already-saturated 4,096-TG sample: injects post-4,095 pairs within cap
    aug = sampling.augment_with_affine_overlaps(saturated, grid, strides=[(64, 128)], limit=4096)
    assert len(aug) == 4096
    assert len(set(aug)) == 4096
    assert aug[0] == (0, 0, 0)
    assert (4095, 0, 0) in aug and (4096, 0, 0) in aug
    assert (8190, 0, 0) in aug and (8191, 0, 0) in aug
    # Deterministic
    assert aug == sampling.augment_with_affine_overlaps(saturated, grid, strides=[(64, 128)], limit=4096)

    # Tight cap: only complete pairs are injected, never exceeding `limit`
    tiny = sampling.augment_with_affine_overlaps(
        [(10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0)],
        grid,
        strides=[(64, 128)],
        limit=4,
    )
    assert len(tiny) == 4
    assert (0, 0, 0) in tiny and (1, 0, 0) in tiny
    assert (8190, 0, 0) in tiny and (8191, 0, 0) in tiny

    # `tg_plan` / `tg_list` backward compatibility & optional overlap_strides hook
    fake_d = SimpleNamespace(
        threadgroups_per_grid=lambda: (8192, 1, 1),
        threads_per_threadgroup=(64, 1, 1),
        threads_per_grid=lambda: (8192 * 64, 1, 1),
    )
    opt = SemOptions()
    base_plan, base_rest, _ = sampling.tg_plan(fake_d, opt, 0, "auto")
    disj_plan, disj_rest, _ = sampling.tg_plan(fake_d, opt, 0, "auto", overlap_strides=[(128, 64)])
    assert base_plan == disj_plan and base_rest == disj_rest

    ov_plan, ov_rest, _ = sampling.tg_plan(fake_d, opt, 0, "auto", overlap_strides=[(64, 128)])
    assert ov_rest is False
    assert len(ov_plan) <= sampling.MAX_STAGEB_THREADGROUPS
    assert (4095, 0, 0) in ov_plan and (4096, 0, 0) in ov_plan
    assert (8190, 0, 0) in ov_plan and (8191, 0, 0) in ov_plan

    # On tg_sample="all" with >4096 TGs, overlap_strides places colliding post-4095 TGs in head
    all_head, all_rest, _ = sampling.tg_plan(fake_d, opt, 0, "all", overlap_strides=[(64, 128)])
    assert all_rest is True
    assert (4095, 0, 0) in all_head and (4096, 0, 0) in all_head
    assert (8190, 0, 0) in all_head and (8191, 0, 0) in all_head
