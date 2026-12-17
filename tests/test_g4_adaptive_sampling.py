"""Regression tests for G4: honoring tg_extra_time adaptive sampling budget and
sampling 2D/3D edge midpoints and penultimate threadgroups."""
from __future__ import annotations

import pytest

from airlean import leanstageb, sampling
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.pipeline import ll_for_dispatch
from airlean.runopts import SemOptions

PENULT_SRC = r"""
#include <metal_stdlib>
using namespace metal;

kernel void penult_buggy(device int* out [[buffer(0)]],
                         uint3 tg [[threadgroup_position_in_grid]],
                         uint3 tpg [[threadgroups_per_grid]],
                         uint tid [[thread_index_in_threadgroup]]) {
  if (tid == 0 && tg.x == tpg.x - 2 && tg.y == tpg.y - 1) {
    out[100000] = 1;
  } else if (tid == 0) {
    out[tg.y * tpg.x + tg.x] = 0;
  }
}

kernel void penult_fixed(device int* out [[buffer(0)]],
                         uint3 tg [[threadgroup_position_in_grid]],
                         uint3 tpg [[threadgroups_per_grid]],
                         uint tid [[thread_index_in_threadgroup]]) {
  if (tid == 0 && tg.x == tpg.x - 2 && tg.y == tpg.y - 1) {
    out[tg.y * tpg.x + tg.x] = 1;
  } else if (tid == 0) {
    out[tg.y * tpg.x + tg.x] = 0;
  }
}
"""


def _grid_dispatch(kernel: str, grid: tuple[int, int, int], tpt: tuple[int, int, int] = (4, 1, 1)) -> Dispatch:
    return Dispatch(
        kernel=kernel, dispatch_kind="threads", grid=grid, threads_per_threadgroup=tpt,
        source=PENULT_SRC,
        buffers=[BufferBinding(index=0, length=4096, alloc_length=4096, data=bytes(4096), data_valid=True, buffer_id="0x1")],
    )


def test_shape_tgs_includes_penultimate_and_2d_3d_edges():
    opt = SemOptions(max_auto_threadgroups=64, tg_extra_time=0.0)

    # 2D grid: 20 x 10 threadgroups (200 > 64)
    d2 = _grid_dispatch("penult_fixed", (20 * 4, 10, 1), (4, 1, 1))
    head2, raster2, _ = sampling.tg_plan(d2, opt, 0, "auto")
    assert not raster2
    s2 = set(head2)
    assert (18, 0, 0) in s2 and (18, 9, 0) in s2       # penultimate X
    assert (0, 8, 0) in s2 and (19, 8, 0) in s2       # penultimate Y
    assert (18, 8, 0) in s2                            # diagonal penultimate
    assert (10, 0, 0) in s2 and (10, 9, 0) in s2       # 2D X-midpoint edges
    assert (0, 5, 0) in s2 and (19, 5, 0) in s2        # 2D Y-midpoint edges
    assert (10, 5, 0) in s2                            # 2D center

    # 3D grid: 10 x 8 x 6 threadgroups (480 > 64)
    d3 = _grid_dispatch("penult_fixed", (10 * 4, 8, 6), (4, 1, 1))
    head3, raster3, _ = sampling.tg_plan(d3, opt, 0, "auto")
    assert not raster3
    s3 = set(head3)
    assert (0, 0, 4) in s3 and (9, 7, 4) in s3         # penultimate Z
    assert (8, 6, 4) in s3                             # 3D diagonal penultimate
    assert (5, 4, 3) in s3                             # 3D center


@pytest.mark.toolchain
def test_penultimate_tg_buggy_fixed_pair():
    """Buggy/fixed pair triggering only on penultimate threadgroup (tpg.x - 2, tpg.y - 1)
    of a 2D sampled grid (> max_auto_threadgroups)."""
    d_bug = _grid_dispatch("penult_buggy", (30 * 4, 10, 1), (4, 1, 1))
    ll_bug, _ = ll_for_dispatch(d_bug, None)
    r_bug = leanstageb.run_dispatch(ll_bug, d_bug, tg_sample="auto",
                                    options=SemOptions(max_auto_threadgroups=64, tg_extra_time=0.0))
    assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in r_bug.findings)

    d_fix = _grid_dispatch("penult_fixed", (30 * 4, 10, 1), (4, 1, 1))
    ll_fix, _ = ll_for_dispatch(d_fix, None)
    r_fix = leanstageb.run_dispatch(ll_fix, d_fix, tg_sample="auto",
                                    options=SemOptions(max_auto_threadgroups=64, tg_extra_time=0.0))
    assert r_fix.findings == []


@pytest.mark.toolchain
def test_adaptive_tg_extra_time_runs_extra_tgs_and_respects_disable():
    d = _grid_dispatch("penult_fixed", (200 * 4, 1, 1), (4, 1, 1))
    ll, _ = ll_for_dispatch(d, None)

    r_off = leanstageb.run_dispatch(
        ll, d, tg_sample="auto",
        options=SemOptions(max_auto_threadgroups=32, random_threadgroups=4,
                           tg_extra_time=0.0, max_extra_threadgroups=40),
    )
    r_on = leanstageb.run_dispatch(
        ll, d, tg_sample="auto",
        options=SemOptions(max_auto_threadgroups=32, random_threadgroups=4,
                           tg_extra_time=5.0, max_extra_threadgroups=40),
    )
    assert len(r_on.threadgroups_run) > len(r_off.threadgroups_run)
    # With tg_extra_time active, fast launches can run past the old ceil(0.5 * core) limit
    assert len(r_on.threadgroups_run) - len(r_off.threadgroups_run) > len(r_off.threadgroups_run) // 2
    assert any("adaptive sampling:" in n for n in r_on.notes)
    assert not any("time limit reached" in n for n in r_on.notes)
