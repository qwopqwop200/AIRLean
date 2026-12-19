"""Tests for #30 (A6): targeted access-set runs for sampling-SUSPECT dispatch-race pairs."""
from __future__ import annotations

import struct

import numpy as np
import pytest
from test_hazard import TraceBuilder, _races

from airlean import hazard
from airlean.dispatch import DEFINITE, SUSPECT, BytesBinding
from airlean.hazard import access


def test_solve_target_tgs_1d_and_2d():
    # 1D positive stride: TG k touches [16*k, 16*(k+1))
    got = access._solve_target_tgs((2048, 1, 1), 0, 16, (16, 0, 0), [(20000, 20016)], exclude=set())
    assert (1250, 0, 0) in got
    assert len(got) <= 5  # 1250 +/- 1 margin

    # Already-run TGs are excluded
    got2 = access._solve_target_tgs((2048, 1, 1), 0, 16, (16, 0, 0), [(20000, 20016)], exclude={(1250, 0, 0)})
    assert (1250, 0, 0) not in got2

    # Disjoint target before start of buffer -> empty
    got3 = access._solve_target_tgs((2048, 1, 1), 1024, 1040, (16, 0, 0), [(0, 16)], exclude=set())
    assert got3 == []

    # 2D tile grid (1024 x 1024): sx=64, sy=65536
    target = 100 * 65536 + 50 * 64
    got2d = access._solve_target_tgs((1024, 1024, 1), 0, 64, (64, 65536, 0),
                                     [(target, target + 64)], exclude=set())
    assert (50, 100, 0) in got2d
    assert len(got2d) <= 16


def test_merge_access_preserves_soundness():
    a = access.Access(
        reads={"X": np.array([1, 0, 1], np.uint8)},
        writes={"X": np.array([0, 1], np.uint8)},
        complete=False,
        tgs=(2, 100),
        tgs_run={(0, 0, 0), (1, 0, 0)},
    )
    b = access.Access(
        reads={"X": np.array([0, 2, 0, 1], np.uint8)},
        writes={},
        complete=False,
        tgs=(1, 100),
        tgs_run={(50, 0, 0)},
    )
    m = access._merge_access(a, b, 100)
    assert not m.complete
    assert m.final == {}
    assert m.tgs == (3, 100)
    assert list(m.reads["X"]) == [1, 2, 1, 1]  # tainted 2 wins over 1
    assert list(m.writes["X"]) == [0, 1]


_TARGET_SRC = """#include <metal_stdlib>
using namespace metal;
kernel void write_one(device uint* x [[buffer(0)]], constant uint& off [[buffer(1)]],
                      uint i [[thread_position_in_grid]]) {
    x[off + i] = i + 42u;
}
kernel void read_many(device const uint* x [[buffer(0)]], device uint* y [[buffer(1)]],
                      constant uint& off [[buffer(2)]], uint i [[thread_position_in_grid]]) {
    y[i] = x[off + i];
}
"""


def _build_pair(tmp_path, *, order: str, write_off: int, read_off: int, read_tgs: int):
    n_elems = 16384
    n_bytes = n_elems * 4
    tb = TraceBuilder(tmp_path)
    tb.buffer("X", length=n_bytes)
    tb.buffer("Y", length=n_bytes)
    tb.e(ev="cb", cb=1, q=100, unretained=1)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=True)

    def add_writer():
        d = tb.dispatch(10, 1, "write_one", ["X"])
        d.grid, d.threads_per_threadgroup = (1, 1, 1), (4, 1, 1)
        d.buffers[0].length = d.buffers[0].alloc_length = n_bytes
        d.buffers[0].data, d.buffers[0].data_valid = bytes(n_bytes), True
        d.bytes_args = [BytesBinding(index=1, data=struct.pack("<I", write_off))]
        d.source = _TARGET_SRC

    def add_reader():
        d = tb.dispatch(10, 1, "read_many", ["X", "Y"])
        d.grid, d.threads_per_threadgroup = (read_tgs, 1, 1), (4, 1, 1)
        for b in d.buffers:
            b.length = b.alloc_length = n_bytes
            b.data, b.data_valid = bytes(n_bytes), True
        d.bytes_args = [BytesBinding(index=2, data=struct.pack("<I", read_off))]
        d.source = _TARGET_SRC

    if order == "RAW":
        add_writer()
        add_reader()
    else:
        add_reader()
        add_writer()
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1)
    return tb.write()


@pytest.mark.toolchain
def test_targeted_access_promotes_sampling_suspect_raw_to_definite(tmp_path, monkeypatch):
    """A 2048-TG reader sampled at 64 TGs misses TG 1250 where a 1-TG writer wrote: without
    targeting the pair is SUSPECT; with targeted access-set refinement it becomes DEFINITE."""
    monkeypatch.setattr(hazard.access, "ACCESS_MAX_THREADGROUPS", 64)
    rec = _build_pair(tmp_path, order="RAW", write_off=5000, read_off=0, read_tgs=2048)

    # First confirm it would be SUSPECT without targeted refinement
    with monkeypatch.context() as mc:
        mc.setattr(hazard.races, "refine_for_pair", lambda da, db, aa, ab, bid, **kw: (aa, ab))
        rs_untargeted = _races(hazard.check_recording(rec, sem=True, gpu=False))
    assert [x.tier for x in rs_untargeted] == [SUSPECT]
    assert "threadgroups ran" in rs_untargeted[0].message

    # With targeted refinement: pinpoints TG 1250 and Lean promotes to DEFINITE (RAW)
    rs = _races(hazard.check_recording(rec, sem=True, gpu=False))
    assert [x.tier for x in rs] == [DEFINITE]
    assert rs[0].details["directions"] == ["RAW"]


@pytest.mark.toolchain
def test_targeted_access_promotes_sampling_suspect_war_to_definite(tmp_path, monkeypatch):
    """Symmetric WAR case: sampled 2048-TG reader before 1-TG writer promotes to DEFINITE (WAR)."""
    monkeypatch.setattr(hazard.access, "ACCESS_MAX_THREADGROUPS", 64)
    rec = _build_pair(tmp_path, order="WAR", write_off=5000, read_off=0, read_tgs=2048)
    rs = _races(hazard.check_recording(rec, sem=True, gpu=False))
    assert [x.tier for x in rs] == [DEFINITE]
    assert rs[0].details["directions"] == ["WAR"]


@pytest.mark.toolchain
def test_incomplete_disjoint_access_set_stays_suspect_and_complete_resolves(tmp_path, monkeypatch):
    """Incomplete disjoint access sets stay SUSPECT even after targeting finds no candidate TGs;
    once every threadgroup runs (within ACCESS_MAX_THREADGROUPS), the disjoint pair resolves."""
    rec = _build_pair(tmp_path, order="RAW", write_off=0, read_off=16, read_tgs=256)

    # Sampled (cap=64 < 256): disjoint, incomplete -> MUST stay SUSPECT
    with monkeypatch.context() as mc:
        mc.setattr(hazard.access, "ACCESS_MAX_THREADGROUPS", 64)
        rs_inc = _races(hazard.check_recording(rec, sem=True, gpu=False))
    assert [x.tier for x in rs_inc] == [SUSPECT]
    assert "threadgroups ran" in rs_inc[0].message

    # Complete (default cap=65536 >= 256, streamed via raster_rest): disjoint -> resolved (clean)
    rs_full = _races(hazard.check_recording(rec, sem=True, gpu=False))
    assert rs_full == []
