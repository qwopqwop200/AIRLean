"""Inter-dispatch NaN tracing through recorded blit copies, disjoint sub-allocated pool
buffer offsets, and multi-hop compute + blit propagation lineage."""
from __future__ import annotations

import json
import struct

import pytest

from airlean.checks.nan import dispatch_origin, report_lines
from airlean.dispatch import BufferBinding, Dispatch

pytestmark = pytest.mark.toolchain

SRC = """#include <metal_stdlib>
using namespace metal;
kernel void scale(device float* out [[buffer(0)]], const device float* in [[buffer(1)]],
                  uint i [[thread_position_in_grid]]) {
    out[i] = in[i] * 2.0f;
}
kernel void take_log(device float* out [[buffer(0)]], const device float* in [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    out[i] = log(in[i]);
}
"""
NAN = float("nan")


def _f32(*xs):
    return struct.pack(f"<{len(xs)}f", *xs)


def _launch(seq, kernel, out_id, out_data, in_id, in_data, *,
            out_off=0, in_off=0, cb=1, in_exact=True):
    return Dispatch(
        kernel=kernel, library_kind="source", source=SRC, dispatch_kind="threads",
        grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1), seq=seq, pid=1, command_buffer=cb,
        buffers=[
            BufferBinding(0, 16, offset=out_off, buffer_id=out_id, data=out_data, data_valid=True),
            BufferBinding(1, 16, offset=in_off, buffer_id=in_id, data=in_data, data_valid=in_exact),
        ],
    )


def _write_rec(tmp_path, name, dispatches, events=None):
    rec = tmp_path / f"{name}.jsonl"
    rec.write_text("".join(d.to_json() + "\n" for d in dispatches))
    if events is not None:
        ev_path = tmp_path / f"{name}.jsonl.events.jsonl"
        ev_path.write_text("".join(json.dumps(e) + "\n" for e in events))
    return rec


def test_blit_copy_bridges_origin_output_to_consumer(tmp_path):
    """seq 0 writes B[0..16), a blit copies B[0..16) -> C[64..80), and seq 1 reads C[64..80)."""
    z = _f32(0, 0, 0, 0)
    ds = [
        _launch(0, "take_log", "B", z, "A", _f32(-4, 2, 3, 4), cb=1),
        _launch(1, "scale", "D", z, "C", _f32(NAN, 0.693, 1.098, 1.386), in_off=64, cb=2),
    ]
    evs = [
        {"n": 0, "pid": 1, "epoch": 0, "ev": "dispatch", "seq": 0, "cb": 1},
        {"n": 1, "pid": 1, "epoch": 0, "ev": "blit", "op": "copy", "cb": 1,
         "src": ["B", 10], "src_off": 0, "dst": ["C", 11], "dst_off": 64, "size": 16},
        {"n": 2, "pid": 1, "epoch": 0, "ev": "dispatch", "seq": 1, "cb": 2},
    ]
    rec = _write_rec(tmp_path, "blit_copy", ds, evs)
    (ent,) = dispatch_origin(rec)
    assert ent["origin"] is not None
    assert (ent["origin"]["d"].seq, ent["origin"]["d"].kernel) == (0, "take_log")
    assert ent["origin"]["outputs"] == [[0, "float", 1, 0, "blit copy to C+64 -> input of seq 1"]]


def test_blit_fill_prevents_false_origin_attribution(tmp_path):
    """A blit fill overwriting B[0..16) kills seq 0's output alias so seq 1's NaN is not blamed on seq 0."""
    z = _f32(0, 0, 0, 0)
    ds = [
        _launch(0, "scale", "B", z, "A", _f32(1, 2, 3, 4), cb=1),
        _launch(1, "scale", "C", z, "B", _f32(NAN, 4, 6, 8), cb=2),
    ]
    evs = [
        {"n": 0, "pid": 1, "epoch": 0, "ev": "dispatch", "seq": 0, "cb": 1},
        {"n": 1, "pid": 1, "epoch": 0, "ev": "blit", "op": "fill", "cb": 1,
         "dst": ["B", 10], "dst_off": 0, "size": 16, "value": 255},
        {"n": 2, "pid": 1, "epoch": 0, "ev": "dispatch", "seq": 1, "cb": 2},
    ]
    rec = _write_rec(tmp_path, "blit_fill", ds, evs)
    (ent,) = dispatch_origin(rec)
    assert ent["origin"] is None
    assert ent["first_input"] is not None and ent["first_input"]["d"].seq == 1


def test_pooled_buffer_disjoint_offsets_do_not_collide(tmp_path):
    """Sub-allocated tensors in one pooled MTLBuffer at disjoint offsets neither block observation
    nor falsely alias into each other's NaN lineage."""
    z = _f32(0, 0, 0, 0)
    ds = [
        # seq 0 writes tensor X at POOL+0..16 (produces NaN from -4)
        _launch(0, "take_log", "POOL", z, "IN0", _f32(-4, 2, 3, 4), out_off=0, cb=1),
        # seq 1 operates on an unrelated tensor Y at POOL+256..272 (same buffer_id, disjoint offset)
        _launch(1, "scale", "POOL", z, "POOL", _f32(1, 2, 3, 4), out_off=256, in_off=512, cb=1),
        # seq 2 reads tensor X at POOL+0..16 and writes POOL+1024..1040
        _launch(2, "scale", "POOL", z, "POOL", _f32(NAN, 0.693, 1.098, 1.386),
                out_off=1024, in_off=0, cb=2),
    ]
    rec = _write_rec(tmp_path, "pooled", ds)
    (ent,) = dispatch_origin(rec)
    assert ent["origin"] is not None
    assert (ent["origin"]["d"].seq, ent["origin"]["d"].kernel) == (0, "take_log")
    assert ent["origin"]["outputs"] == [[0, "float", 1, 0, "input of seq 2"]]
    # seq 1 touched a disjoint offset of POOL and must not appear in lineage
    seqs_in_lineage = [h["seq"] for h in ent["lineage"] if h["kind"] == "dispatch"]
    assert seqs_in_lineage == [0, 2]


def test_multihop_lineage_tracks_compute_and_blit_chain(tmp_path):
    """Multi-hop lineage follows origin -> blit copy -> scale -> scale while skipping disjoint ops."""
    z = _f32(0, 0, 0, 0)
    ds = [
        _launch(0, "take_log", "POOL", z, "IN", _f32(-4, 2, 3, 4), out_off=0, cb=1),
        _launch(1, "scale", "D", z, "POOL", _f32(NAN, 0.693, 1.098, 1.386), in_off=128, cb=2),
        # Unrelated work on a disjoint offset of POOL
        _launch(2, "scale", "POOL", z, "POOL", _f32(1, 1, 1, 1), out_off=512, in_off=640, cb=2),
        _launch(3, "scale", "E", z, "D", _f32(NAN, 1.386, 2.196, 2.772), cb=3),
    ]
    evs = [
        {"n": 0, "pid": 1, "epoch": 0, "ev": "dispatch", "seq": 0, "cb": 1},
        {"n": 1, "pid": 1, "epoch": 0, "ev": "blit", "op": "copy", "cb": 1,
         "src": ["POOL", 1], "src_off": 0, "dst": ["POOL", 1], "dst_off": 128, "size": 16},
        {"n": 2, "pid": 1, "epoch": 0, "ev": "dispatch", "seq": 1, "cb": 2},
        {"n": 3, "pid": 1, "epoch": 0, "ev": "dispatch", "seq": 2, "cb": 2},
        {"n": 4, "pid": 1, "epoch": 0, "ev": "dispatch", "seq": 3, "cb": 3},
    ]
    rec = _write_rec(tmp_path, "multihop", ds, evs)
    res = dispatch_origin(rec)
    (ent,) = res
    assert ent["origin"]["d"].seq == 0
    assert [(h["kind"], h.get("seq", h.get("op"))) for h in ent["lineage"]] == [
        ("dispatch", 0),
        ("blit", "copy"),
        ("dispatch", 1),
        ("dispatch", 3),
    ]
    lines = "\n".join(report_lines(res))
    assert "propagation (4 hops): seq 0 take_log -> blit copy POOL+0->POOL+128 -> seq 1 scale -> seq 3 scale" in lines
