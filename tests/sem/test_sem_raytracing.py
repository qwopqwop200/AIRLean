"""Stage B and Lean witness replay tests for the raytracing unknown / taint model."""
from __future__ import annotations

import json

import numpy as np
import pytest

from airlean.air.compile import compile_metal
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch, not_interpreted
from airlean.engine import verify
from airlean.lean import stageb as leanstageb


def buf(index: int, arr: np.ndarray) -> BufferBinding:
    raw = np.ascontiguousarray(arr).tobytes()
    return BufferBinding(
        index=index,
        buffer_id=f"b{index}",
        length=len(raw),
        data=raw,
    )


def dispatch(
    kernel: str,
    grid: tuple[int, ...],
    tpt: tuple[int, ...],
    buffers: list[BufferBinding] | None = None,
) -> Dispatch:
    g = (grid + (1, 1))[:3]
    t = (tpt + (1, 1))[:3]
    return Dispatch(
        kernel=kernel,
        dispatch_kind="threads",
        grid=g,
        threads_per_threadgroup=t,
        buffers=buffers or [],
    )

_RT_INTERSECTOR_SRC = """
#include <metal_stdlib>
using namespace metal;
using namespace metal::raytracing;

kernel void rt_indep_bug(
    primitive_acceleration_structure accel [[buffer(0)]],
    device const float3* origins [[buffer(1)]],
    device float* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    ray r;
    r.origin = origins[gid];
    r.direction = float3(0.0f, 0.0f, 1.0f);
    r.min_distance = 0.001f;
    r.max_distance = 100.0f;

    intersector<triangle_data> inter;
    auto res = inter.intersect(r, accel);
    out[gid + 4] = res.distance;
}

kernel void rt_dep_oob(
    primitive_acceleration_structure accel [[buffer(0)]],
    device const float3* origins [[buffer(1)]],
    device float* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    ray r;
    r.origin = origins[gid];
    r.direction = float3(0.0f, 0.0f, 1.0f);
    r.min_distance = 0.001f;
    r.max_distance = 100.0f;

    intersector<triangle_data> inter;
    auto res = inter.intersect(r, accel);
    // Index depends on unknown intersection result -> MUST NOT be DEFINITE
    out[res.primitive_id + 10] = 1.0f;
}

kernel void rt_ok(
    primitive_acceleration_structure accel [[buffer(0)]],
    device const float3* origins [[buffer(1)]],
    device float* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    ray r;
    r.origin = origins[gid];
    r.direction = float3(0.0f, 0.0f, 1.0f);
    r.min_distance = 0.001f;
    r.max_distance = 100.0f;

    intersector<triangle_data> inter;
    auto res = inter.intersect(r, accel);
    if (res.type == intersection_type::triangle) {
        out[gid] = res.distance;
    } else {
        out[gid] = -1.0f;
    }
}
"""

_RT_INST_AND_QUERY_SRC = """
#include <metal_stdlib>
using namespace metal;
using namespace metal::raytracing;

kernel void rt_inst_bug(
    instance_acceleration_structure accel [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]])
{
    ray r;
    r.origin = float3(0.0f, 0.0f, -1.0f);
    r.direction = float3(0.0f, 0.0f, 1.0f);
    r.min_distance = 0.0f;
    r.max_distance = 10.0f;

    intersector<triangle_data, instancing> inter;
    auto res = inter.intersect(r, accel, 0xFFu);
    out[gid + 4] = res.instance_id;
}

kernel void rt_inst_ok(
    instance_acceleration_structure accel [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]])
{
    ray r;
    r.origin = float3(0.0f, 0.0f, -1.0f);
    r.direction = float3(0.0f, 0.0f, 1.0f);
    r.min_distance = 0.0f;
    r.max_distance = 10.0f;

    intersector<triangle_data, instancing> inter;
    auto res = inter.intersect(r, accel, 0xFFu);
    out[gid] = res.type == intersection_type::triangle ? res.instance_id : 0xFFFFFFFFu;
}

kernel void rt_query_bug(
    instance_acceleration_structure accel [[buffer(0)]],
    device float* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]])
{
    ray r;
    r.origin = float3(float(gid), 0.0f, -1.0f);
    r.direction = float3(0.0f, 0.0f, 1.0f);
    r.min_distance = 0.0f;
    r.max_distance = 100.0f;

    intersection_query<triangle_data, instancing> q;
    q.reset(r, accel, 0xFFu);
    (void)q.next();
    out[gid + 4] = q.get_committed_distance();
}

kernel void rt_query_loop_bug(
    instance_acceleration_structure accel [[buffer(0)]],
    device float* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]])
{
    ray r;
    r.origin = float3(float(gid), 0.0f, -1.0f);
    r.direction = float3(0.0f, 0.0f, 1.0f);
    r.min_distance = 0.0f;
    r.max_distance = 100.0f;

    intersection_query<triangle_data, instancing> q;
    q.reset(r, accel, 0xFFu);
    while (q.next()) {
        if (q.get_candidate_intersection_type() == intersection_type::triangle) {
            q.commit_triangle_intersection();
        }
    }
    out[gid + 4] = q.get_committed_distance();
}

kernel void rt_query_ok(
    instance_acceleration_structure accel [[buffer(0)]],
    device float* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]])
{
    ray r;
    r.origin = float3(float(gid), 0.0f, -1.0f);
    r.direction = float3(0.0f, 0.0f, 1.0f);
    r.min_distance = 0.0f;
    r.max_distance = 100.0f;

    intersection_query<triangle_data, instancing> q;
    q.reset(r, accel, 0xFFu);
    while (q.next()) {
        if (q.get_candidate_intersection_type() == intersection_type::triangle) {
            q.commit_triangle_intersection();
        }
    }
    out[gid] = q.get_committed_intersection_type() == intersection_type::triangle
        ? q.get_committed_distance() : -1.0f;
}

kernel void rt_custom_ift(
    primitive_acceleration_structure accel [[buffer(0)]],
    intersection_function_table<triangle_data> ift [[buffer(1)]],
    device float* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    ray r;
    r.origin = float3(0.0f, 0.0f, -1.0f);
    r.direction = float3(0.0f, 0.0f, 1.0f);
    r.min_distance = 0.0f;
    r.max_distance = 10.0f;

    intersector<triangle_data> inter;
    auto res = inter.intersect(r, accel, ift);
    out[gid] = res.distance;
}
"""


def test_raytracing_origin_allowed_in_stage_b():
    """`raytracing(unsupported)` does not block Stage B, while unknown origin flags still do."""
    assert not_interpreted("rec:pid=1 raytracing(unsupported)") == []
    assert not_interpreted("rec:pid=1 raytracing(unsupported) stage-in(unsupported)") == [
        "stage-in(unsupported)"
    ]


@pytest.mark.toolchain
@pytest.mark.parametrize("k", ["rt_indep_bug", "rt_dep_oob", "rt_ok"])
def test_rt_intersector_taint_and_replay(tmp_path, k):
    """Hardware primitive intersector: RT-independent OOB is DEFINITE + Lean-verified,
    RT-dependent OOB is downgraded to SUSPECT (zero-FP), and clean kernels report nothing."""
    src = tmp_path / "rt.metal"
    src.write_text(_RT_INTERSECTOR_SRC)
    ll = str(compile_metal(src, std="metal3.2"))
    origins = np.zeros((4, 4), dtype=np.float32)
    d = dispatch(k, (4,), (4,), buffers=[
        buf(1, origins),
        buf(2, np.zeros(4, dtype=np.float32)),
    ])
    d.origin = "rec:pid=1 raytracing(unsupported)"
    r = leanstageb.run_dispatch(ll, d)
    assert r.unsupported is None, r.unsupported
    if k == "rt_indep_bug":
        oobs = [f for f in r.findings if f.kind == "oob-write"]
        assert len(oobs) == 1 and oobs[0].tier == DEFINITE, r.findings
        rec = tmp_path / "rt.jsonl"
        rec.write_text(d.to_json() + "\n")
        lines = verify.dispatch_lines(rec, {d.key()})
        cert = verify.certificate(oobs[0], d, d, ll, rec, lines[d.key()])
        cp = tmp_path / "rt.cert.json"
        cp.write_text(json.dumps(cert))
        verdict, why = verify.lean_check(cp)
        assert verdict == verify.VERIFIED, why
    elif k == "rt_dep_oob":
        oobs = [f for f in r.findings if f.kind == "oob-write"]
        assert oobs and all(f.tier == SUSPECT for f in oobs), r.findings
    else:
        assert r.findings == [], r.findings


@pytest.mark.toolchain
@pytest.mark.parametrize("k", ["rt_inst_bug", "rt_inst_ok", "rt_query_bug", "rt_query_loop_bug", "rt_query_ok"])
def test_rt_instancing_and_query_buggy_and_fixed(tmp_path, k):
    """Instanced intersector and `intersection_query` kernels run cleanly, catch exact OOB
    writes (VERIFIED on acyclic queries; replay conservatively refuses past poison loops),
    and report zero findings on valid kernels."""
    src = tmp_path / "rt_iq.metal"
    src.write_text(_RT_INST_AND_QUERY_SRC)
    ll = str(compile_metal(src, std="metal3.2"))
    arr = np.zeros(4, dtype=np.uint32 if "inst" in k else np.float32)
    d = dispatch(k, (4,), (4,), buffers=[buf(1, arr)])
    d.origin = "rec:pid=1 raytracing(unsupported)"
    r = leanstageb.run_dispatch(ll, d)
    assert r.unsupported is None, r.unsupported
    if k.endswith("_bug"):
        oobs = [f for f in r.findings if f.kind == "oob-write"]
        assert len(oobs) == 1 and oobs[0].tier == DEFINITE, r.findings
        rec = tmp_path / f"{k}.jsonl"
        rec.write_text(d.to_json() + "\n")
        lines = verify.dispatch_lines(rec, {d.key()})
        cert = verify.certificate(oobs[0], d, d, ll, rec, lines[d.key()])
        cp = tmp_path / f"{k}.cert.json"
        cp.write_text(json.dumps(cert))
        verdict, why = verify.lean_check(cp)
        if k == "rt_query_loop_bug":
            assert verdict == "cannot check", (verdict, why)
        else:
            assert verdict == verify.VERIFIED, why
    else:
        assert r.findings == [], r.findings


@pytest.mark.toolchain
def test_rt_custom_ift_is_rejected_conservatively(tmp_path):
    """Passing a non-null custom intersection function table is refused as unsupported
    rather than risking false positives from unmodelled user intersection functions."""
    src = tmp_path / "rt_ift.metal"
    src.write_text(_RT_INST_AND_QUERY_SRC)
    ll = str(compile_metal(src, std="metal3.2"))
    d = dispatch("rt_custom_ift", (4,), (4,), buffers=[buf(2, np.zeros(4, dtype=np.float32))])
    d.origin = "rec:pid=1 raytracing(unsupported)"
    r = leanstageb.run_dispatch(ll, d)
    assert r.unsupported is not None and "custom intersection function table" in r.unsupported
    assert r.findings == []
