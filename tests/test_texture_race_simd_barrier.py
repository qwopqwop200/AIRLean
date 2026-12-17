"""Tests for F8 (texture kinds/formats), F9 (texture race detection), and F10 (per-SIMD-group barrier arrival)."""

from __future__ import annotations

from pathlib import Path

import pytest

from airlean.air.compile import compile_metal
from airlean.dispatch import BufferBinding, Dispatch
from airlean.leanstageb import run_dispatch

pytestmark = pytest.mark.toolchain


def _compile(tmp_path: Path, name: str, src: str) -> Path:
    p = tmp_path / f"{name}.metal"
    p.write_text(src)
    return compile_metal(p)


def _tex_dispatch(
    kernel: str,
    textures: list[dict],
    grid: tuple[int, int, int] = (32, 1, 1),
    tptg: tuple[int, int, int] = (32, 1, 1),
    out_bytes: int = 128,
) -> Dispatch:
    return Dispatch(
        kernel=kernel,
        dispatch_kind="threads",
        grid=grid,
        threads_per_threadgroup=tptg,
        buffers=[BufferBinding(index=0, buffer_id="b0", length=out_bytes, data=bytes(out_bytes))],
        extra={"textures": textures},
    )


def test_f8_cube_depth_and_bgra_srgb_textures(tmp_path: Path) -> None:
    """F8: cube, depth2d, BGRA8Unorm, and RGBA8Unorm_sRGB textures are modeled without unsupported stops."""
    src = """
#include <metal_stdlib>
using namespace metal;

kernel void f8_kinds(
    texturecube<float, access::sample> cb [[texture(0)]],
    depth2d<float, access::read> dp [[texture(1)]],
    texture2d<float, access::read> bgra [[texture(2)]],
    texture2d<float, access::read> srgb [[texture(3)]],
    device float *out [[buffer(0)]],
    uint tid [[thread_position_in_grid]])
{
    uint cw = cb.get_width();
    float d = dp.read(uint2(tid % 4, 0));
    float4 b = bgra.read(uint2(tid % 4, 0));
    float4 s = srgb.read(uint2(tid % 4, 0));
    out[tid] = float(cw) + d + b.x + s.y;
}
"""
    ll = _compile(tmp_path, "f8_kinds", src)
    textures = [
        {"index": 0, "type": 5, "pixel_format": 70, "width": 16, "height": 16, "depth": 1, "mipmap_levels": 1, "array_length": 6},
        {"index": 1, "type": 2, "pixel_format": 252, "width": 8, "height": 8, "depth": 1, "mipmap_levels": 1, "array_length": 1},
        {"index": 2, "type": 2, "pixel_format": 80, "width": 8, "height": 8, "depth": 1, "mipmap_levels": 1, "array_length": 1},
        {"index": 3, "type": 2, "pixel_format": 71, "width": 8, "height": 8, "depth": 1, "mipmap_levels": 1, "array_length": 1},
    ]
    d = _tex_dispatch("f8_kinds", textures, grid=(4, 1, 1), tptg=(4, 1, 1), out_bytes=16)
    res = run_dispatch(ll, d)
    assert not res.unsupported, res.unsupported
    assert res.findings == [], res.findings


def test_f8_depth2d_oob_buggy_and_fixed(tmp_path: Path) -> None:
    """F8: depth2d OOB coordinate is caught while in-bounds read is clean."""
    src = """
#include <metal_stdlib>
using namespace metal;

kernel void f8_depth(
    depth2d<float, access::read> dp [[texture(0)]],
    device float *out [[buffer(0)]],
    uint tid [[thread_position_in_grid]])
{
    out[tid] = dp.read(uint2(tid, 0));
}
"""
    ll = _compile(tmp_path, "f8_depth", src)
    # Buggy: width=2, grid=4 -> tid 2,3 read OOB
    d_buggy = _tex_dispatch(
        "f8_depth",
        [{"index": 0, "type": 2, "pixel_format": 252, "width": 2, "height": 2, "depth": 1, "mipmap_levels": 1, "array_length": 1}],
        grid=(4, 1, 1),
        tptg=(4, 1, 1),
        out_bytes=16,
    )
    r_buggy = run_dispatch(ll, d_buggy)
    assert not r_buggy.unsupported, r_buggy.unsupported
    assert any(f.kind == "oob-read" and f.tier == "suspect" for f in r_buggy.findings), r_buggy.findings

    # Fixed: width=4, grid=4 -> clean
    d_fixed = _tex_dispatch(
        "f8_depth",
        [{"index": 0, "type": 2, "pixel_format": 252, "width": 4, "height": 2, "depth": 1, "mipmap_levels": 1, "array_length": 1}],
        grid=(4, 1, 1),
        tptg=(4, 1, 1),
        out_bytes=16,
    )
    r_fixed = run_dispatch(ll, d_fixed)
    assert not r_fixed.unsupported, r_fixed.unsupported
    assert r_fixed.findings == [], r_fixed.findings


def test_f9_texture_race_buggy_and_fixed(tmp_path: Path) -> None:
    """F9: unsynchronized cross-thread texture write/read races; mem_texture barrier clears it."""
    buggy_src = """
#include <metal_stdlib>
using namespace metal;

kernel void tex_race_buggy(
    texture2d<float, access::read_write> tex [[texture(0)]],
    device float *out [[buffer(0)]],
    uint tid [[thread_position_in_threadgroup]])
{
    tex.write(float4(float(tid), 0, 0, 1), uint2(tid, 0));
    float4 v = tex.read(uint2((tid + 1) % 8, 0));
    out[tid] = v.x;
}
"""
    fixed_src = """
#include <metal_stdlib>
using namespace metal;

kernel void tex_race_fixed(
    texture2d<float, access::read_write> tex [[texture(0)]],
    device float *out [[buffer(0)]],
    uint tid [[thread_position_in_threadgroup]])
{
    tex.write(float4(float(tid), 0, 0, 1), uint2(tid, 0));
    tex.fence();
    threadgroup_barrier(mem_flags::mem_texture);
    float4 v = tex.read(uint2((tid + 1) % 8, 0));
    out[tid] = v.x;
}
"""
    import json
    from airlean import verify
    from airlean.findings import DEFINITE, SUSPECT

    tex_meta = [{"index": 0, "type": 2, "pixel_format": 125, "width": 8, "height": 1, "depth": 1, "mipmap_levels": 1, "array_length": 1}]
    ll_bug = _compile(tmp_path, "tex_race_buggy", buggy_src)
    d_bug = _tex_dispatch("tex_race_buggy", tex_meta, grid=(8, 1, 1), tptg=(8, 1, 1), out_bytes=32)
    r_bug = run_dispatch(ll_bug, d_bug)
    assert not r_bug.unsupported, r_bug.unsupported
    f_races = [f for f in r_bug.findings if f.kind == "race" and f.details.get("texture_race")]
    assert f_races and all(f.tier == DEFINITE and f.details.get("rule") == "race-texture" for f in f_races), r_bug.findings

    # Independent airlean-check witness replay confirms every DEFINITE texture race
    rec_bug = tmp_path / "tex_race_buggy.jsonl"
    rec_bug.write_text(d_bug.to_json() + "\n")
    line_bug = verify.dispatch_lines(str(rec_bug), {(d_bug.pid, d_bug.epoch, d_bug.seq)})[(d_bug.pid, d_bug.epoch, d_bug.seq)]
    for i, f in enumerate(f_races):
        cert = verify.certificate(f, d_bug, d_bug, str(ll_bug), rec_bug, line=line_bug)
        cp = tmp_path / f"tex_race_{i}.cert.json"
        cp.write_text(json.dumps(cert))
        v, msg = verify.lean_check(cp)
        assert v == verify.VERIFIED, msg

    # Tampered line is refuted by airlean-check
    cert_bad = verify.certificate(f_races[0], d_bug, d_bug, str(ll_bug), rec_bug, line=line_bug)
    cert_bad["finding"] = dict(cert_bad["finding"], line=f_races[0].line + 9999)
    cp_bad = tmp_path / "tex_race_bad.cert.json"
    cp_bad.write_text(json.dumps(cert_bad))
    v_bad, msg_bad = verify.lean_check(cp_bad)
    assert v_bad == verify.REFUTED, msg_bad

    # Write/write of identical values stays SUSPECT (benign), while different values are DEFINITE
    ww_same_src = """
#include <metal_stdlib>
using namespace metal;
kernel void tex_ww_same(texture2d<float, access::read_write> tex [[texture(0)]],
                        device float *out [[buffer(0)]], uint tid [[thread_position_in_threadgroup]]) {
    tex.write(float4(1.0f, 0, 0, 1), uint2(0, 0));
    out[tid] = float(tid);
}
"""
    ww_diff_src = """
#include <metal_stdlib>
using namespace metal;
kernel void tex_ww_diff(texture2d<float, access::read_write> tex [[texture(0)]],
                        device float *out [[buffer(0)]], uint tid [[thread_position_in_threadgroup]]) {
    tex.write(float4(float(tid), 0, 0, 1), uint2(0, 0));
    out[tid] = float(tid);
}
"""
    r_same = run_dispatch(_compile(tmp_path, "tex_ww_same", ww_same_src),
                          _tex_dispatch("tex_ww_same", tex_meta, grid=(8, 1, 1), tptg=(8, 1, 1), out_bytes=32))
    assert not r_same.unsupported, r_same.unsupported
    assert r_same.findings and all(f.tier == SUSPECT for f in r_same.findings), r_same.findings

    ll_diff = _compile(tmp_path, "tex_ww_diff", ww_diff_src)
    d_diff = _tex_dispatch("tex_ww_diff", tex_meta, grid=(8, 1, 1), tptg=(8, 1, 1), out_bytes=32)
    r_diff = run_dispatch(ll_diff, d_diff)
    assert not r_diff.unsupported, r_diff.unsupported
    f_diffs = [f for f in r_diff.findings if f.kind == "race" and f.details.get("texture_race")]
    assert f_diffs and f_diffs[0].tier == DEFINITE and f_diffs[0].details.get("rule") == "race-texture", r_diff.findings
    rec_diff = tmp_path / "tex_ww_diff.jsonl"
    rec_diff.write_text(d_diff.to_json() + "\n")
    line_diff = verify.dispatch_lines(str(rec_diff), {(d_diff.pid, d_diff.epoch, d_diff.seq)})[(d_diff.pid, d_diff.epoch, d_diff.seq)]
    cert_diff = verify.certificate(f_diffs[0], d_diff, d_diff, str(ll_diff), rec_diff, line=line_diff)
    cp_diff = tmp_path / "tex_ww_diff.cert.json"
    cp_diff.write_text(json.dumps(cert_diff))
    v_diff, msg_diff = verify.lean_check(cp_diff)
    assert v_diff == verify.VERIFIED, msg_diff

    ll_fix = _compile(tmp_path, "tex_race_fixed", fixed_src)
    r_fix = run_dispatch(ll_fix, _tex_dispatch("tex_race_fixed", tex_meta, grid=(8, 1, 1), tptg=(8, 1, 1), out_bytes=32))
    assert not r_fix.unsupported, r_fix.unsupported
    assert r_fix.findings == [], r_fix.findings


def test_f10_simdgroup_barrier_arrival_buggy_and_fixed(tmp_path: Path) -> None:
    """F10: intra-SIMD-group divergence at simdgroup_barrier is flagged; inter-SIMD-group divergence is clean."""
    buggy_partial = """
#include <metal_stdlib>
using namespace metal;

kernel void sgbar_partial(
    device uint *out [[buffer(0)]],
    uint tid [[thread_position_in_threadgroup]],
    uint lane [[thread_index_in_simdgroup]])
{
    if (lane < 16) {
        out[tid] = 1;
        return;
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
    out[tid] = 2;
}
"""
    buggy_split = """
#include <metal_stdlib>
using namespace metal;

kernel void sgbar_split(
    device uint *out [[buffer(0)]],
    uint tid [[thread_position_in_threadgroup]],
    uint lane [[thread_index_in_simdgroup]])
{
    if (lane < 16) {
        simdgroup_barrier(mem_flags::mem_threadgroup);
        out[tid] = 1;
    } else {
        simdgroup_barrier(mem_flags::mem_threadgroup);
        out[tid] = 2;
    }
}
"""
    fixed_inter_sg = """
#include <metal_stdlib>
using namespace metal;

kernel void sgbar_inter_sg(
    device uint *out [[buffer(0)]],
    uint tid [[thread_position_in_threadgroup]],
    uint sg [[simdgroup_index_in_threadgroup]])
{
    if (sg == 0) {
        simdgroup_barrier(mem_flags::mem_threadgroup);
        out[tid] = 1;
    } else {
        out[tid] = 2;
    }
}
"""
    def _d(name: str, n: int, *, data_valid: bool = True, data: bytes | None = None) -> Dispatch:
        return Dispatch(
            kernel=name,
            dispatch_kind="threads",
            grid=(n, 1, 1),
            threads_per_threadgroup=(n, 1, 1),
            buffers=[BufferBinding(index=0, buffer_id="b0", length=n * 4,
                                   data=bytes(n * 4) if data is None else data,
                                   data_valid=data_valid)],
        )

    import json
    from airlean import verify
    from airlean.findings import DEFINITE, SUSPECT

    ll_part = _compile(tmp_path, "sgbar_partial", buggy_partial)
    d_part = _d("sgbar_partial", 32)
    r_part = run_dispatch(ll_part, d_part)
    assert not r_part.unsupported, r_part.unsupported
    f_parts = [f for f in r_part.findings if f.kind == "barrier-divergence" and f.details.get("simdgroup_barrier")]
    assert f_parts and f_parts[0].tier == DEFINITE and f_parts[0].details.get("rule") == "simdgroup-barrier-divergence", r_part.findings

    # Independent airlean-check witness replay confirms the partial-arrival divergence
    rec_part = tmp_path / "sgbar_partial.jsonl"
    rec_part.write_text(d_part.to_json() + "\n")
    line_part = verify.dispatch_lines(str(rec_part), {(d_part.pid, d_part.epoch, d_part.seq)})[(d_part.pid, d_part.epoch, d_part.seq)]
    cert_part = verify.certificate(f_parts[0], d_part, d_part, str(ll_part), rec_part, line=line_part)
    cert_part_p = tmp_path / "sgbar_partial.cert.json"
    cert_part_p.write_text(json.dumps(cert_part))
    v_part, msg_part = verify.lean_check(cert_part_p)
    assert v_part == verify.VERIFIED, msg_part

    # Tampering the claimed line causes airlean-check to refute it
    cert_bad = dict(cert_part)
    cert_bad["finding"] = dict(cert_part["finding"], line=f_parts[0].line + 9999)
    cert_bad_p = tmp_path / "sgbar_bad.cert.json"
    cert_bad_p.write_text(json.dumps(cert_bad))
    v_bad, msg_bad = verify.lean_check(cert_bad_p)
    assert v_bad == verify.REFUTED, msg_bad

    ll_split = _compile(tmp_path, "sgbar_split", buggy_split)
    d_split = _d("sgbar_split", 32)
    r_split = run_dispatch(ll_split, d_split)
    assert not r_split.unsupported, r_split.unsupported
    f_splits = [f for f in r_split.findings if f.kind == "barrier-divergence" and f.details.get("simdgroup_barrier")]
    assert f_splits and f_splits[0].tier == DEFINITE and f_splits[0].details.get("rule") == "simdgroup-barrier-divergence", r_split.findings

    rec_split = tmp_path / "sgbar_split.jsonl"
    rec_split.write_text(d_split.to_json() + "\n")
    line_split = verify.dispatch_lines(str(rec_split), {(d_split.pid, d_split.epoch, d_split.seq)})[(d_split.pid, d_split.epoch, d_split.seq)]
    cert_split = verify.certificate(f_splits[0], d_split, d_split, str(ll_split), rec_split, line=line_split)
    cert_split_p = tmp_path / "sgbar_split.cert.json"
    cert_split_p.write_text(json.dumps(cert_split))
    v_split, msg_split = verify.lean_check(cert_split_p)
    assert v_split == verify.VERIFIED, msg_split

    # Tainted control flow around simdgroup_barrier stays SUSPECT (never DEFINITE)
    tainted_src = """
#include <metal_stdlib>
using namespace metal;

kernel void sgbar_tainted(
    device uint *in_out [[buffer(0)]],
    uint tid [[thread_position_in_threadgroup]])
{
    if (in_out[tid] != 0) {
        simdgroup_barrier(mem_flags::mem_threadgroup);
    }
    in_out[tid] = tid;
}
"""
    import struct
    ll_taint = _compile(tmp_path, "sgbar_tainted", tainted_src)
    vals = struct.pack("<32I", *([1] * 16 + [0] * 16))
    r_taint = run_dispatch(ll_taint, _d("sgbar_tainted", 32, data_valid=False, data=vals))
    assert not r_taint.unsupported, r_taint.unsupported
    f_taint = [f for f in r_taint.findings if f.kind == "barrier-divergence" and f.details.get("simdgroup_barrier")]
    assert f_taint and all(f.tier == SUSPECT for f in f_taint), r_taint.findings

    # 64 threads = 2 SIMD groups; SG 0 hits simdgroup_barrier uniformly, SG 1 skips it -> 100% valid!
    r_ok = run_dispatch(_compile(tmp_path, "sgbar_inter_sg", fixed_inter_sg), _d("sgbar_inter_sg", 64))
    assert not r_ok.unsupported, r_ok.unsupported
    assert r_ok.findings == [], r_ok.findings


def test_f9_f10_run_pipeline_guards_tiers(tmp_path: Path) -> None:
    """L5: texture race (F9) and simdgroup_barrier divergence (F10) pass full run_pipeline
    guard_tiers and seal verification without errors (and fixed kernels produce 0 findings)."""
    from airlean import analyze
    from airlean.findings import DEFINITE

    tex_bug = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void tex_race_pipe(texture2d<float, access::read_write> tex [[texture(0)]], "
        "device float *out [[buffer(0)]], uint tid [[thread_position_in_threadgroup]]) {\n"
        "    tex.write(float4(float(tid), 0, 0, 1), uint2(tid, 0));\n"
        "    out[tid] = tex.read(uint2((tid + 1) % 8, 0)).x;\n"
        "}\n"
    )
    sg_bug = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void sgbar_pipe(device uint *out [[buffer(0)]], "
        "uint tid [[thread_position_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]) {\n"
        "    if (lane < 16) { out[tid] = 1; return; }\n"
        "    simdgroup_barrier(mem_flags::mem_threadgroup);\n"
        "    out[tid] = 2;\n"
        "}\n"
    )
    tex_meta = [{"index": 0, "type": 2, "pixel_format": 125, "width": 8, "height": 1,
                 "depth": 1, "mipmap_levels": 1, "array_length": 1}]
    d_tex = Dispatch(
        kernel="tex_race_pipe", seq=0, pid=1, library_kind="source", source=tex_bug,
        dispatch_kind="threads", grid=(8, 1, 1), threads_per_threadgroup=(8, 1, 1),
        buffers=[BufferBinding(0, 32, buffer_id="b0", data=bytes(32), data_valid=True)],
        extra={"textures": tex_meta},
    )
    d_sg = Dispatch(
        kernel="sgbar_pipe", seq=1, pid=1, library_kind="source", source=sg_bug,
        dispatch_kind="threads", grid=(32, 1, 1), threads_per_threadgroup=(32, 1, 1),
        buffers=[BufferBinding(0, 128, buffer_id="b1", data=bytes(128), data_valid=True)],
    )
    rec = tmp_path / "f9f10.jsonl"
    rec.write_text(d_tex.to_json() + "\n" + d_sg.to_json() + "\n")
    res = analyze.run_pipeline([d_tex, d_sg], rec=rec, opts=analyze.Options(gpu=False, sem=True, hazard=False))
    assert not res.status.tool_failures
    assert any(
        f.kind == "race"
        and f.details.get("texture_race")
        and f.details.get("rule") == "race-texture"
        and f.tier == DEFINITE
        for f in res.findings
    ), res.findings
    assert any(
        f.kind == "barrier-divergence"
        and f.details.get("simdgroup_barrier")
        and f.details.get("rule") == "simdgroup-barrier-divergence"
        and f.tier == DEFINITE
        for f in res.findings
    ), res.findings
