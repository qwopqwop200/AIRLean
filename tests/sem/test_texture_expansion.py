"""Texture evaluator expansion: texture atomics, get_num_samples, sample_compare/gather_compare,
nonzero signed texel offsets, and sample-vs-write texture races across sem_ref, Lean Stage B,
airlean-check, and coveragecheck."""
from __future__ import annotations

import struct
from pathlib import Path

import pytest
from air_ref import air_file
from air_ref.parse import load_kernel
from sem_ref import run_dispatch as sem_run
from test_leanstageb import _view

from airlean.air.compile import compile_metal
from airlean.dev import coverage
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.lean import stageb as leanstageb

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]

R32UI = 53
RGBA32F = 125
DEPTH32F = 252


@pytest.fixture(scope="module", autouse=True)
def built() -> None:
    leanstageb.ready()


def _compile(tmp_path: Path, name: str, src: str) -> Path:
    p = tmp_path / f"{name}.metal"
    p.write_text(src)
    return compile_metal(p)


def _both(ll: Path | str, kernel: str, grid, buffers, textures, tpg=None):
    d = Dispatch(
        kernel=kernel,
        dispatch_kind="threads",
        grid=grid,
        threads_per_threadgroup=tpg or grid,
        buffers=buffers,
        extra={"textures": textures},
        origin="rec:pid=1 textures-bound(unsupported)",
    )
    m = load_kernel(str(ll), kernel)
    return sem_run(m, d, tg_sample="all"), leanstageb.run_dispatch(air_file(m), d, tg_sample="all")


def _buf(index: int, data: bytes, bid: str = "") -> BufferBinding:
    return BufferBinding(index=index, buffer_id=bid or f"b{index}", length=len(data), data=data, data_valid=True)


def _tex(index: int, fmt: int, w: int, h: int, **extra) -> dict:
    return {
        "index": index,
        "type": 2,
        "pixel_format": fmt,
        "width": w,
        "height": h,
        "depth": 1,
        "mipmap_levels": 1,
        "array_length": 1,
        **extra,
    }


def _coverage_blocked(ll: Path | str, kernel: str) -> list[str]:
    rep = coverage.lean_support([(ll, [kernel])])[0]
    assert isinstance(rep, dict), rep
    return rep[kernel]


def test_f5_texture_atomics_buggy_and_fixed(tmp_path: Path) -> None:
    """Texture atomic_fetch_add/store/load on texture2d<uint> are modelled without unsupported stops,
    catch OOB atomic coordinates, and agree between sem_ref and Lean."""
    src = """
#include <metal_stdlib>
using namespace metal;

kernel void tex_atomic_ops(
    texture2d<uint, access::read_write> tex [[texture(0)]],
    device uint *out [[buffer(0)]],
    device uint *raw [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    uint4 old = tex.atomic_fetch_add(uint2(tid, 0), uint4(1, 0, 0, 0));
    tex.atomic_store(uint4(old.x + 2, 0, 0, 0), uint2(tid, 0));
    uint4 cur = tex.atomic_load(uint2(tid, 0));
    out[tid] = cur.x + raw[0] * 0;
}
"""
    ll = _compile(tmp_path, "tex_atomic_ops", src)
    assert _coverage_blocked(ll, "tex_atomic_ops") == []

    # Buggy: width=2, grid=4 -> OOB atomic read/write on tids 2, 3
    tex_bug = [_tex(0, R32UI, 2, 1, buffer="tb", buffer_offset=0, bytes_per_row=16)]
    bufs = [_buf(0, bytes(16), "out"), _buf(1, struct.pack("<4I", 10, 20, 30, 40), "tb")]
    want_b, got_b = _both(ll, "tex_atomic_ops", (4, 1, 1), bufs, tex_bug)
    assert not want_b.unsupported and not got_b.unsupported, (want_b.unsupported, got_b.unsupported)
    assert any(f.kind == "oob-write" and f.tier == SUSPECT for f in got_b.findings), got_b.findings
    assert _view(got_b) == _view(want_b)

    # Fixed: width=4, grid=4 -> clean
    tex_ok = [_tex(0, R32UI, 4, 1, buffer="tb", buffer_offset=0, bytes_per_row=16)]
    want_f, got_f = _both(ll, "tex_atomic_ops", (4, 1, 1), bufs, tex_ok)
    assert not want_f.unsupported and not got_f.unsupported, (want_f.unsupported, got_f.unsupported)
    assert got_f.findings == [] and want_f.findings == []


def test_f5_get_num_samples_definite_and_fixed(tmp_path: Path) -> None:
    """get_num_samples() on texture2d_ms returns exact sample_count, proving DEFINITE OOB when
    sample_count indexes past the output buffer and clean when the buffer is large enough."""
    src = """
#include <metal_stdlib>
using namespace metal;

kernel void ms_samples_oob(
    texture2d_ms<float, access::read> ms [[texture(0)]],
    device float *out [[buffer(0)]],
    uint tid [[thread_position_in_grid]])
{
    uint n = ms.get_num_samples();
    out[tid + n] = 1.0f;
}
"""
    ll = _compile(tmp_path, "ms_samples_oob", src)
    assert _coverage_blocked(ll, "ms_samples_oob") == []

    # type=4 is MTLTextureType2DMultisample
    tex_ms = [_tex(0, RGBA32F, 4, 4, type=4, sample_count=4)]

    # Buggy: out has 4 floats, tid=0 writes out[4] -> DEFINITE oob-write
    want_b, got_b = _both(ll, "ms_samples_oob", (1, 1, 1), [_buf(0, bytes(16))], tex_ms)
    assert not want_b.unsupported and not got_b.unsupported
    assert [(f.kind, f.tier) for f in got_b.findings] == [("oob-write", DEFINITE)]
    assert _view(got_b) == _view(want_b)

    # Full pipeline verifies the DEFINITE finding with airlean-check
    from airlean.engine.pipeline import analyze_dispatch

    d_bug = Dispatch(
        kernel="ms_samples_oob",
        library_kind="source",
        source=src,
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        buffers=[_buf(0, bytes(16))],
        extra={"textures": tex_ms},
        origin="rec:pid=1 textures-bound(unsupported)",
    )
    rep = analyze_dispatch(d_bug, None)
    assert rep.unsupported is None
    (f,) = [f for f in rep.findings if f.kind == "oob-write"]
    assert f.tier == DEFINITE and f.details["lean_monitor"] == DEFINITE, f.details

    # Fixed: out has 8 floats -> tid=0 writes out[4] cleanly
    want_f, got_f = _both(ll, "ms_samples_oob", (1, 1, 1), [_buf(0, bytes(32))], tex_ms)
    assert not want_f.unsupported and not got_f.unsupported
    assert got_f.findings == [] and want_f.findings == []


def test_f5_depth_sample_compare_and_gather_compare(tmp_path: Path) -> None:
    """sample_compare and gather_compare on depth2d are modelled (approximate result, 0 blocked)
    and catch OOB / stay clean on valid buffers."""
    src = """
#include <metal_stdlib>
using namespace metal;

kernel void depth_cmp(
    depth2d<float, access::sample> dp [[texture(0)]],
    device float *out [[buffer(0)]],
    uint tid [[thread_position_in_grid]])
{
    constexpr sampler s(coord::normalized, filter::linear, compare_func::less);
    float c = dp.sample_compare(s, float2(0.5f, 0.5f), 0.5f, int2(1, -1));
    float4 g = dp.gather_compare(s, float2(0.5f, 0.5f), 0.5f, int2(-1, 1));
    out[tid] = c + g.x;
}
"""
    ll = _compile(tmp_path, "depth_cmp", src)
    assert _coverage_blocked(ll, "depth_cmp") == []
    tex_dp = [_tex(0, DEPTH32F, 4, 4)]

    # Buggy: grid=4, out has 2 floats -> DEFINITE oob-write on tid=2,3
    want_b, got_b = _both(ll, "depth_cmp", (4, 1, 1), [_buf(0, bytes(8))], tex_dp)
    assert not want_b.unsupported and not got_b.unsupported
    assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in got_b.findings), got_b.findings
    assert _view(got_b) == _view(want_b)

    # Fixed: out has 4 floats -> clean
    want_f, got_f = _both(ll, "depth_cmp", (4, 1, 1), [_buf(0, bytes(16))], tex_dp)
    assert not want_f.unsupported and not got_f.unsupported
    assert got_f.findings == [] and want_f.findings == []


def test_f5_nonzero_signed_texel_offset_read(tmp_path: Path) -> None:
    """Nonzero positive and negative texel offsets on air.read_texture_2d shift coordinates
    exactingly: positive offset reads the shifted backed texel, negative shift triggers SUSPECT OOB."""
    ir = """
%struct._texture_2d_t = type opaque
declare { <4 x i32>, i8 } @air.read_texture_2d.u.v4i32(%struct._texture_2d_t addrspace(1)*, i32, <2 x i32>, <2 x i32>, i32, i32)

define void @offset_pos(%struct._texture_2d_t addrspace(1)* %tex, i32 addrspace(1)* %out, i32 addrspace(1)* %raw) {
entry:
  %res = call { <4 x i32>, i8 } @air.read_texture_2d.u.v4i32(%struct._texture_2d_t addrspace(1)* %tex, i32 0, <2 x i32> zeroinitializer, <2 x i32> <i32 1, i32 0>, i32 0, i32 0)
  %vec = extractvalue { <4 x i32>, i8 } %res, 0
  %idx = extractelement <4 x i32> %vec, i32 0
  %p = getelementptr i32, i32 addrspace(1)* %out, i32 %idx
  store i32 7, i32 addrspace(1)* %p, align 4
  ret void
}

define void @offset_neg(%struct._texture_2d_t addrspace(1)* %tex, i32 addrspace(1)* %out, i32 addrspace(1)* %raw) {
entry:
  %res = call { <4 x i32>, i8 } @air.read_texture_2d.u.v4i32(%struct._texture_2d_t addrspace(1)* %tex, i32 0, <2 x i32> zeroinitializer, <2 x i32> <i32 -1, i32 0>, i32 0, i32 0)
  %vec = extractvalue { <4 x i32>, i8 } %res, 0
  %v = extractelement <4 x i32> %vec, i32 0
  store i32 %v, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0, !6}
!0 = !{void (%struct._texture_2d_t addrspace(1)*, i32 addrspace(1)*, i32 addrspace(1)*)* @offset_pos, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.texture", !"air.location_index", i32 0, i32 1, !"air.read", !"air.arg_type_name", !"texture2d<uint, access::read>", !"air.arg_name", !"tex"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_name", !"uint*", !"air.arg_name", !"out"}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_name", !"uint*", !"air.arg_name", !"raw"}
!6 = !{void (%struct._texture_2d_t addrspace(1)*, i32 addrspace(1)*, i32 addrspace(1)*)* @offset_neg, !1, !2}
"""
    ll = tmp_path / "tex_offset.ll"
    ll.write_text(ir)
    tex = [_tex(0, R32UI, 4, 1, buffer="tb", buffer_offset=0, bytes_per_row=16)]

    # Texel (0,0)=0 (in bounds), texel (1,0)=10 (OOB for 4-uint out buffer):
    # offset +1 reads texel (1,0) -> DEFINITE oob-write!
    bufs_bug = [_buf(0, bytes(16), "out"), _buf(1, struct.pack("<4I", 0, 10, 0, 0), "tb")]
    want_b, got_b = _both(ll, "offset_pos", (1, 1, 1), bufs_bug, tex)
    assert not want_b.unsupported and not got_b.unsupported
    assert [(f.kind, f.tier) for f in got_b.findings] == [("oob-write", DEFINITE)]
    assert _view(got_b) == _view(want_b)

    # Texel (1,0)=2 (in bounds): offset +1 reads texel (1,0)=2 -> clean!
    bufs_ok = [_buf(0, bytes(16), "out"), _buf(1, struct.pack("<4I", 10, 2, 0, 0), "tb")]
    want_f, got_f = _both(ll, "offset_pos", (1, 1, 1), bufs_ok, tex)
    assert not want_f.unsupported and not got_f.unsupported
    assert got_f.findings == [] and want_f.findings == []

    # Negative offset (-1, 0) from (0, 0) -> SUSPECT oob-read!
    want_n, got_n = _both(ll, "offset_neg", (1, 1, 1), bufs_ok, tex)
    assert not want_n.unsupported and not got_n.unsupported
    assert [(f.kind, f.tier) for f in got_n.findings] == [("oob-read", SUSPECT)]
    assert _view(got_n) == _view(want_n)


def test_f5_sample_vs_write_texture_race_buggy_and_fixed(tmp_path: Path) -> None:
    """Unsynchronized texture write + sample in the same threadgroup is flagged as a SUSPECT
    texture race; mem_texture barrier clears it. sem_ref and Lean agree."""
    ir = """
%struct._texture_2d_t = type opaque
%struct._sampler_t = type opaque
declare void @air.write_texture_2d.v4f32(%struct._texture_2d_t addrspace(1)*, <2 x i32>, <4 x float>, i32, i32)
declare { <4 x float>, i8 } @air.sample_texture_2d.v4f32(%struct._texture_2d_t addrspace(1)*, %struct._sampler_t addrspace(2)*, <2 x float>, i1, <2 x i32>, i1, float, float, i32)
declare void @air.wg.barrier(i32, i32)

define void @tex_sample_race_buggy(%struct._texture_2d_t addrspace(1)* %tex, %struct._sampler_t addrspace(2)* %samp, float addrspace(1)* %out, i32 %tid) {
entry:
  %is0 = icmp eq i32 %tid, 0
  br i1 %is0, label %wr, label %rd
wr:
  call void @air.write_texture_2d.v4f32(%struct._texture_2d_t addrspace(1)* %tex, <2 x i32> zeroinitializer, <4 x float> <float 1.0, float 0.0, float 0.0, float 1.0>, i32 0, i32 0)
  br label %done
rd:
  %res = call { <4 x float>, i8 } @air.sample_texture_2d.v4f32(%struct._texture_2d_t addrspace(1)* %tex, %struct._sampler_t addrspace(2)* %samp, <2 x float> <float 0.5, float 0.5>, i1 false, <2 x i32> zeroinitializer, i1 false, float 0.0, float 0.0, i32 0)
  %vec = extractvalue { <4 x float>, i8 } %res, 0
  %x = extractelement <4 x float> %vec, i32 0
  %p = getelementptr float, float addrspace(1)* %out, i32 %tid
  store float %x, float addrspace(1)* %p, align 4
  br label %done
done:
  ret void
}

define void @tex_sample_race_fixed(%struct._texture_2d_t addrspace(1)* %tex, %struct._sampler_t addrspace(2)* %samp, float addrspace(1)* %out, i32 %tid) {
entry:
  %is0 = icmp eq i32 %tid, 0
  br i1 %is0, label %wr, label %sync
wr:
  call void @air.write_texture_2d.v4f32(%struct._texture_2d_t addrspace(1)* %tex, <2 x i32> zeroinitializer, <4 x float> <float 1.0, float 0.0, float 0.0, float 1.0>, i32 0, i32 0)
  br label %sync
sync:
  call void @air.wg.barrier(i32 4, i32 1)
  br i1 %is0, label %done, label %rd
rd:
  %res = call { <4 x float>, i8 } @air.sample_texture_2d.v4f32(%struct._texture_2d_t addrspace(1)* %tex, %struct._sampler_t addrspace(2)* %samp, <2 x float> <float 0.5, float 0.5>, i1 false, <2 x i32> zeroinitializer, i1 false, float 0.0, float 0.0, i32 0)
  %vec = extractvalue { <4 x float>, i8 } %res, 0
  %x = extractelement <4 x float> %vec, i32 0
  %p = getelementptr float, float addrspace(1)* %out, i32 %tid
  store float %x, float addrspace(1)* %p, align 4
  br label %done
done:
  ret void
}

!air.kernel = !{!0, !7}
!0 = !{void (%struct._texture_2d_t addrspace(1)*, %struct._sampler_t addrspace(2)*, float addrspace(1)*, i32)* @tex_sample_race_buggy, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5, !6}
!3 = !{i32 0, !"air.texture", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.arg_type_name", !"texture2d<float, access::read_write>", !"air.arg_name", !"tex"}
!4 = !{i32 1, !"air.sampler", !"air.location_index", i32 0, i32 1, !"air.arg_type_name", !"sampler", !"air.arg_name", !"samp"}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_name", !"float*", !"air.arg_name", !"out"}
!6 = !{i32 3, !"air.thread_position_in_threadgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"tid"}
!7 = !{void (%struct._texture_2d_t addrspace(1)*, %struct._sampler_t addrspace(2)*, float addrspace(1)*, i32)* @tex_sample_race_fixed, !1, !2}
"""
    ll = tmp_path / "tex_sample_race.ll"
    ll.write_text(ir)
    tex_meta = [_tex(0, RGBA32F, 4, 4)]

    want_b, got_b = _both(ll, "tex_sample_race_buggy", (4, 1, 1), [_buf(0, bytes(16))], tex_meta)
    assert not want_b.unsupported and not got_b.unsupported
    assert any(f.kind == "race" and f.tier == SUSPECT and f.details.get("texture_race") for f in got_b.findings), (
        got_b.findings
    )
    assert _view(got_b) == _view(want_b)

    want_f, got_f = _both(ll, "tex_sample_race_fixed", (4, 1, 1), [_buf(0, bytes(16))], tex_meta)
    assert not want_f.unsupported and not got_f.unsupported
    assert got_f.findings == [] and want_f.findings == []
