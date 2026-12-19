"""GPU and unit tests for Stage A/D texture replay and PR #133 texture kinds/formats."""
from __future__ import annotations

import struct

import pytest

from airlean.dispatch import BufferBinding, Dispatch
from airlean.gpu.check import chained_inputs, check_dispatches, not_replayable
from airlean.gpu.diffexec import DiffOptions, diff_dispatch
from airlean.gpu.runner import run_on_gpu

_SRC_BGRA_CLEAN = """
#include <metal_stdlib>
using namespace metal;
kernel void copy_bgra(texture2d<float, access::read> t [[texture(0)]],
                      device float4* out [[buffer(0)]],
                      uint i [[thread_position_in_grid]]) {
    out[i] = t.read(uint2(i, 0));
}
"""

_SRC_BGRA_OOB = """
#include <metal_stdlib>
using namespace metal;
kernel void oob_with_tex(texture2d<float, access::read> t [[texture(0)]],
                         device float4* out [[buffer(0)]],
                         uint i [[thread_position_in_grid]]) {
    float4 v = t.read(uint2(i, 0));
    out[i + 4] = v;
}
"""

_SRC_CUBE_DEPTH = """
#include <metal_stdlib>
using namespace metal;
kernel void sample_cube_depth(texturecube<float, access::sample> c [[texture(0)]],
                              depth2d<float, access::read> d [[texture(1)]],
                              sampler s [[sampler(0)]],
                              device float* out [[buffer(0)]],
                              uint i [[thread_position_in_grid]]) {
    float4 cv = c.sample(s, float3(1.0f, 0.0f, 0.0f));
    float dv = d.read(uint2(i & 3u, 0));
    out[i] = cv.x + dv;
}
"""

_SRC_DEPTH_OOB = """
#include <metal_stdlib>
using namespace metal;
kernel void depth_oob(depth2d<float, access::read> d [[texture(0)]],
                      device float* out [[buffer(0)]],
                      uint i [[thread_position_in_grid]]) {
    out[i + 4] = d.read(uint2(i & 3u, 0));
}
"""


def _bgra_dispatch(src: str, kernel: str, pixel_format: int) -> Dispatch:
    # 4 texels x 4 bytes = 16 bytes; bytes_per_row = 256 (Metal alignment)
    tex_bytes = bytes([10, 20, 30, 255, 40, 50, 60, 255, 70, 80, 90, 255, 100, 110, 120, 255]) + bytes(256 - 16)
    tex_res = BufferBinding(
        index=-1, length=256, offset=0, buffer_id="0xtexbuf", alloc_length=256,
        data=tex_bytes, data_valid=True, extra={"resident": "texture"},
    )
    out_buf = BufferBinding(
        index=0, length=4 * 16, offset=0, buffer_id="0xoutbuf", alloc_length=4 * 16,
        data=bytes(4 * 16), data_valid=True,
    )
    return Dispatch(
        kernel=kernel, library_kind="source", source=src,
        dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
        buffers=[out_buf], resources=[tex_res],
        origin="rec:pid=1 textures-bound(unsupported)",
        extra={"textures": [{
            "index": 0, "type": 2, "pixel_format": pixel_format, "width": 4, "height": 1,
            "depth": 1, "mipmap_levels": 1, "array_length": 1, "usage": 1,
            "buffer": "0xtexbuf", "buffer_offset": 0, "bytes_per_row": 256,
        }]},
    )


def test_not_replayable_unblocks_full_textures_and_keeps_opaque_mtl4_blocked():
    d_ok = _bgra_dispatch(_SRC_BGRA_CLEAN, "copy_bgra", 80)
    assert not_replayable(d_ok) == ""
    _ins, exact = chained_inputs({}, d_ok)
    assert exact is True

    d_mtl4_opaque = Dispatch(
        kernel="tex_read", library_kind="source", source=_SRC_BGRA_CLEAN,
        dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
        origin="rec:pid=1 mtl4 textures-bound(unsupported)",
        extra={"textures": [{"index": 0}]},
    )
    assert "textures-bound(unsupported)" in not_replayable(d_mtl4_opaque)


@pytest.mark.gpu
@pytest.mark.parametrize("pf", [80, 71, 81])  # BGRA8Unorm, RGBA8Unorm_sRGB, BGRA8Unorm_sRGB
def test_stage_a_replays_bgra_and_srgb_buffer_backed_textures(pf: int):
    d_clean = _bgra_dispatch(_SRC_BGRA_CLEAN, "copy_bgra", pf)
    g = run_on_gpu(d_clean, isolate=False)
    assert g.status == "ok", g.error
    vals = struct.unpack("<16f", g.buffers_out[0])
    # First texel BGRA=[10, 20, 30, 255] -> R is 30/255 for BGRA (80, 81) or 10/255 for RGBA (71)
    assert vals[3] == pytest.approx(1.0, abs=1e-4)
    if pf == 80:
        assert vals[0] == pytest.approx(30.0 / 255.0, abs=1e-3)
        assert vals[2] == pytest.approx(10.0 / 255.0, abs=1e-3)

    d_oob = _bgra_dispatch(_SRC_BGRA_OOB, "oob_with_tex", pf)
    res = check_dispatches([d_oob], validate=True, workers=1, timeout_s=30)
    assert len(res) == 1
    assert any(f.tier == "confirmed" for f in res[0].findings), res[0].findings


@pytest.mark.gpu
def test_stage_d_compares_bgra_buffer_backed_texture():
    d_clean = _bgra_dispatch(_SRC_BGRA_CLEAN, "copy_bgra", 80)
    r = diff_dispatch(d_clean, opts=DiffOptions(gpu_runs=1, isolate=False, shipped_check=False))
    assert r.status == "compared", (r.status, r.reason)
    assert not r.findings, r.findings


@pytest.mark.gpu
def test_stage_a_replays_cube_and_depth2d_as_inexact_no_fp():
    out_buf = BufferBinding(
        index=0, length=16, offset=0, buffer_id="0xout", alloc_length=16,
        data=bytes(16), data_valid=True,
    )
    d = Dispatch(
        kernel="sample_cube_depth", library_kind="source", source=_SRC_CUBE_DEPTH,
        dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
        buffers=[out_buf],
        origin="rec:pid=1 textures-bound(unsupported)",
        extra={
            "textures": [
                {"index": 0, "type": 5, "pixel_format": 70, "width": 4, "height": 4,
                 "depth": 1, "mipmap_levels": 1, "array_length": 1, "usage": 1},
                {"index": 1, "type": 2, "pixel_format": 252, "width": 4, "height": 4,
                 "depth": 1, "mipmap_levels": 1, "array_length": 1, "usage": 1},
            ],
            "samplers": [0],
        },
    )
    assert not_replayable(d) == ""
    _ins, exact = chained_inputs({}, d)
    assert exact is False, "standalone cube/depth textures must be marked inexact in Stage A"
    g = run_on_gpu(d, isolate=False)
    assert g.status == "ok", g.error

    d_oob = Dispatch(
        kernel="depth_oob", library_kind="source", source=_SRC_DEPTH_OOB,
        dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
        buffers=[out_buf],
        origin="rec:pid=1 textures-bound(unsupported)",
        extra={"textures": [
            {"index": 0, "type": 2, "pixel_format": 252, "width": 4, "height": 4,
             "depth": 1, "mipmap_levels": 1, "array_length": 1, "usage": 1},
        ]},
    )
    res = check_dispatches([d_oob], validate=True, workers=1, timeout_s=30)
    assert len(res) == 1
    assert res[0].findings and all(f.tier == "suspect" for f in res[0].findings), res[0].findings
