"""Tests for cross-dispatch MTLTexture hazards with MTLBarrierScopeTextures and AIR texture modes."""
from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.analyze import Options, run_pipeline
from airlean.dispatch import load_jsonl
from airlean.record.recorder import ensure_built, recorder_env
from airlean.record.validate import validate

_E7_SCRIPT = """
import sys
import Metal

mode = sys.argv[1]
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void write_tex(texture2d<uint, access::write> t [[texture(0)]],
                      uint2 p [[thread_position_in_grid]]) {
    t.write(uint4(p.y * 16u + p.x + 1u, 0u, 0u, 1u), p);
}
kernel void read_tex(texture2d<uint, access::read> t [[texture(0)]],
                     device uint* out [[buffer(0)]],
                     uint2 p [[thread_position_in_grid]]) {
    out[p.y * 16u + p.x] = t.read(p).x;
}
'''

dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
p_w, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("write_tex"), None)
assert p_w is not None, err
p_r, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("read_tex"), None)
assert p_r is not None, err

q = dev.newCommandQueue()
out = dev.newBufferWithLength_options_(16 * 16 * 4, Metal.MTLResourceStorageModeShared)
src_buf = dev.newBufferWithLength_options_(16 * 16 * 4, Metal.MTLResourceStorageModeShared)

untracked = mode.startswith("cross_cb_untracked") or mode.startswith("blit_to_tex_")
td = Metal.MTLTextureDescriptor.texture2DDescriptorWithPixelFormat_width_height_mipmapped_(
    Metal.MTLPixelFormatR32Uint, 16, 16, False
)
td.setUsage_(Metal.MTLTextureUsageShaderRead | Metal.MTLTextureUsageShaderWrite)
td.setStorageMode_(Metal.MTLStorageModeShared)
td.setHazardTrackingMode_(
    Metal.MTLHazardTrackingModeUntracked if untracked else Metal.MTLHazardTrackingModeTracked
)
tex = dev.newTextureWithDescriptor_(td)
assert tex is not None
view = tex.newTextureViewWithPixelFormat_(Metal.MTLPixelFormatR32Uint)
assert view is not None

g = Metal.MTLSizeMake(16, 16, 1)
tg = Metal.MTLSizeMake(16, 16, 1)

if mode in (
    "concurrent_no_barrier_buggy",
    "concurrent_buf_barrier_only_buggy",
    "concurrent_tex_barrier_fixed",
    "concurrent_res_barrier_fixed",
    "concurrent_tex_view_no_barrier_buggy",
    "concurrent_tex_view_res_barrier_fixed",
):
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoderWithDispatchType_(Metal.MTLDispatchTypeConcurrent)
    enc.setComputePipelineState_(p_w)
    enc.setTexture_atIndex_(tex, 0)
    enc.dispatchThreads_threadsPerThreadgroup_(g, tg)
    if mode == "concurrent_buf_barrier_only_buggy":
        enc.memoryBarrierWithScope_(Metal.MTLBarrierScopeBuffers)
    elif mode == "concurrent_tex_barrier_fixed":
        enc.memoryBarrierWithScope_(Metal.MTLBarrierScopeTextures)
    elif mode == "concurrent_res_barrier_fixed":
        enc.memoryBarrierWithResources_count_([tex], 1)
    elif mode == "concurrent_tex_view_res_barrier_fixed":
        enc.memoryBarrierWithResources_count_([view], 1)
    enc.setComputePipelineState_(p_r)
    enc.setTexture_atIndex_(view if "tex_view" in mode else tex, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 0)
    enc.dispatchThreads_threadsPerThreadgroup_(g, tg)
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
elif mode == "concurrent_read_read_clean":
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoderWithDispatchType_(Metal.MTLDispatchTypeConcurrent)
    enc.setComputePipelineState_(p_r)
    enc.setTexture_atIndex_(tex, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 0)
    enc.dispatchThreads_threadsPerThreadgroup_(g, tg)
    enc.setComputePipelineState_(p_r)
    enc.setTexture_atIndex_(tex, 0)
    enc.setBuffer_offset_atIndex_(src_buf, 0, 0)
    enc.dispatchThreads_threadsPerThreadgroup_(g, tg)
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
elif mode in ("cross_cb_untracked_buggy", "cross_cb_untracked_event_fixed", "cross_cb_tracked_clean"):
    ev = dev.newEvent()
    cb1 = q.commandBuffer()
    e1 = cb1.computeCommandEncoder()
    e1.setComputePipelineState_(p_w)
    e1.setTexture_atIndex_(tex, 0)
    e1.dispatchThreads_threadsPerThreadgroup_(g, tg)
    e1.endEncoding()
    if mode == "cross_cb_untracked_event_fixed":
        cb1.encodeSignalEvent_value_(ev, 1)
    cb2 = q.commandBuffer()
    if mode == "cross_cb_untracked_event_fixed":
        cb2.encodeWaitForEvent_value_(ev, 1)
    e2 = cb2.computeCommandEncoder()
    e2.setComputePipelineState_(p_r)
    e2.setTexture_atIndex_(tex, 0)
    e2.setBuffer_offset_atIndex_(out, 0, 0)
    e2.dispatchThreads_threadsPerThreadgroup_(g, tg)
    e2.endEncoding()
    cb1.commit()
    cb2.commit()
    cb1.waitUntilCompleted()
    cb2.waitUntilCompleted()
elif mode in ("blit_to_tex_buggy", "blit_to_tex_event_fixed"):
    ev = dev.newEvent()
    cb1 = q.commandBuffer()
    be = cb1.blitCommandEncoder()
    be.copyFromBuffer_sourceOffset_sourceBytesPerRow_sourceBytesPerImage_sourceSize_toTexture_destinationSlice_destinationLevel_destinationOrigin_(
        src_buf, 0, 16 * 4, 16 * 16 * 4, Metal.MTLSizeMake(16, 16, 1), tex, 0, 0, Metal.MTLOriginMake(0, 0, 0)
    )
    be.endEncoding()
    if mode.endswith("_event_fixed"):
        cb1.encodeSignalEvent_value_(ev, 1)
    cb2 = q.commandBuffer()
    if mode.endswith("_event_fixed"):
        cb2.encodeWaitForEvent_value_(ev, 1)
    ce = cb2.computeCommandEncoder()
    ce.setComputePipelineState_(p_r)
    ce.setTexture_atIndex_(tex, 0)
    ce.setBuffer_offset_atIndex_(out, 0, 0)
    ce.dispatchThreads_threadsPerThreadgroup_(g, tg)
    ce.endEncoding()
    cb1.commit()
    cb2.commit()
    cb1.waitUntilCompleted()
    cb2.waitUntilCompleted()
else:
    raise SystemExit(f"unknown mode: {mode}")
"""


def _run_mode(tmp_path: Path, mode: str):
    dylib = ensure_built()
    out = tmp_path / f"e7_{mode}.jsonl"
    env = recorder_env(out, os.environ.copy(), dylib=dylib, snapshot=True)
    res = subprocess.run(
        [sys.executable, "-c", _E7_SCRIPT, mode],
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert res.returncode == 0, (mode, res.stdout, res.stderr)
    v = validate(str(out))
    assert not v.problems and not v.gaps, (mode, v.problems, v.gaps)
    ds = load_jsonl(str(out))
    pipe = run_pipeline(ds, out, Options(gpu=False, sem=True, hazard=True, preview=True, workers=1))
    return [f for f in pipe.findings if f.kind == "dispatch-race"]


@pytest.mark.gpu
@pytest.mark.parametrize(
    "mode, expected_tier, expected_rel",
    [
        ("concurrent_no_barrier_buggy", "suspect", "concurrent-encoder"),
        ("concurrent_buf_barrier_only_buggy", "suspect", "concurrent-encoder-partial-barrier"),
        ("concurrent_tex_barrier_fixed", None, None),
        ("concurrent_res_barrier_fixed", None, None),
        ("concurrent_read_read_clean", None, None),
        ("concurrent_tex_view_no_barrier_buggy", "suspect", "concurrent-encoder"),
        ("concurrent_tex_view_res_barrier_fixed", None, None),
        ("cross_cb_untracked_buggy", "suspect", "cross-command-buffer"),
        ("cross_cb_untracked_event_fixed", None, None),
        ("cross_cb_tracked_clean", None, None),
        ("blit_to_tex_buggy", "suspect", "cross-command-buffer"),
        ("blit_to_tex_event_fixed", None, None),
    ],
)
def test_e7_cross_dispatch_texture_hazards(
    tmp_path: Path, mode: str, expected_tier: str | None, expected_rel: str | None
):
    """Cross-dispatch MTLTexture hazards respect MTLBarrierScopeTextures, resource barriers, and AIR texture modes."""
    races = _run_mode(tmp_path, mode)
    if expected_tier is None:
        assert races == [], [(r.tier, r.details.get("relation"), r.message) for r in races]
    else:
        assert races, f"expected {expected_tier} dispatch-race for {mode}"
        assert any(
            r.tier == expected_tier and r.details.get("relation") == expected_rel and "MTLTexture" in r.message
            for r in races
        ), [(r.tier, r.details.get("relation"), r.message) for r in races]
