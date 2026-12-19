"""Tests for buffer-backed texture and texture-blit cross-dispatch hazards."""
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

_TEX_BLIT_SCRIPT = """
import sys
import Metal

mode = sys.argv[1]
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void write_buf(device float* a [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    a[i] = float(i + 1u);
}
kernel void read_buf(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    out[i] = a[i];
}
kernel void read_tex(texture2d<float, access::read> t [[texture(0)]], device float* out [[buffer(0)]],
                     uint2 p [[thread_position_in_grid]]) {
    out[p.y * 8u + p.x] = t.read(p).x;
}
kernel void write_tex(texture2d<float, access::write> t [[texture(0)]],
                      uint2 p [[thread_position_in_grid]]) {
    t.write(float4(float(p.y * 8u + p.x), 0.0f, 0.0f, 1.0f), p);
}
'''

dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
p_wb, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("write_buf"), None)
assert p_wb is not None, err
p_rb, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("read_buf"), None)
assert p_rb is not None, err
p_rt, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("read_tex"), None)
assert p_rt is not None, err
p_wt, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("write_tex"), None)
assert p_wt is not None, err

q = dev.newCommandQueue()
untracked = Metal.MTLResourceStorageModeShared | Metal.MTLResourceHazardTrackingModeUntracked
b = dev.newBufferWithLength_options_(4096, untracked)
b_src = dev.newBufferWithLength_options_(4096, untracked)
out = dev.newBufferWithLength_options_(4096, Metal.MTLResourceStorageModeShared)
b.contents().as_buffer(4096)[:] = b"\\x00" * 4096
b_src.contents().as_buffer(4096)[:] = b"\\x01" * 4096

td = Metal.MTLTextureDescriptor.texture2DDescriptorWithPixelFormat_width_height_mipmapped_(
    Metal.MTLPixelFormatR32Float, 8, 8, False
)
td.setUsage_(Metal.MTLTextureUsageShaderRead | Metal.MTLTextureUsageShaderWrite)
td.setStorageMode_(Metal.MTLStorageModeShared)
td.setHazardTrackingMode_(Metal.MTLHazardTrackingModeUntracked)
bpr = max(32, dev.minimumLinearTextureAlignmentForPixelFormat_(Metal.MTLPixelFormatR32Float))
tex = b.newTextureWithDescriptor_offset_bytesPerRow_(td, 0, bpr)
tex_src = b_src.newTextureWithDescriptor_offset_bytesPerRow_(td, 0, bpr)
assert tex is not None and tex_src is not None

g1 = Metal.MTLSizeMake(64, 1, 1)
tg1 = Metal.MTLSizeMake(64, 1, 1)
g2 = Metal.MTLSizeMake(8, 8, 1)
tg2 = Metal.MTLSizeMake(8, 8, 1)

if mode in ("buf_write_tex_read_buggy", "buf_write_tex_read_barrier"):
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoderWithDispatchType_(Metal.MTLDispatchTypeConcurrent)
    enc.setComputePipelineState_(p_wb)
    enc.setBuffer_offset_atIndex_(b, 0, 0)
    enc.dispatchThreads_threadsPerThreadgroup_(g1, tg1)
    if mode.endswith("_barrier"):
        enc.memoryBarrierWithScope_(Metal.MTLBarrierScopeBuffers | Metal.MTLBarrierScopeTextures)
    enc.setComputePipelineState_(p_rt)
    enc.setTexture_atIndex_(tex, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 0)
    enc.dispatchThreads_threadsPerThreadgroup_(g2, tg2)
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
elif mode == "buf_read_tex_read_clean":
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoderWithDispatchType_(Metal.MTLDispatchTypeConcurrent)
    enc.setComputePipelineState_(p_rb)
    enc.setBuffer_offset_atIndex_(b, 0, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 1)
    enc.dispatchThreads_threadsPerThreadgroup_(g1, tg1)
    enc.setComputePipelineState_(p_rt)
    enc.setTexture_atIndex_(tex, 0)
    enc.setBuffer_offset_atIndex_(out, 1024, 0)
    enc.dispatchThreads_threadsPerThreadgroup_(g2, tg2)
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
elif mode in ("tex_write_buf_read_buggy", "tex_write_buf_read_barrier"):
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoderWithDispatchType_(Metal.MTLDispatchTypeConcurrent)
    enc.setComputePipelineState_(p_wt)
    enc.setTexture_atIndex_(tex, 0)
    enc.dispatchThreads_threadsPerThreadgroup_(g2, tg2)
    if mode.endswith("_barrier"):
        enc.memoryBarrierWithScope_(Metal.MTLBarrierScopeBuffers | Metal.MTLBarrierScopeTextures)
    enc.setComputePipelineState_(p_rb)
    enc.setBuffer_offset_atIndex_(b, 0, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 1)
    enc.dispatchThreads_threadsPerThreadgroup_(g1, tg1)
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
elif mode in ("blit_buf_to_tex_buggy", "blit_buf_to_tex_ordered"):
    ev = dev.newEvent()
    cb1 = q.commandBuffer()
    be = cb1.blitCommandEncoder()
    be.copyFromBuffer_sourceOffset_sourceBytesPerRow_sourceBytesPerImage_sourceSize_toTexture_destinationSlice_destinationLevel_destinationOrigin_(
        b_src, 0, bpr, bpr * 8, Metal.MTLSizeMake(8, 8, 1), tex, 0, 0, Metal.MTLOriginMake(0, 0, 0)
    )
    be.endEncoding()
    if mode.endswith("_ordered"):
        cb1.encodeSignalEvent_value_(ev, 1)
    cb2 = q.commandBuffer()
    if mode.endswith("_ordered"):
        cb2.encodeWaitForEvent_value_(ev, 1)
    ce = cb2.computeCommandEncoder()
    ce.setComputePipelineState_(p_rb)
    ce.setBuffer_offset_atIndex_(b, 0, 0)
    ce.setBuffer_offset_atIndex_(out, 0, 1)
    ce.dispatchThreads_threadsPerThreadgroup_(g1, tg1)
    ce.endEncoding()
    cb1.commit()
    cb2.commit()
    cb1.waitUntilCompleted()
    cb2.waitUntilCompleted()
elif mode in ("compute_write_blit_tex_to_buf_buggy", "compute_write_blit_tex_to_buf_ordered"):
    ev = dev.newEvent()
    cb1 = q.commandBuffer()
    ce = cb1.computeCommandEncoder()
    ce.setComputePipelineState_(p_wb)
    ce.setBuffer_offset_atIndex_(b, 0, 0)
    ce.dispatchThreads_threadsPerThreadgroup_(g1, tg1)
    ce.endEncoding()
    if mode.endswith("_ordered"):
        cb1.encodeSignalEvent_value_(ev, 1)
    cb2 = q.commandBuffer()
    if mode.endswith("_ordered"):
        cb2.encodeWaitForEvent_value_(ev, 1)
    be = cb2.blitCommandEncoder()
    be.copyFromTexture_sourceSlice_sourceLevel_sourceOrigin_sourceSize_toBuffer_destinationOffset_destinationBytesPerRow_destinationBytesPerImage_(
        tex, 0, 0, Metal.MTLOriginMake(0, 0, 0), Metal.MTLSizeMake(8, 8, 1), out, 0, bpr, bpr * 8
    )
    be.endEncoding()
    cb1.commit()
    cb2.commit()
    cb1.waitUntilCompleted()
    cb2.waitUntilCompleted()
elif mode in ("blit_tex_to_tex_buggy", "blit_tex_to_tex_ordered"):
    ev = dev.newEvent()
    cb1 = q.commandBuffer()
    be = cb1.blitCommandEncoder()
    be.copyFromTexture_sourceSlice_sourceLevel_sourceOrigin_sourceSize_toTexture_destinationSlice_destinationLevel_destinationOrigin_(
        tex_src, 0, 0, Metal.MTLOriginMake(0, 0, 0), Metal.MTLSizeMake(8, 8, 1),
        tex, 0, 0, Metal.MTLOriginMake(0, 0, 0)
    )
    be.endEncoding()
    if mode.endswith("_ordered"):
        cb1.encodeSignalEvent_value_(ev, 1)
    cb2 = q.commandBuffer()
    if mode.endswith("_ordered"):
        cb2.encodeWaitForEvent_value_(ev, 1)
    ce = cb2.computeCommandEncoder()
    ce.setComputePipelineState_(p_rb)
    ce.setBuffer_offset_atIndex_(b, 0, 0)
    ce.setBuffer_offset_atIndex_(out, 0, 1)
    ce.dispatchThreads_threadsPerThreadgroup_(g1, tg1)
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
    out = tmp_path / f"e5_{mode}.jsonl"
    env = recorder_env(out, os.environ.copy(), dylib=dylib, snapshot=True)
    res = subprocess.run(
        [sys.executable, "-c", _TEX_BLIT_SCRIPT, mode],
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
    "mode, expected_tier",
    [
        ("buf_write_tex_read_buggy", "definite"),
        ("buf_write_tex_read_barrier", None),
        ("buf_read_tex_read_clean", None),
        ("tex_write_buf_read_buggy", "suspect"),
        ("tex_write_buf_read_barrier", None),
        ("blit_buf_to_tex_buggy", "suspect"),
        ("blit_buf_to_tex_ordered", None),
        ("compute_write_blit_tex_to_buf_buggy", "definite"),
        ("compute_write_blit_tex_to_buf_ordered", None),
        ("blit_tex_to_tex_buggy", "suspect"),
        ("blit_tex_to_tex_ordered", None),
    ],
)
def test_e5_buffer_backed_texture_and_blit_hazards(tmp_path: Path, mode: str, expected_tier: str | None):
    """Buffer-backed texture compute/blit hazards produce definite races when unordered and 0 when ordered."""
    races = _run_mode(tmp_path, mode)
    if expected_tier is None:
        assert races == [], [(r.tier, r.message) for r in races]
    else:
        assert races, f"expected {expected_tier} dispatch-race for {mode}"
        assert any(r.tier == expected_tier for r in races), [(r.tier, r.message) for r in races]
