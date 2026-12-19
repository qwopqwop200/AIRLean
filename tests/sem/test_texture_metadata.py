"""GPU tests for full MTLTexture view, swizzle, mip-level, heap, and buffer-backed metadata."""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.analyze import Options, run_pipeline
from airlean.dispatch import load_jsonl
from airlean.record.recorder import ensure_built, recorder_env
from airlean.record.validate import validate

_TEX_META_SCRIPT = """
import Metal

SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void touch_tex(texture2d<float, access::read> t0 [[texture(0)]],
                      texture2d<uint, access::read> t1 [[texture(1)]],
                      texture2d<float, access::read> t2 [[texture(2)]],
                      texture2d<float, access::read> t3 [[texture(3)]],
                      device float* out [[buffer(0)]],
                      uint i [[thread_position_in_grid]]) {
    if (i == 0) {
        out[0] = t0.read(uint2(0, 0)).x + float(t1.read(uint2(0, 0)).x)
               + t2.read(uint2(0, 0)).x + t3.read(uint2(0, 0)).x;
    }
}
'''

dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
pso, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("touch_tex"), None)
assert pso is not None, err

# 0) Buffer-backed texture + 1) Swizzled/reinterpreted view of that buffer-backed texture
align = dev.minimumLinearTextureAlignmentForPixelFormat_(Metal.MTLPixelFormatRGBA8Unorm)
bpr = ((4 * 4 + align - 1) // align) * align
backing = dev.newBufferWithLength_options_(bpr * 4 + align, Metal.MTLResourceStorageModeShared)
td0 = Metal.MTLTextureDescriptor.texture2DDescriptorWithPixelFormat_width_height_mipmapped_(
    Metal.MTLPixelFormatRGBA8Unorm, 4, 4, False
)
td0.setStorageMode_(Metal.MTLStorageModeShared)
td0.setUsage_(Metal.MTLTextureUsageShaderRead | Metal.MTLTextureUsagePixelFormatView)
t0 = backing.newTextureWithDescriptor_offset_bytesPerRow_(td0, align, bpr)
assert t0 is not None

sw = Metal.MTLTextureSwizzleChannelsMake(
    Metal.MTLTextureSwizzleBlue,
    Metal.MTLTextureSwizzleGreen,
    Metal.MTLTextureSwizzleRed,
    Metal.MTLTextureSwizzleOne,
)
t1 = t0.newTextureViewWithPixelFormat_textureType_levels_slices_swizzle_(
    Metal.MTLPixelFormatRGBA8Uint, Metal.MTLTextureType2D, (0, 1), (0, 1), sw
)
assert t1 is not None

# 2) Mipmapped 2D array texture -> view of mip 1, slice 2 -> view-of-view (+1 mip, +1 slice => base 2, 3)
td_arr = Metal.MTLTextureDescriptor.new()
td_arr.setTextureType_(Metal.MTLTextureType2DArray)
td_arr.setPixelFormat_(Metal.MTLPixelFormatRGBA8Unorm)
td_arr.setWidth_(16)
td_arr.setHeight_(16)
td_arr.setMipmapLevelCount_(4)
td_arr.setArrayLength_(5)
td_arr.setStorageMode_(Metal.MTLStorageModePrivate)
td_arr.setUsage_(Metal.MTLTextureUsageShaderRead | Metal.MTLTextureUsagePixelFormatView)
root_arr = dev.newTextureWithDescriptor_(td_arr)
assert root_arr is not None
v1 = root_arr.newTextureViewWithPixelFormat_textureType_levels_slices_(
    Metal.MTLPixelFormatRGBA8Unorm, Metal.MTLTextureType2DArray, (1, 3), (2, 3)
)
assert v1 is not None
t2 = v1.newTextureViewWithPixelFormat_textureType_levels_slices_(
    Metal.MTLPixelFormatRGBA8Unorm, Metal.MTLTextureType2D, (1, 1), (1, 1)
)
assert t2 is not None

# 3) Heap-allocated texture (untracked by default on heap)
hd = Metal.MTLHeapDescriptor.new()
hd.setSize_(65536)
hd.setStorageMode_(Metal.MTLStorageModePrivate)
heap = dev.newHeapWithDescriptor_(hd)
assert heap is not None
td_heap = Metal.MTLTextureDescriptor.texture2DDescriptorWithPixelFormat_width_height_mipmapped_(
    Metal.MTLPixelFormatRGBA8Unorm, 8, 8, False
)
td_heap.setStorageMode_(Metal.MTLStorageModePrivate)
td_heap.setUsage_(Metal.MTLTextureUsageShaderRead)
t3 = heap.newTextureWithDescriptor_(td_heap)
assert t3 is not None

out_buf = dev.newBufferWithLength_options_(64, Metal.MTLResourceStorageModeShared)
q = dev.newCommandQueue()
cb = q.commandBuffer()
enc = cb.computeCommandEncoder()
enc.setComputePipelineState_(pso)
enc.setTexture_atIndex_(t0, 0)
enc.setTexture_atIndex_(t1, 1)
enc.setTexture_atIndex_(t2, 2)
enc.setTexture_atIndex_(t3, 3)
enc.setBuffer_offset_atIndex_(out_buf, 0, 0)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(1, 1, 1), Metal.MTLSizeMake(1, 1, 1))
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
"""


@pytest.mark.gpu
def test_texture_view_swizzle_mip_buffer_and_heap_metadata(tmp_path: Path):
    """Recorder emits full texture view, swizzle, base mip/slice, buffer-backed, and heap metadata."""
    dylib = ensure_built()
    out = tmp_path / "tex_meta.jsonl"
    env = recorder_env(out, os.environ.copy(), dylib=dylib, snapshot=True)

    res = subprocess.run(
        [sys.executable, "-c", _TEX_META_SCRIPT],
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert res.returncode == 0, (res.stdout, res.stderr)
    v = validate(str(out))
    assert not v.problems and not v.gaps, (v.problems, v.gaps)

    ds = load_jsonl(str(out))
    assert len(ds) == 1
    texs = {t["index"]: t for t in (ds[0].extra or {}).get("textures") or ()}
    assert set(texs) == {0, 1, 2, 3}

    evs = [json.loads(l) for l in Path(f"{out}.events.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
    buf_uids = {e["buf"]: e["uid"] for e in evs if e.get("ev") == "buffer"}

    # Texture 0: buffer-backed base texture
    t0 = texs[0]
    assert t0["uid"] > 0
    assert "is_view" not in t0
    assert "swizzle" not in t0
    assert t0["buffer"] in buf_uids
    assert t0["buffer_uid"] == buf_uids[t0["buffer"]]
    assert t0["buffer_offset"] > 0
    assert t0["bytes_per_row"] > 0
    assert t0["buffer_length"] > t0["buffer_offset"]
    assert t0["hazard"] == "tracked"

    # Texture 1: swizzled + reinterpreted view of buffer-backed texture 0
    t1 = texs[1]
    assert t1["uid"] > 0 and t1["uid"] != t0["uid"]
    assert t1["is_view"] is True
    assert t1["parent_uid"] == t0["uid"]
    assert t1["root_uid"] == t0["uid"]
    assert t1["parent_relative_level"] == 0
    assert t1["parent_relative_slice"] == 0
    assert t1["base_level"] == 0
    assert t1["base_slice"] == 0
    assert t1["root_pixel_format"] == t0["pixel_format"]
    assert t1["swizzle"] == [4, 3, 2, 1]  # B, G, R, One (MTLTextureSwizzle: Zero=0,One=1,Red=2,Green=3,Blue=4,Alpha=5)
    # Buffer-backed metadata is preserved through parentTexture!
    assert t1["buffer"] == t0["buffer"]
    assert t1["buffer_uid"] == t0["buffer_uid"]
    assert t1["buffer_offset"] == t0["buffer_offset"]
    assert t1["bytes_per_row"] == t0["bytes_per_row"]
    assert t1["buffer_length"] == t0["buffer_length"]

    # Texture 2: view-of-view on mipmapped 2D array (parent_rel 1,1; cumulative base 2,3; root_type=2DArray=3)
    t2 = texs[2]
    assert t2["is_view"] is True
    assert t2["parent_relative_level"] == 1
    assert t2["parent_relative_slice"] == 1
    assert t2["base_level"] == 2
    assert t2["base_slice"] == 3
    assert t2["parent_uid"] != t2["root_uid"]
    assert t2["root_type"] == 3  # MTLTextureType2DArray

    # Texture 3: heap-allocated texture
    t3 = texs[3]
    assert t3["heap"] > 0
    assert isinstance(t3["heap_offset"], int)
    assert t3["aliasable"] is False
    assert t3["hazard"] == "untracked"

    # Pipeline analysis must run cleanly with zero false positives on swizzled/view textures
    pipe = run_pipeline(ds, out, Options(gpu=False, sem=True, hazard=True, workers=1))
    assert [f for f in pipe.findings if f.tier in ("confirmed", "definite")] == [], pipe.findings
