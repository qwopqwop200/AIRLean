"""GPU tests for MTLIOCommandBuffer hooks (loadTexture, copyStatusToBuffer, wait/signalEvent, g_live_cbs)."""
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

_MTLIO_SCRIPT = """
import struct, sys
import Foundation
import Metal

mode = sys.argv[1]  # "buggy", "fixed_event", "fixed_wait", "textures"
data_path = sys.argv[2]

SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void consume(device const uint* data [[buffer(0)]],
                    device const ulong* st [[buffer(1)]],
                    device uint* out [[buffer(2)]],
                    uint i [[thread_position_in_grid]]) {
    if (i < 4) out[i] = data[i] + uint(st[0] & 0xfful);
}
'''

dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
pso, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("consume"), None)
assert pso is not None, err

io_desc = Metal.MTLIOCommandQueueDescriptor.new()
io_desc.setType_(Metal.MTLIOCommandQueueTypeSerial)
io_q, err = dev.newIOCommandQueueWithDescriptor_error_(io_desc, None)
assert io_q is not None, err

url = Foundation.NSURL.fileURLWithPath_(data_path)
handle, err = dev.newIOHandleWithURL_error_(url, None)
assert handle is not None, err

q = dev.newCommandQueue()
data_buf = dev.newBufferWithLength_options_(256, Metal.MTLResourceStorageModeShared)
st_buf = dev.newBufferWithLength_options_(64, Metal.MTLResourceStorageModeShared)
out_buf = dev.newBufferWithLength_options_(256, Metal.MTLResourceStorageModeShared)

if mode in ("buggy", "fixed_event", "fixed_wait"):
    ev = dev.newSharedEvent()
    ev0 = dev.newSharedEvent()
    ev0.setSignaledValue_(1)

    io_cb = io_q.commandBuffer()
    io_cb.waitForEvent_value_(ev0, 1)
    io_cb.loadBuffer_offset_size_sourceHandle_sourceHandleOffset_(data_buf, 0, 256, handle, 0)
    io_cb.addBarrier()
    io_cb.copyStatusToBuffer_offset_(st_buf, 0)
    if mode == "fixed_event":
        io_cb.signalEvent_value_(ev, 1)
    io_cb.commit()
    if mode == "fixed_wait":
        io_cb.waitUntilCompleted()

    cb = q.commandBuffer()
    if mode == "fixed_event":
        cb.encodeWaitForEvent_value_(ev, 1)
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(pso)
    enc.setBuffer_offset_atIndex_(data_buf, 0, 0)
    enc.setBuffer_offset_atIndex_(st_buf, 0, 1)
    enc.setBuffer_offset_atIndex_(out_buf, 0, 2)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(4, 1, 1), Metal.MTLSizeMake(4, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
    if mode != "fixed_wait":
        io_cb.waitUntilCompleted()
elif mode == "textures":
    # 1) Buffer-backed 2D texture
    align = dev.minimumLinearTextureAlignmentForPixelFormat_(Metal.MTLPixelFormatRGBA8Unorm)
    bpr = ((4 * 4 + align - 1) // align) * align
    backing = dev.newBufferWithLength_options_(bpr * 4, Metal.MTLResourceStorageModeShared)
    td_buf = Metal.MTLTextureDescriptor.texture2DDescriptorWithPixelFormat_width_height_mipmapped_(
        Metal.MTLPixelFormatRGBA8Unorm, 4, 4, False
    )
    td_buf.setStorageMode_(Metal.MTLStorageModeShared)
    td_buf.setUsage_(Metal.MTLTextureUsageShaderRead | Metal.MTLTextureUsageShaderWrite)
    tex_buf = backing.newTextureWithDescriptor_offset_bytesPerRow_(td_buf, 0, bpr)
    assert tex_buf is not None

    # 2) Regular non-buffer-backed 2D texture
    td_reg = Metal.MTLTextureDescriptor.texture2DDescriptorWithPixelFormat_width_height_mipmapped_(
        Metal.MTLPixelFormatRGBA8Unorm, 4, 4, False
    )
    td_reg.setStorageMode_(Metal.MTLStorageModeShared)
    tex_reg = dev.newTextureWithDescriptor_(td_reg)
    assert tex_reg is not None

    io_cb = io_q.commandBuffer()
    io_cb.loadTexture_slice_level_size_sourceBytesPerRow_sourceBytesPerImage_destinationOrigin_sourceHandle_sourceHandleOffset_(
        tex_buf, 0, 0, Metal.MTLSizeMake(4, 4, 1), bpr, bpr * 4, Metal.MTLOriginMake(0, 0, 0), handle, 0
    )
    io_cb.loadTexture_slice_level_size_sourceBytesPerRow_sourceBytesPerImage_destinationOrigin_sourceHandle_sourceHandleOffset_(
        tex_reg, 0, 0, Metal.MTLSizeMake(4, 4, 1), 16, 64, Metal.MTLOriginMake(0, 0, 0), handle, 0
    )
    io_cb.commit()
    io_cb.waitUntilCompleted()
"""


def _run_io(tmp_path: Path, mode: str) -> Path:
    dylib = ensure_built()
    payload = tmp_path / "payload.bin"
    if not payload.exists():
        payload.write_bytes(bytes(range(256)) * 64)
    out = tmp_path / f"io_{mode}.jsonl"
    env = recorder_env(out, os.environ.copy(), dylib=dylib, snapshot=True)
    res = subprocess.run(
        [sys.executable, "-c", _MTLIO_SCRIPT, mode, str(payload)],
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert res.returncode == 0, (mode, res.stdout, res.stderr)
    return out


def _events(rec: Path) -> list[dict]:
    return [json.loads(l) for l in Path(f"{rec}.events.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]


@pytest.mark.gpu
def test_mtlio_buggy_vs_fixed_event_and_wait_sync(tmp_path: Path):
    """Unsynchronized IO loadBuffer/copyStatusToBuffer vs compute flags a race; event/wait sync is clean."""
    # Buggy: no event or host wait between IO CB and compute CB
    rec_bug = _run_io(tmp_path, "buggy")
    v = validate(str(rec_bug))
    assert not v.problems and not v.gaps, (v.problems, v.gaps)
    evs_bug = _events(rec_bug)
    assert any(e.get("ev") == "cb" and e.get("io") == 1 for e in evs_bug)
    io_blits = [e for e in evs_bug if e.get("ev") == "blit" and e.get("io") is True]
    assert len(io_blits) == 2, f"expected loadBuffer + copyStatusToBuffer blits, got {io_blits}"
    assert any(e.get("ev") == "wait" for e in evs_bug), "expected waitForEvent:value: event"
    assert any(e.get("ev") == "barrier" for e in evs_bug), "expected addBarrier event"
    assert any(e.get("ev") == "host_wait" for e in evs_bug), "expected waitUntilCompleted host_wait event"

    res_bug = run_pipeline(
        load_jsonl(str(rec_bug)),
        rec_bug,
        Options(gpu=False, sem=True, hazard=True, preview=True),
    )
    races_bug = [f for f in res_bug.findings if f.kind == "dispatch-race"]
    assert len(races_bug) >= 1, f"expected dispatch-race for unsynchronized IO->compute, got {res_bug.findings}"

    # Fixed via signalEvent: + encodeWaitForEvent:
    rec_ev = _run_io(tmp_path, "fixed_event")
    v = validate(str(rec_ev))
    assert not v.problems and not v.gaps, (v.problems, v.gaps)
    evs_ev = _events(rec_ev)
    assert any(e.get("ev") == "signal" for e in evs_ev), "expected signalEvent:value: event"
    res_ev = run_pipeline(
        load_jsonl(str(rec_ev)),
        rec_ev,
        Options(gpu=False, sem=True, hazard=True, preview=True),
    )
    assert not [f for f in res_ev.findings if f.kind == "dispatch-race"], res_ev.findings
    assert not [f for f in res_ev.findings if f.kind == "use-after-free"], res_ev.findings

    # Fixed via waitUntilCompleted before compute
    rec_wait = _run_io(tmp_path, "fixed_wait")
    v = validate(str(rec_wait))
    assert not v.problems and not v.gaps, (v.problems, v.gaps)
    res_wait = run_pipeline(
        load_jsonl(str(rec_wait)),
        rec_wait,
        Options(gpu=False, sem=True, hazard=True, preview=True),
    )
    assert not [f for f in res_wait.findings if f.kind == "dispatch-race"], res_wait.findings
    assert not [f for f in res_wait.findings if f.kind == "use-after-free"], res_wait.findings


@pytest.mark.gpu
def test_mtlio_load_texture_buffer_backed_and_opaque(tmp_path: Path):
    """loadTexture: emits a blit on buffer-backed textures and opaque_pass(io_texture) on regular textures."""
    rec = _run_io(tmp_path, "textures")
    v = validate(str(rec))
    assert not v.problems and not v.gaps, (v.problems, v.gaps)
    evs = _events(rec)
    assert any(e.get("ev") == "blit" and e.get("io") is True for e in evs), evs
    assert any(e.get("ev") == "opaque_pass" and e.get("kind") == "io_texture" for e in evs), evs
