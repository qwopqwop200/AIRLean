"""Tests for cross-object MTLHeap aliasing hazards (placement heaps, makeAliasable, tracked vs untracked)."""
from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.analyze import Options, run_pipeline
from airlean.dispatch import load_jsonl
from airlean.hazard import lean as hlean
from airlean.record.recorder import ensure_built, recorder_env
from airlean.record.validate import validate

_HEAP_ALIAS_SCRIPT = """
import struct, sys
import Metal

mode = sys.argv[1]
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void write_range(device uint* a [[buffer(0)]], constant uint& base [[buffer(1)]],
                        uint i [[thread_position_in_grid]]) {
    a[base + i] = 0x12345678u + i;
}
kernel void read_range(device const uint* b [[buffer(0)]], device uint* out [[buffer(1)]],
                       uint i [[thread_position_in_grid]]) {
    out[i] = b[i];
}
'''

dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
pw, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("write_range"), None)
assert pw is not None, err
pr, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("read_range"), None)
assert pr is not None, err
q = dev.newCommandQueue()
out = dev.newBufferWithLength_options_(2048, Metal.MTLResourceStorageModeShared)

hd = Metal.MTLHeapDescriptor.new()
hd.setSize_(65536)
hd.setStorageMode_(Metal.MTLStorageModeShared)
if mode.startswith("placement"):
    hd.setType_(Metal.MTLHeapTypePlacement)
    hd.setHazardTrackingMode_(Metal.MTLHazardTrackingModeUntracked)
    opts = Metal.MTLResourceStorageModeShared | Metal.MTLResourceHazardTrackingModeUntracked
elif mode == "auto_tracked_cross_cb":
    hd.setType_(Metal.MTLHeapTypeAutomatic)
    hd.setHazardTrackingMode_(Metal.MTLHazardTrackingModeTracked)
    opts = Metal.MTLResourceStorageModeShared | Metal.MTLResourceHazardTrackingModeTracked
else:
    hd.setType_(Metal.MTLHeapTypeAutomatic)
    hd.setHazardTrackingMode_(Metal.MTLHazardTrackingModeUntracked)
    opts = Metal.MTLResourceStorageModeShared | Metal.MTLResourceHazardTrackingModeUntracked

heap = dev.newHeapWithDescriptor_(hd)
assert heap is not None

if mode.startswith("placement"):
    b1 = heap.newBufferWithLength_options_offset_(4096, opts, 0)
    off2 = 8192 if mode == "placement_disjoint_bufs" else 2048
    b2 = heap.newBufferWithLength_options_offset_(4096, opts, off2)
    b1.contents().as_buffer(4096)[:] = b"\\x00" * 4096
    b2.contents().as_buffer(4096)[:] = b"\\x00" * 4096
    write_base = 0 if mode == "placement_overlap_disjoint_access" else 512  # uint32 index 512 == byte 2048
elif mode == "auto_no_alias_disjoint":
    b1 = heap.newBufferWithLength_options_(4096, opts)
    b2 = heap.newBufferWithLength_options_(4096, opts)
    b1.contents().as_buffer(4096)[:] = b"\\x00" * 4096
    b2.contents().as_buffer(4096)[:] = b"\\x00" * 4096
    write_base = 0
else:
    b1 = heap.newBufferWithLength_options_(4096, opts)
    b1.contents().as_buffer(4096)[:] = b"\\x00" * 4096
    b1.makeAliasable()
    b2 = heap.newBufferWithLength_options_(4096, opts)
    assert b1.gpuAddress() == b2.gpuAddress(), "expected automatic heap reuse after makeAliasable"
    write_base = 0

base_bytes = struct.pack("<I", write_base)

if mode in ("placement_cross_cb_buggy", "auto_tracked_cross_cb"):
    cb1 = q.commandBuffer()
    e1 = cb1.computeCommandEncoder()
    e1.setComputePipelineState_(pw)
    e1.setBuffer_offset_atIndex_(b1, 0, 0)
    e1.setBytes_length_atIndex_(base_bytes, 4, 1)
    e1.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(64, 1, 1), Metal.MTLSizeMake(64, 1, 1))
    e1.endEncoding()
    cb2 = q.commandBuffer()
    e2 = cb2.computeCommandEncoder()
    e2.setComputePipelineState_(pr)
    e2.setBuffer_offset_atIndex_(b2, 0, 0)
    e2.setBuffer_offset_atIndex_(out, 0, 1)
    e2.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(64, 1, 1), Metal.MTLSizeMake(64, 1, 1))
    e2.endEncoding()
    cb1.commit()
    cb2.commit()
    cb1.waitUntilCompleted()
    cb2.waitUntilCompleted()
else:
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoderWithDispatchType_(Metal.MTLDispatchTypeConcurrent)
    enc.setComputePipelineState_(pw)
    enc.setBuffer_offset_atIndex_(b1, 0, 0)
    enc.setBytes_length_atIndex_(base_bytes, 4, 1)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(64, 1, 1), Metal.MTLSizeMake(64, 1, 1))
    if mode == "placement_overlap_barrier":
        enc.memoryBarrierWithScope_(Metal.MTLBarrierScopeBuffers)
    enc.setComputePipelineState_(pr)
    enc.setBuffer_offset_atIndex_(b2, 0, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 1)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(64, 1, 1), Metal.MTLSizeMake(64, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
"""


def _run_mode(tmp_path: Path, mode: str):
    dylib = ensure_built()
    out = tmp_path / f"alias_{mode}.jsonl"
    env = recorder_env(out, os.environ.copy(), dylib=dylib, snapshot=True)
    res = subprocess.run(
        [sys.executable, "-c", _HEAP_ALIAS_SCRIPT, mode],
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
        ("placement_overlap_buggy", "definite"),
        ("placement_cross_cb_buggy", "definite"),
        ("placement_overlap_barrier", None),
        ("placement_overlap_disjoint_access", None),
        ("placement_disjoint_bufs", None),
        ("auto_aliasable_buggy", "definite"),
        ("auto_no_alias_disjoint", None),
        ("auto_tracked_cross_cb", None),
    ],
)
def test_heap_aliasing_gpu_buggy_and_fixed(tmp_path: Path, mode: str, expected_tier: str | None):
    """Verify exact physical-range heap aliasing detection and zero false positives on disjoint/ordered twins."""
    races = _run_mode(tmp_path, mode)
    if expected_tier is None:
        assert races == [], (mode, [(f.tier, f.message) for f in races])
    else:
        assert any(f.tier == expected_tier and f.details.get("alias_buffer") for f in races), (
            mode,
            [(f.tier, f.details, f.message) for f in races],
        )


def test_heap_aliasing_unknown_offset_stays_suspect():
    """Automatic heap aliasing with unknown GPU address/offset must stay SUSPECT, never DEFINITE."""
    trace = {
        "cbs": [[1, 10, 5, 6, 6, None, False]],
        "encs": [[1, 1, 1, True, True, False]],
        "ops": [[2, 1, 1, [101], 1 << 27], [3, 1, 1, [102], 1 << 27]],
        "may_write": [[2, 101]],
        "untracked": [101, 102],
        # [uid, heap_uid, heap_type=0 (automatic), gpu_addr=0 (unknown), heap_off=0, len=4096, aliasable=True, untr=True]
        "buf_ranges": [
            [101, 500, 0, 0, 0, 4096, True, True],
            [102, 500, 0, 0, 0, 4096, True, True],
        ],
        "barriers": [],
        "q_barriers": [],
        "fence_updates": [],
        "fence_waits": [],
        "signals": [],
        "waits": [],
        "q_signals": [],
        "q_waits": [],
        "host_events": [],
        "host_signals": [],
        "mlx": [],
        "icb_calls": [],
    }
    ctx = {"blits": [], "icb": [], "mtl4": False, "efault": False, "opaque": False}
    # Witness byte that would normally back RAW DEFINITE
    raw_byte = [0, 1, 0, 1, 0, 0, True, True, 1, 7, 0, 0, 1, 0, 1, 0]
    ans = hlean._run({
        "trace": trace,
        "ctx": ctx,
        "pairs": {"modes": [[2, 101, 3], [3, 102, 5]], "cap": 100, "budget": 100},
        "alias_race": [[2, 3, 101, 102, 0, 0, False, [raw_byte]]],
    })
    aps = ans["pairs"]["alias_pairs"]
    assert len(aps) == 1
    assert aps[0][5] is False  # exact = False
    assert ans["alias_race"] == [["u", "concurrent-encoder", "suspect"]]
    assert "unknown" in ans["alias_race_why"][0]
