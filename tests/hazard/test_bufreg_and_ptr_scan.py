"""Tests for interval-tree g_bufreg, aliased GPU pointer discovery, and private arg-buffer reporting."""
from __future__ import annotations

import os
import subprocess
import sys
import time
from pathlib import Path
from types import SimpleNamespace

import pytest

from airlean.analyze import Options, run_pipeline
from airlean.dispatch import Dispatch, load_jsonl
from airlean.lean.stageb import _unresolved
from airlean.record.recorder import ensure_built, recorder_env
from airlean.record.validate import validate

_ALIAS_SCRIPT = """
import gc, struct, sys
import Metal

mode = sys.argv[1]
SRC = '''
#include <metal_stdlib>
using namespace metal;
struct Args { device const float* src; };
kernel void through(constant Args& a [[buffer(0)]], device float* out [[buffer(1)]],
                    uint i [[thread_position_in_grid]]) {
    out[i] = a.src[i] + 1.0f;
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
p, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("through"), None)
assert p is not None, err

N = 64
hd = Metal.MTLHeapDescriptor.new()
hd.setType_(Metal.MTLHeapTypePlacement)
hd.setStorageMode_(Metal.MTLStorageModeShared)
hd.setHazardTrackingMode_(Metal.MTLHazardTrackingModeTracked)
hd.setSize_(65536)
heap = dev.newHeapWithDescriptor_(hd)
assert heap is not None

b1 = heap.newBufferWithLength_options_offset_(4096, Metal.MTLResourceStorageModeShared, 0)
b2 = heap.newBufferWithLength_options_offset_(4096, Metal.MTLResourceStorageModeShared, 0)
assert b1 is not None and b2 is not None
assert b1.gpuAddress() == b2.gpuAddress(), (hex(b1.gpuAddress()), hex(b2.gpuAddress()))
b1.contents().as_buffer(N * 4)[:] = struct.pack(f"<{N}f", *range(N))
out = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
q = dev.newCommandQueue()

if mode == "dealloc_sibling":
    addr = b1.gpuAddress()
    del b2
    gc.collect()
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(p)
    enc.setBytes_length_atIndex_(struct.pack("<Q", addr), 8, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 1)
    enc.useResource_usage_(b1, Metal.MTLResourceUsageRead)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(N, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
else:
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(p)
    enc.setBytes_length_atIndex_(struct.pack("<Q", b2.gpuAddress()), 8, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 1)
    if mode == "resident_b2_only":
        enc.useResource_usage_(b2, Metal.MTLResourceUsageRead)
    elif mode == "resident_heap":
        enc.useHeap_(heap)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(N, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
"""

_SCALE_SCRIPT = """
import gc, struct
import Metal

SRC = '''
#include <metal_stdlib>
using namespace metal;
struct Ptrs { device const float* p[8]; };
kernel void sum8(constant Ptrs& a [[buffer(0)]], device float* out [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) {
    float s = 0.0f;
    for (int k = 0; k < 8; k++) s += a.p[k][i];
    out[i] = s;
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
p, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("sum8"), None)
assert p is not None, err

giant = dev.newBufferWithLength_options_(1 << 20, Metal.MTLResourceStorageModeShared)
bufs = [dev.newBufferWithLength_options_(4096, Metal.MTLResourceStorageModeShared) for _ in range(1500)]
# Free half to trigger dead-entry tombstoning and compaction rebuild.
kept = bufs[::2]
del bufs
gc.collect()
targets = [giant] + [kept[i] for i in (0, 100, 250, 400, 550, 700, len(kept) - 1)]
for t in targets:
    t.contents().as_buffer(16)[:] = struct.pack("<4f", 1.0, 2.0, 3.0, 4.0)
out = dev.newBufferWithLength_options_(16, Metal.MTLResourceStorageModeShared)
q = dev.newCommandQueue()
payload = struct.pack("<8Q", *[t.gpuAddress() for t in targets])
for _ in range(25):
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(p)
    enc.setBytes_length_atIndex_(payload, len(payload), 0)
    enc.setBuffer_offset_atIndex_(out, 0, 1)
    for t in targets:
        enc.useResource_usage_(t, Metal.MTLResourceUsageRead)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(4, 1, 1), Metal.MTLSizeMake(4, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
"""

_PRIV_ARG_SCRIPT = """
import struct, sys
import Metal

mode = sys.argv[1]
SRC = '''
#include <metal_stdlib>
using namespace metal;
struct Args { device const float* src; };
kernel void through(constant Args& a [[buffer(0)]], device float* out [[buffer(1)]],
                    uint i [[thread_position_in_grid]]) {
    out[i] = a.src[i] + 1.0f;
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
p, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("through"), None)
assert p is not None, err

N = 32
src = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
src.contents().as_buffer(N * 4)[:] = struct.pack(f"<{N}f", *range(N))
out = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
stage = dev.newBufferWithLength_options_(16, Metal.MTLResourceStorageModeShared)
stage.contents().as_buffer(8)[:] = struct.pack("<Q", src.gpuAddress())
priv_arg = dev.newBufferWithLength_options_(16, Metal.MTLResourceStorageModePrivate)

q = dev.newCommandQueue()
if mode == "dirty_same_cb":
    cb = q.commandBuffer()
    be = cb.blitCommandEncoder()
    be.copyFromBuffer_sourceOffset_toBuffer_destinationOffset_size_(stage, 0, priv_arg, 0, 16)
    be.endEncoding()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(p)
    enc.setBuffer_offset_atIndex_(priv_arg, 0, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 1)
    enc.useResource_usage_(src, Metal.MTLResourceUsageRead)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(N, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
else:
    cb0 = q.commandBuffer()
    be = cb0.blitCommandEncoder()
    be.copyFromBuffer_sourceOffset_toBuffer_destinationOffset_size_(stage, 0, priv_arg, 0, 16)
    be.endEncoding()
    cb0.commit()
    cb0.waitUntilCompleted()

    cb1 = q.commandBuffer()
    enc = cb1.computeCommandEncoder()
    enc.setComputePipelineState_(p)
    enc.setBuffer_offset_atIndex_(priv_arg, 0, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 1)
    enc.useResource_usage_(src, Metal.MTLResourceUsageRead)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(N, 1, 1))
    enc.endEncoding()
    cb1.commit()
    cb1.waitUntilCompleted()
"""


def _record(tmp_path: Path, name: str, script: str, args: list[str] | None = None,
            extra_env: dict[str, str] | None = None) -> Path:
    ensure_built()
    rec = tmp_path / f"{name}.jsonl"
    env = recorder_env(rec, os.environ, snapshot=True)
    if extra_env:
        env.update(extra_env)
    cmd = [sys.executable, "-c", script, *(args or [])]
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=60)
    assert proc.returncode == 0, f"child failed:\nstdout={proc.stdout}\nstderr={proc.stderr}"
    return rec


@pytest.mark.gpu
def test_placement_heap_aliases_discovered_without_fp(tmp_path: Path):
    rec = _record(tmp_path, "alias_b2", _ALIAS_SCRIPT, ["resident_b2_only"])
    v = validate(str(rec))
    assert not v.problems, v.problems
    ds = load_jsonl(rec)
    assert len(ds) == 1
    d = ds[0]
    assert len(d.pointer_fixups) == 1
    fx = d.pointer_fixups[0]
    aliases = fx.get("aliases") or []
    assert len(aliases) == 1, f"expected 1 aliased buffer at same gpuAddress, got {fx}"
    assert aliases[0]["target"] != fx["target"]
    assert aliases[0]["target_offset"] == 0
    res_by_id = {r.buffer_id: r for r in d.resources}
    assert fx["target"] in res_by_id
    assert aliases[0]["target"] in res_by_id
    assert res_by_id[fx["target"]].extra.get("resident") == "use"
    assert res_by_id[aliases[0]["target"]].extra.get("resident") == "alias"

    res = run_pipeline(ds, rec, Options(gpu=False, sem=True, hazard=False, preview=True, workers=1))
    nonres = [f for f in res.findings if f.kind == "non-resident"]
    assert not nonres, f"unexpected false positive non-resident on aliased heap buffer: {nonres}"


@pytest.mark.gpu
def test_placement_heap_aliases_non_resident_detected(tmp_path: Path):
    rec = _record(tmp_path, "alias_none", _ALIAS_SCRIPT, ["resident_none"])
    v = validate(str(rec))
    assert not v.problems, v.problems
    ds = load_jsonl(rec)
    assert len(ds) == 1
    d = ds[0]
    assert len(d.pointer_fixups) == 1
    fx = d.pointer_fixups[0]
    assert len(fx.get("aliases") or []) == 1
    res_by_id = {r.buffer_id: r for r in d.resources}
    assert res_by_id[fx["target"]].extra.get("resident") == "none"


@pytest.mark.gpu
def test_dealloc_aliased_sibling_preserves_live_buffer(tmp_path: Path):
    rec = _record(tmp_path, "dealloc_sib", _ALIAS_SCRIPT, ["dealloc_sibling"])
    v = validate(str(rec))
    assert not v.problems, v.problems
    ds = load_jsonl(rec)
    assert len(ds) == 1
    d = ds[0]
    assert len(d.pointer_fixups) == 1, f"live sibling lost after alias dealloc: {d.pointer_fixups}"
    assert d.pointer_fixups[0]["target_offset"] == 0


@pytest.mark.gpu
def test_interval_tree_high_scale_lookup(tmp_path: Path):
    t0 = time.monotonic()
    rec = _record(tmp_path, "scale", _SCALE_SCRIPT)
    elapsed = time.monotonic() - t0
    v = validate(str(rec))
    assert not v.problems, v.problems
    ds = load_jsonl(rec)
    assert len(ds) == 25
    for d in ds:
        assert len(d.pointer_fixups) == 8
    assert elapsed < 30.0, f"high-scale pointer scan took unexpectedly long: {elapsed:.2f}s"


@pytest.mark.gpu
def test_private_arg_buffer_unscanned_vs_snap_private(tmp_path: Path):
    # 1. Dirty private arg buffer (written by blit in the same CB): cannot be CPU-scanned at encode time.
    rec_dirty = _record(tmp_path, "priv_dirty", _PRIV_ARG_SCRIPT, ["dirty_same_cb"])
    v = validate(str(rec_dirty))
    assert not v.problems, v.problems
    ds_dirty = load_jsonl(rec_dirty)
    assert len(ds_dirty) == 1
    assert ds_dirty[0].extra.get("private_unscanned_buffers") == [0]
    assert ds_dirty[0].pointer_fixups == []

    # 2. Clean private arg buffer with MTLREC_SNAPSHOT_PRIVATE=0: explicitly marked unscanned.
    rec_off = _record(tmp_path, "priv_off", _PRIV_ARG_SCRIPT, ["clean"], extra_env={"MTLREC_SNAPSHOT_PRIVATE": "0"})
    v = validate(str(rec_off))
    assert not v.problems, v.problems
    ds_off = load_jsonl(rec_off)
    assert len(ds_off) == 1
    assert ds_off[0].extra.get("private_unscanned_buffers") == [0]
    assert ds_off[0].pointer_fixups == []

    # 3. Clean private arg buffer with MTLREC_SNAPSHOT_PRIVATE=1: scanned and pointer resolved.
    rec_snap = _record(tmp_path, "priv_snap", _PRIV_ARG_SCRIPT, ["clean"], extra_env={"MTLREC_SNAPSHOT_PRIVATE": "1"})
    v = validate(str(rec_snap))
    assert not v.problems, v.problems
    ds_snap = load_jsonl(rec_snap)
    assert len(ds_snap) == 1
    assert "private_unscanned_buffers" not in ds_snap[0].extra
    assert len(ds_snap[0].pointer_fixups) == 1
    assert ds_snap[0].pointer_fixups[0]["in"] == "buffer"
    assert ds_snap[0].pointer_fixups[0]["index"] == 0


def test_unresolved_pointer_surfaces_private_unscanned_note():
    d = Dispatch(
        kernel="k",
        extra={"private_unscanned_buffers": [0], "private_unscanned_resources": ["0xdead"]},
    )
    L = SimpleNamespace(d=d, nonres=[])
    f = _unresolved(L, "unresolved-pointer", 12, (0, 0), {"raw": [False, True], "offset": 0x100000000, "bytes": 4})
    assert f.kind == "unresolved-pointer"
    assert f.details["private_unscanned_buffers"] == [0]
    assert f.details["private_unscanned_resources"] == ["0xdead"]
    assert "MTLREC_SNAPSHOT_PRIVATE=1" in f.message
