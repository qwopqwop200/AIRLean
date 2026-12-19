"""GPU tests for Metal 4 GPU-side snapshots (compute bindings & GPU-written ICB ranges)
and Metal 4.0/4.1 compiler, sparse buffer/mapping, and tensor API hooks."""
from __future__ import annotations

import json
import os
import struct
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.dispatch import load_jsonl
from airlean.record.reader import icb_ranges
from airlean.record.recorder import ensure_built, recorder_env
from airlean.record.validate import validate

_M4_GPU_SNAP_SCRIPT = """
import struct, sys, time
import Metal

mode = sys.argv[1]  # "barrier" or "nobarrier"
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void writer(device uint* a [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    a[i] = 100u + i;
}
kernel void reader(device const uint* a [[buffer(0)]], device uint* out [[buffer(1)]],
                   uint i [[thread_position_in_grid]]) {
    out[i] = a[i] * 2u;
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
comp, err = dev.newCompilerWithDescriptor_error_(Metal.MTL4CompilerDescriptor.new(), None)
assert comp is not None, err
ld = Metal.MTL4LibraryDescriptor.new()
ld.setSource_(SRC)
lib, err = comp.newLibraryWithDescriptor_error_(ld, None)
assert lib is not None, err

def make_pso(name):
    fd = Metal.MTL4LibraryFunctionDescriptor.new()
    fd.setName_(name)
    fd.setLibrary_(lib)
    pd = Metal.MTL4ComputePipelineDescriptor.new()
    pd.setComputeFunctionDescriptor_(fd)
    p, err = comp.newComputePipelineStateWithDescriptor_compilerTaskOptions_error_(pd, None, None)
    assert p is not None, err
    return p

pw, pr = make_pso("writer"), make_pso("reader")
N = 64
buf = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
buf.contents().as_buffer(N * 4)[:] = b"\\x00" * (N * 4)
out = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)

q = dev.newMTL4CommandQueue()
alloc = dev.newCommandAllocator()
atd = Metal.MTL4ArgumentTableDescriptor.new()
atd.setMaxBufferBindCount_(4)
at, err = dev.newArgumentTableWithDescriptor_error_(atd, None)
assert at is not None, err
rs, err = dev.newResidencySetWithDescriptor_error_(Metal.MTLResidencySetDescriptor.new(), None)
assert rs is not None, err
rs.addAllocation_(buf)
rs.addAllocation_(out)
rs.commit()
q.addResidencySet_(rs)

ev = dev.newSharedEvent()
cb = dev.newCommandBuffer()
cb.beginCommandBufferWithAllocator_(alloc)
enc = cb.computeCommandEncoder()
enc.setArgumentTable_(at)
at.setAddress_atIndex_(buf.gpuAddress(), 0)
at.setAddress_atIndex_(out.gpuAddress(), 1)
enc.setComputePipelineState_(pw)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(32, 1, 1))
if mode == "barrier":
    enc.barrierAfterEncoderStages_beforeEncoderStages_visibilityOptions_(
        Metal.MTLStageDispatch, Metal.MTLStageDispatch, Metal.MTL4VisibilityOptionDevice)
enc.setComputePipelineState_(pr)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(32, 1, 1))
enc.endEncoding()
cb.endCommandBuffer()
q.commit_count_([cb], 1)
q.signalEvent_value_(ev, 1)
assert ev.waitUntilSignaledValue_timeoutMS_(1, 5000)
time.sleep(0.2)
"""

_M4_ICB_GPU_RANGE_SCRIPT = """
import struct, time
import Metal

SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void set_range(device uint* rg [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    if (i == 0) { rg[0] = 0u; rg[1] = 1u; }
}
kernel void k0(device uint* out [[buffer(0)]], uint i [[thread_position_in_grid]]) { out[i] = 7u; }
kernel void k1(device uint* out [[buffer(0)]], uint i [[thread_position_in_grid]]) { out[i] = 9u; }
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib3, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib3 is not None, err
p_set, err = dev.newComputePipelineStateWithFunction_error_(lib3.newFunctionWithName_("set_range"), None)
assert p_set is not None, err

def make_icb_pso(name):
    d = Metal.MTLComputePipelineDescriptor.new()
    d.setComputeFunction_(lib3.newFunctionWithName_(name))
    d.setSupportIndirectCommandBuffers_(True)
    p, err = dev.newComputePipelineStateWithDescriptor_options_reflection_error_(d, 0, None, None)
    assert p is not None, err
    return p

p0, p1 = make_icb_pso("k0"), make_icb_pso("k1")
rg_buf = dev.newBufferWithLength_options_(16, Metal.MTLResourceStorageModeShared)
rg_buf.contents().as_buffer(8)[:] = struct.pack("<2I", 99, 99)
out = dev.newBufferWithLength_options_(64, Metal.MTLResourceStorageModeShared)

idsc = Metal.MTLIndirectCommandBufferDescriptor.new()
idsc.setCommandTypes_(Metal.MTLIndirectCommandTypeConcurrentDispatchThreads)
idsc.setInheritBuffers_(False)
idsc.setInheritPipelineState_(False)
idsc.setMaxKernelBufferBindCount_(4)
icb = dev.newIndirectCommandBufferWithDescriptor_maxCommandCount_options_(idsc, 2, 0)
assert icb is not None
for idx, p in ((0, p0), (1, p1)):
    c = icb.indirectComputeCommandAtIndex_(idx)
    c.setComputePipelineState_(p)
    c.setKernelBuffer_offset_atIndex_(out, 0, 0)
    c.concurrentDispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(4, 1, 1), Metal.MTLSizeMake(4, 1, 1))

q = dev.newMTL4CommandQueue()
alloc = dev.newCommandAllocator()
atd = Metal.MTL4ArgumentTableDescriptor.new()
atd.setMaxBufferBindCount_(4)
at, err = dev.newArgumentTableWithDescriptor_error_(atd, None)
assert at is not None, err
rs, err = dev.newResidencySetWithDescriptor_error_(Metal.MTLResidencySetDescriptor.new(), None)
assert rs is not None, err
for r in (rg_buf, out, icb):
    rs.addAllocation_(r)
rs.commit()
q.addResidencySet_(rs)

ev = dev.newSharedEvent()
cb = dev.newCommandBuffer()
cb.beginCommandBufferWithAllocator_(alloc)
enc = cb.computeCommandEncoder()
enc.setArgumentTable_(at)
at.setAddress_atIndex_(rg_buf.gpuAddress(), 0)
enc.setComputePipelineState_(p_set)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(1, 1, 1), Metal.MTLSizeMake(1, 1, 1))
enc.barrierAfterEncoderStages_beforeEncoderStages_visibilityOptions_(
    Metal.MTLStageDispatch, Metal.MTLStageDispatch, Metal.MTL4VisibilityOptionDevice)
enc.executeCommandsInBuffer_indirectBuffer_(icb, rg_buf.gpuAddress())
enc.endEncoding()
cb.endCommandBuffer()
q.commit_count_([cb], 1)
q.signalEvent_value_(ev, 1)
assert ev.waitUntilSignaledValue_timeoutMS_(1, 5000)
time.sleep(0.2)
"""

_M4_APIS_SCRIPT = """
import time
import Metal

SRC = '''
#include <metal_stdlib>
using namespace metal;
[[visible]] float helper(float x) { return x + 1.0f; }
kernel void k(device float* a [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    a[i] = helper(a[i]);
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
comp, err = dev.newCompilerWithDescriptor_error_(Metal.MTL4CompilerDescriptor.new(), None)
assert comp is not None, err

# 1. Dynamic library via MTL4Compiler
opts = Metal.MTLCompileOptions.new()
opts.setLibraryType_(Metal.MTLLibraryTypeDynamic)
opts.setInstallName_("@executable_path/test_d6.metallib")
ld = Metal.MTL4LibraryDescriptor.new()
ld.setSource_(SRC)
ld.setOptions_(opts)
dlib_base, err = comp.newLibraryWithDescriptor_error_(ld, None)
assert dlib_base is not None, err
dyl, err = comp.newDynamicLibrary_error_(dlib_base, None)
assert dyl is not None, err

# 2. Placement sparse buffer + MTL4CommandQueue sparse mapping update
if hasattr(dev, "newBufferWithLength_options_placementSparsePageSize_"):
    page_sz = dev.sparseTileSizeInBytesForSparsePageSize_(Metal.MTLSparsePageSize16)
    sbuf = dev.newBufferWithLength_options_placementSparsePageSize_(
        page_sz * 2, Metal.MTLResourceStorageModePrivate, Metal.MTLSparsePageSize16)
    assert sbuf is not None
    hd = Metal.MTLHeapDescriptor.new()
    hd.setSize_(page_sz * 4)
    hd.setStorageMode_(Metal.MTLStorageModePrivate)
    hd.setType_(Metal.MTLHeapTypePlacement)
    if hasattr(hd, "setMaxCompatiblePlacementSparsePageSize_"):
        hd.setMaxCompatiblePlacementSparsePageSize_(Metal.MTLSparsePageSize16)
    heap = dev.newHeapWithDescriptor_(hd)
    q = dev.newMTL4CommandQueue()
    if hasattr(q, "updateBufferMappings_heap_operations_count_"):
        q.updateBufferMappings_heap_operations_count_(sbuf, heap, None, 0)
    ev = dev.newSharedEvent()
    q.signalEvent_value_(ev, 1)
    assert ev.waitUntilSignaledValue_timeoutMS_(1, 5000)
    time.sleep(0.1)
"""


def _has_mtl4() -> bool:
    import Metal
    dev = Metal.MTLCreateSystemDefaultDevice()
    return dev is not None and hasattr(dev, "newMTL4CommandQueue")


def _record(tmp_path: Path, name: str, script: str, args: list[str] | None = None) -> Path:
    ensure_built()
    rec = tmp_path / f"{name}.jsonl"
    env = recorder_env(rec, os.environ, snapshot=True)
    env["MTLREC_GPU_SNAPSHOT"] = "1"
    proc = subprocess.run([sys.executable, "-c", script, *(args or [])],
                          env=env, capture_output=True, text=True, timeout=60)
    assert proc.returncode == 0, f"child failed:\nstdout={proc.stdout}\nstderr={proc.stderr}"
    return rec


@pytest.mark.gpu
def test_mtl4_gpu_snapshot_captures_ordered_dirty_binding(tmp_path: Path):
    if not _has_mtl4():
        pytest.skip("Metal 4 not available")
    rec = _record(tmp_path, "m4_snap_bar", _M4_GPU_SNAP_SCRIPT, ["barrier"])
    v = validate(str(rec))
    assert not v.problems, v.problems
    ds = load_jsonl(rec)
    assert len(ds) == 2
    assert [d.kernel for d in ds] == ["writer", "reader"]
    b0 = ds[1].buffer(0)
    assert b0 is not None
    assert b0.data_valid is True, f"expected GPU snapshot to validate dirty Metal 4 binding, got {b0}"
    got = struct.unpack("<64I", b0.data)
    assert got == tuple(range(100, 164))


@pytest.mark.gpu
def test_mtl4_gpu_snapshot_unordered_stays_invalid(tmp_path: Path):
    if not _has_mtl4():
        pytest.skip("Metal 4 not available")
    rec = _record(tmp_path, "m4_snap_nobar", _M4_GPU_SNAP_SCRIPT, ["nobarrier"])
    v = validate(str(rec))
    assert not v.problems, v.problems
    ds = load_jsonl(rec)
    assert len(ds) == 2
    b0 = ds[1].buffer(0)
    assert b0 is not None
    assert b0.data_valid is False, "unordered Metal 4 GPU snapshot must not claim data_valid=True"


@pytest.mark.gpu
def test_mtl4_gpu_written_icb_range_snapshot(tmp_path: Path):
    if not _has_mtl4():
        pytest.skip("Metal 4 not available")
    rec = _record(tmp_path, "m4_icb_rg", _M4_ICB_GPU_RANGE_SCRIPT)
    v = validate(str(rec))
    assert not v.problems, v.problems
    rgs = icb_ranges(rec)
    assert len(rgs) == 1, f"expected resolved Metal 4 GPU-written ICB range, got {rgs}"
    r = next(iter(rgs.values()))
    assert r.range == (0, 1), f"expected range (0, 1), got {r}"
    ds = load_jsonl(rec)
    kernels = [d.kernel for d in ds]
    assert "set_range" in kernels and "k0" in kernels and "k1" not in kernels, kernels


@pytest.mark.gpu
def test_mtl4_compiler_dynamic_lib_and_sparse_mapping_hooks(tmp_path: Path):
    if not _has_mtl4():
        pytest.skip("Metal 4 not available")
    rec = _record(tmp_path, "m4_apis", _M4_APIS_SCRIPT)
    ev_path = Path(f"{rec}.events.jsonl")
    assert ev_path.exists()
    evs = [json.loads(line) for line in ev_path.read_text().splitlines() if line.strip()]
    sparse = [e for e in evs if e.get("ev") == "sparse_map" and e.get("kind") == "buffer"]
    assert sparse, f"expected sparse_map event from updateBufferMappings, got: {evs}"
    assert sparse[0].get("buf") and sparse[0]["buf"][1] > 0
