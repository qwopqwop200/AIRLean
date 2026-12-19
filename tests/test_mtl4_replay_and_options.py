"""GPU and unit tests for G8: Metal 4 linked pipelines, MTL4ArgumentTable replay,
attributeStride, and full compile/pipeline options."""
from __future__ import annotations

import os
import struct
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.dispatch import BufferBinding, Dispatch, load_jsonl
from airlean.gpu.runner import run_on_gpu
from airlean.gpucheck import check_dispatches, not_replayable
from airlean.record.recorder import ensure_built, recorder_env

_M4_LINKED_SCRIPT = """
import struct, sys, time
import Metal

mode = sys.argv[1]  # "clean", "buggy", or "vft"
LIB_HELPER = '''
#include <metal_stdlib>
using namespace metal;
[[visible]] float scale_add(float x) { return x * 3.0f + 1.0f; }
'''
LIB_MAIN_CLEAN = '''
#include <metal_stdlib>
using namespace metal;
kernel void k_link(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                   uint i [[thread_position_in_grid]]) {
    out[i] = a[i] * 2.0f + 1.0f;
}
'''
LIB_MAIN_BUGGY = '''
#include <metal_stdlib>
using namespace metal;
kernel void k_link(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                   uint i [[thread_position_in_grid]]) {
    out[i + 64] = a[i] * 2.0f + 1.0f;
}
'''
LIB_MAIN_VFT = '''
#include <metal_stdlib>
using namespace metal;
kernel void k_link(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                   visible_function_table<float(float)> tbl [[buffer(2)]],
                   uint i [[thread_position_in_grid]]) {
    out[i] = tbl[0](a[i]);
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
comp, err = dev.newCompilerWithDescriptor_error_(Metal.MTL4CompilerDescriptor.new(), None)
assert comp is not None, err

ld_h = Metal.MTL4LibraryDescriptor.new()
ld_h.setSource_(LIB_HELPER)
lib_h, err = comp.newLibraryWithDescriptor_error_(ld_h, None)
assert lib_h is not None, err

src_map = {"clean": LIB_MAIN_CLEAN, "buggy": LIB_MAIN_BUGGY, "vft": LIB_MAIN_VFT}
ld_m = Metal.MTL4LibraryDescriptor.new()
ld_m.setSource_(src_map[mode])
lib_m, err = comp.newLibraryWithDescriptor_error_(ld_m, None)
assert lib_m is not None, err

fd_main = Metal.MTL4LibraryFunctionDescriptor.new()
fd_main.setName_("k_link")
fd_main.setLibrary_(lib_m)

fd_helper = Metal.MTL4LibraryFunctionDescriptor.new()
fd_helper.setName_("scale_add")
fd_helper.setLibrary_(lib_h)

slink = Metal.MTL4StaticLinkingDescriptor.new()
slink.setFunctionDescriptors_([fd_helper])

pd = Metal.MTL4ComputePipelineDescriptor.new()
pd.setComputeFunctionDescriptor_(fd_main)
pd.setStaticLinkingDescriptor_(slink)
pd.setMaxTotalThreadsPerThreadgroup_(64)
pso, err = comp.newComputePipelineStateWithDescriptor_compilerTaskOptions_error_(pd, None, None)
assert pso is not None, err

N = 16
a = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
a.contents().as_buffer(N * 4)[:] = struct.pack(f"<{N}f", *[float(i) for i in range(N)])
out = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)

if mode == "vft":
    vtd = Metal.MTLVisibleFunctionTableDescriptor.new()
    vtd.setFunctionCount_(1)
    vt = pso.newVisibleFunctionTableWithDescriptor_(vtd)
    vt.setFunction_atIndex_(pso.functionHandleWithFunction_(lib_h.newFunctionWithName_("scale_add")), 0)
    q = dev.newCommandQueue()
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(pso)
    enc.setBuffer_offset_atIndex_(a, 0, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 1)
    enc.setVisibleFunctionTable_atBufferIndex_(vt, 2)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(N, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
else:
    q = dev.newMTL4CommandQueue()
    alloc = dev.newCommandAllocator()
    atd = Metal.MTL4ArgumentTableDescriptor.new()
    atd.setMaxBufferBindCount_(4)
    atd.setSupportAttributeStrides_(True)
    at, err = dev.newArgumentTableWithDescriptor_error_(atd, None)
    assert at is not None, err
    rs, err = dev.newResidencySetWithDescriptor_error_(Metal.MTLResidencySetDescriptor.new(), None)
    rs.addAllocation_(a)
    rs.addAllocation_(out)
    rs.commit()
    q.addResidencySet_(rs)

    ev = dev.newSharedEvent()
    cb = dev.newCommandBuffer()
    cb.beginCommandBufferWithAllocator_(alloc)
    enc = cb.computeCommandEncoder()
    enc.setArgumentTable_(at)
    at.setAddress_attributeStride_atIndex_(a.gpuAddress(), 16, 0)
    at.setAddress_atIndex_(out.gpuAddress(), 1)
    enc.setComputePipelineState_(pso)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(N, 1, 1))
    enc.endEncoding()
    cb.endCommandBuffer()
    q.commit_count_([cb], 1)
    q.signalEvent_value_(ev, 1)
    assert ev.waitUntilSignaledValue_timeoutMS_(1, 5000)
time.sleep(0.15)
"""


def _has_mtl4() -> bool:
    import Metal
    dev = Metal.MTLCreateSystemDefaultDevice()
    return dev is not None and hasattr(dev, "newMTL4CommandQueue")


def _record(tmp_path: Path, name: str, mode: str) -> Path:
    ensure_built()
    rec = tmp_path / f"{name}.jsonl"
    env = recorder_env(rec, os.environ, snapshot=True)
    proc = subprocess.run([sys.executable, "-c", _M4_LINKED_SCRIPT, mode],
                          env=env, capture_output=True, text=True, timeout=60)
    assert proc.returncode == 0, f"child failed:\nstdout={proc.stdout}\nstderr={proc.stderr}"
    return rec


@pytest.mark.gpu
def test_mtl4_argument_table_and_attribute_stride_replay_clean(tmp_path: Path):
    if not _has_mtl4():
        pytest.skip("Metal 4 not available")
    rec = _record(tmp_path, "m4_link_clean", "clean")
    ds = load_jsonl(rec)
    assert len(ds) == 1
    d = ds[0]
    assert "linked-functions" in d.origin and "linked-functions(unsupported)" not in d.origin, d.origin
    assert not_replayable(d) == ""
    assert d.buffer(0).extra.get("attribute_stride") == 16
    assert d.extra.get("pipeline_options", {}).get("maxTotalThreadsPerThreadgroup") == 64

    g = run_on_gpu(d, isolate=False)
    assert g.status == "ok", g.error
    got = struct.unpack("<16f", g.buffers_out[1])
    assert got == tuple(float(i) * 2.0 + 1.0 for i in range(16))

    res = check_dispatches([d], validate=True, workers=1, timeout_s=30)
    assert res[0].status == "ok" and not res[0].findings, res[0]


@pytest.mark.gpu
def test_mtl4_argument_table_replay_confirms_oob(tmp_path: Path):
    if not _has_mtl4():
        pytest.skip("Metal 4 not available")
    rec = _record(tmp_path, "m4_link_buggy", "buggy")
    ds = load_jsonl(rec)
    assert len(ds) == 1
    assert not_replayable(ds[0]) == ""
    res = check_dispatches(ds, validate=True, workers=1, timeout_s=30)
    assert any(f.tier == "confirmed" for f in res[0].findings), res[0]


@pytest.mark.gpu
def test_mtl4_static_linked_function_table_replay(tmp_path: Path):
    if not _has_mtl4():
        pytest.skip("Metal 4 not available")
    rec = _record(tmp_path, "m4_link_vft", "vft")
    ds = load_jsonl(rec)
    assert len(ds) == 1
    d = ds[0]
    assert "linked-functions" in d.origin and "linked-functions(unsupported)" not in d.origin, d.origin
    assert [lf["name"] for lf in d.extra.get("linked_functions", [])] == ["scale_add"]
    assert not_replayable(d) == ""

    g = run_on_gpu(d, isolate=False)
    assert g.status == "ok", g.error
    got = struct.unpack("<16f", g.buffers_out[1])
    assert got == tuple(float(i) * 3.0 + 1.0 for i in range(16))


@pytest.mark.gpu
def test_full_compile_and_pipeline_options_and_metal3_attribute_stride():
    src = """
    #include <metal_stdlib>
    using namespace metal;
    kernel void k_opts(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                       uint i [[thread_position_in_grid]]) {
        out[i] = a[i] + float(BIAS);
    }
    """
    raw = struct.pack("<8f", *[float(i) for i in range(8)])
    d = Dispatch(
        kernel="k_opts", library_kind="source", source=src,
        compile_options={
            "optimizationLevel": 0,
            "preserveInvariance": True,
            "maxTotalThreadsPerThreadgroup": 64,
            "preprocessorMacros": {"BIAS": "5"},
        },
        dispatch_kind="threads", grid=(8, 1, 1), threads_per_threadgroup=(8, 1, 1),
        buffers=[
            BufferBinding(index=0, length=32, offset=0, buffer_id="0xa", alloc_length=32,
                          data=raw, data_valid=True, extra={"attribute_stride": 4}),
            BufferBinding(index=1, length=32, offset=0, buffer_id="0xb", alloc_length=32,
                          data=bytes(32), data_valid=True),
        ],
        extra={"pipeline_options": {
            "maxTotalThreadsPerThreadgroup": 64,
            "threadGroupSizeIsMultipleOfThreadExecutionWidth": False,
        }},
    )
    g = run_on_gpu(d, isolate=False)
    assert g.status == "ok", g.error
    got = struct.unpack("<8f", g.buffers_out[1])
    assert got == tuple(float(i + 5) for i in range(8))
