"""Tests for indirect dispatch args, indirect ICB range buffer, and ICB blit ordering hazards."""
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

_E6_SCRIPT = """
import struct, sys, time
import Metal

mode = sys.argv[1]
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void write_args(device uint* args [[buffer(0)]], constant uint& base [[buffer(1)]],
                       uint i [[thread_position_in_grid]]) {
    if (i == 0) {
        args[base + 0] = 1u;
        args[base + 1] = 1u;
        args[base + 2] = 1u;
    }
}
kernel void write_range(device uint* rg [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    if (i == 0) {
        rg[0] = 0u;
        rg[1] = 1u;
    }
}
kernel void mark_ran(device uint* out [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    if (i == 0) out[0] = 0xCAFEBABEu;
}
'''

dev = Metal.MTLCreateSystemDefaultDevice()

if mode.startswith("mtl4_"):
    comp, err = dev.newCompilerWithDescriptor_error_(Metal.MTL4CompilerDescriptor.new(), None)
    assert comp is not None, err
    ld = Metal.MTL4LibraryDescriptor.new()
    ld.setSource_(SRC)
    lib, err = comp.newLibraryWithDescriptor_error_(ld, None)
    assert lib is not None, err

    def pso4(name):
        fd = Metal.MTL4LibraryFunctionDescriptor.new()
        fd.setName_(name)
        fd.setLibrary_(lib)
        pd = Metal.MTL4ComputePipelineDescriptor.new()
        pd.setComputeFunctionDescriptor_(fd)
        p, err = comp.newComputePipelineStateWithDescriptor_compilerTaskOptions_error_(pd, None, None)
        assert p is not None, err
        return p

    p_wa, p_mk = pso4("write_args"), pso4("mark_ran")
    ib = dev.newBufferWithLength_options_(64, Metal.MTLResourceStorageModeShared)
    out = dev.newBufferWithLength_options_(64, Metal.MTLResourceStorageModeShared)
    base_buf = dev.newBufferWithLength_options_(16, Metal.MTLResourceStorageModeShared)
    ib.contents().as_buffer(64)[:] = b"\\x00" * 64
    out.contents().as_buffer(64)[:] = b"\\x00" * 64
    base_buf.contents().as_buffer(4)[:] = struct.pack("<I", 0)

    q = dev.newMTL4CommandQueue()
    alloc = dev.newCommandAllocator()
    atd = Metal.MTL4ArgumentTableDescriptor.new()
    atd.setMaxBufferBindCount_(4)
    at, err = dev.newArgumentTableWithDescriptor_error_(atd, None)
    assert at is not None, err
    rs, err = dev.newResidencySetWithDescriptor_error_(Metal.MTLResidencySetDescriptor.new(), None)
    assert rs is not None, err
    for r in (ib, out, base_buf):
        rs.addAllocation_(r)
    rs.commit()
    q.addResidencySet_(rs)
    ev = dev.newSharedEvent()

    cb = dev.newCommandBuffer()
    cb.beginCommandBufferWithAllocator_(alloc)
    enc = cb.computeCommandEncoder()
    enc.setArgumentTable_(at)
    enc.setComputePipelineState_(p_wa)
    at.setAddress_atIndex_(ib.gpuAddress(), 0)
    at.setAddress_atIndex_(base_buf.gpuAddress(), 1)
    enc.dispatchThreadgroups_threadsPerThreadgroup_(Metal.MTLSizeMake(1, 1, 1), Metal.MTLSizeMake(1, 1, 1))
    if mode == "mtl4_indirect_args_barrier":
        enc.barrierAfterEncoderStages_beforeEncoderStages_visibilityOptions_(
            Metal.MTLStageDispatch, Metal.MTLStageDispatch, Metal.MTL4VisibilityOptionDevice
        )
    enc.setComputePipelineState_(p_mk)
    at.setAddress_atIndex_(out.gpuAddress(), 0)
    enc.dispatchThreadgroupsWithIndirectBuffer_threadsPerThreadgroup_(ib.gpuAddress(), Metal.MTLSizeMake(1, 1, 1))
    enc.endEncoding()
    cb.endCommandBuffer()
    q.commit_count_([cb], 1)
    q.signalEvent_value_(ev, 1)
    assert ev.waitUntilSignaledValue_timeoutMS_(1, 5000)
    time.sleep(0.1)
    sys.exit(0)

lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
p_wa, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("write_args"), None)
assert p_wa is not None, err
p_wr, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("write_range"), None)
assert p_wr is not None, err
pd_mk = Metal.MTLComputePipelineDescriptor.new()
pd_mk.setComputeFunction_(lib.newFunctionWithName_("mark_ran"))
pd_mk.setSupportIndirectCommandBuffers_(True)
p_mk, err = dev.newComputePipelineStateWithDescriptor_options_reflection_error_(pd_mk, 0, None, None)
assert p_mk is not None, err

q = dev.newCommandQueue()
untracked = Metal.MTLResourceStorageModeShared | Metal.MTLResourceHazardTrackingModeUntracked
ib = dev.newBufferWithLength_options_(64, untracked)
out = dev.newBufferWithLength_options_(64, Metal.MTLResourceStorageModeShared)
ib.contents().as_buffer(64)[:] = b"\\x00" * 64
out.contents().as_buffer(64)[:] = b"\\x00" * 64

icbd = Metal.MTLIndirectCommandBufferDescriptor.new()
icbd.setCommandTypes_(Metal.MTLIndirectCommandTypeConcurrentDispatch)
icbd.setInheritBuffers_(False)
icbd.setInheritPipelineState_(False)
icbd.setMaxKernelBufferBindCount_(4)
icb = dev.newIndirectCommandBufferWithDescriptor_maxCommandCount_options_(icbd, 4, untracked)
for idx in (0, 1):
    cmd = icb.indirectComputeCommandAtIndex_(idx)
    cmd.setComputePipelineState_(p_mk)
    cmd.setKernelBuffer_offset_atIndex_(out, 0, 0)
    cmd.concurrentDispatchThreadgroups_threadsPerThreadgroup_(Metal.MTLSizeMake(1, 1, 1), Metal.MTLSizeMake(1, 1, 1))

if mode in ("indirect_args_concurrent_buggy", "indirect_args_concurrent_barrier", "indirect_args_disjoint_clean"):
    base = 4 if mode == "indirect_args_disjoint_clean" else 0
    if mode == "indirect_args_disjoint_clean":
        ib.contents().as_buffer(12)[:] = struct.pack("<3I", 1, 1, 1)
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoderWithDispatchType_(Metal.MTLDispatchTypeConcurrent)
    enc.setComputePipelineState_(p_wa)
    enc.setBuffer_offset_atIndex_(ib, 0, 0)
    enc.setBytes_length_atIndex_(struct.pack("<I", base), 4, 1)
    enc.dispatchThreadgroups_threadsPerThreadgroup_(Metal.MTLSizeMake(1, 1, 1), Metal.MTLSizeMake(1, 1, 1))
    if mode == "indirect_args_concurrent_barrier":
        enc.memoryBarrierWithScope_(Metal.MTLBarrierScopeBuffers)
    enc.setComputePipelineState_(p_mk)
    enc.setBuffer_offset_atIndex_(out, 0, 0)
    enc.dispatchThreadgroupsWithIndirectBuffer_indirectBufferOffset_threadsPerThreadgroup_(
        ib, 0, Metal.MTLSizeMake(1, 1, 1)
    )
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
elif mode in ("indirect_args_cross_cb_buggy", "indirect_args_cross_cb_event"):
    ev = dev.newEvent()
    cb1 = q.commandBuffer()
    e1 = cb1.computeCommandEncoder()
    e1.setComputePipelineState_(p_wa)
    e1.setBuffer_offset_atIndex_(ib, 0, 0)
    e1.setBytes_length_atIndex_(struct.pack("<I", 0), 4, 1)
    e1.dispatchThreadgroups_threadsPerThreadgroup_(Metal.MTLSizeMake(1, 1, 1), Metal.MTLSizeMake(1, 1, 1))
    e1.endEncoding()
    if mode.endswith("_event"):
        cb1.encodeSignalEvent_value_(ev, 1)
    cb2 = q.commandBuffer()
    if mode.endswith("_event"):
        cb2.encodeWaitForEvent_value_(ev, 1)
    e2 = cb2.computeCommandEncoder()
    e2.setComputePipelineState_(p_mk)
    e2.setBuffer_offset_atIndex_(out, 0, 0)
    e2.dispatchThreadgroupsWithIndirectBuffer_indirectBufferOffset_threadsPerThreadgroup_(
        ib, 0, Metal.MTLSizeMake(1, 1, 1)
    )
    e2.endEncoding()
    cb1.commit()
    cb2.commit()
    cb1.waitUntilCompleted()
    cb2.waitUntilCompleted()
elif mode in ("icb_range_concurrent_buggy", "icb_range_concurrent_barrier"):
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoderWithDispatchType_(Metal.MTLDispatchTypeConcurrent)
    enc.setComputePipelineState_(p_wr)
    enc.setBuffer_offset_atIndex_(ib, 0, 0)
    enc.dispatchThreadgroups_threadsPerThreadgroup_(Metal.MTLSizeMake(1, 1, 1), Metal.MTLSizeMake(1, 1, 1))
    if mode.endswith("_barrier"):
        enc.memoryBarrierWithScope_(Metal.MTLBarrierScopeBuffers)
    enc.useResource_usage_(out, Metal.MTLResourceUsageWrite)
    enc.executeCommandsInBuffer_indirectBuffer_indirectBufferOffset_(icb, ib, 0)
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
elif mode in ("icb_range_cross_cb_buggy", "icb_range_cross_cb_event"):
    ev = dev.newEvent()
    cb1 = q.commandBuffer()
    e1 = cb1.computeCommandEncoder()
    e1.setComputePipelineState_(p_wr)
    e1.setBuffer_offset_atIndex_(ib, 0, 0)
    e1.dispatchThreadgroups_threadsPerThreadgroup_(Metal.MTLSizeMake(1, 1, 1), Metal.MTLSizeMake(1, 1, 1))
    e1.endEncoding()
    if mode.endswith("_event"):
        cb1.encodeSignalEvent_value_(ev, 1)
    cb2 = q.commandBuffer()
    if mode.endswith("_event"):
        cb2.encodeWaitForEvent_value_(ev, 1)
    e2 = cb2.computeCommandEncoder()
    e2.useResource_usage_(out, Metal.MTLResourceUsageWrite)
    e2.executeCommandsInBuffer_indirectBuffer_indirectBufferOffset_(icb, ib, 0)
    e2.endEncoding()
    cb1.commit()
    cb2.commit()
    cb1.waitUntilCompleted()
    cb2.waitUntilCompleted()
elif mode in ("icb_reset_exec_buggy", "icb_reset_exec_event", "icb_reset_exec_disjoint"):
    ev = dev.newEvent()
    cb1 = q.commandBuffer()
    be = cb1.blitCommandEncoder()
    be.resetCommandsInBuffer_withRange_(icb, (0, 1))
    be.endEncoding()
    if mode.endswith("_event"):
        cb1.encodeSignalEvent_value_(ev, 1)
    cb2 = q.commandBuffer()
    if mode.endswith("_event"):
        cb2.encodeWaitForEvent_value_(ev, 1)
    ce = cb2.computeCommandEncoder()
    ce.useResource_usage_(out, Metal.MTLResourceUsageWrite)
    exec_rg = (1, 1) if mode.endswith("_disjoint") else (0, 1)
    ce.executeCommandsInBuffer_withRange_(icb, exec_rg)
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
    out = tmp_path / f"e6_{mode}.jsonl"
    env = recorder_env(out, os.environ.copy(), dylib=dylib, snapshot=True)
    res = subprocess.run(
        [sys.executable, "-c", _E6_SCRIPT, mode],
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert res.returncode == 0, (mode, res.stdout, res.stderr)
    v = validate(str(out))
    assert not v.problems, (mode, v.problems)
    ds = load_jsonl(str(out))
    pipe = run_pipeline(ds, out, Options(gpu=False, sem=True, hazard=True, preview=True, workers=1))
    return [f for f in pipe.findings if f.kind == "dispatch-race"]


@pytest.mark.gpu
@pytest.mark.parametrize(
    "mode, expected_tier",
    [
        ("indirect_args_concurrent_buggy", "definite"),
        ("indirect_args_concurrent_barrier", None),
        ("indirect_args_disjoint_clean", None),
        ("indirect_args_cross_cb_buggy", "definite"),
        ("indirect_args_cross_cb_event", None),
        ("icb_range_concurrent_buggy", "definite"),
        ("icb_range_concurrent_barrier", None),
        ("icb_range_cross_cb_buggy", "definite"),
        ("icb_range_cross_cb_event", None),
        ("icb_reset_exec_buggy", "suspect"),
        ("icb_reset_exec_event", None),
        ("icb_reset_exec_disjoint", None),
        ("mtl4_indirect_args_buggy", "definite"),
        ("mtl4_indirect_args_barrier", None),
    ],
)
def test_e6_indirect_dispatch_and_icb_hazards(tmp_path: Path, mode: str, expected_tier: str | None):
    """Verify indirect-dispatch args, indirect ICB range, and ICB blit ordering hazards with zero FPs."""
    if mode.startswith("mtl4_"):
        import Metal
        if not hasattr(Metal.MTLCreateSystemDefaultDevice(), "newMTL4CommandQueue"):
            pytest.skip("Metal 4 device required")
    races = _run_mode(tmp_path, mode)
    if expected_tier is None:
        assert races == [], [(r.tier, r.message) for r in races]
    else:
        assert races, f"expected {expected_tier} dispatch-race for {mode}"
        assert any(r.tier == expected_tier for r in races), [(r.tier, r.message) for r in races]
