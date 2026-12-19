"""GPU and unit tests for G7: Stage A chaining resolution of `dispatch_kind == 'indirect'`."""
from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.analyze import Options, run_pipeline
from airlean.dispatch import BufferBinding, Dispatch, load_jsonl
from airlean.gpucheck import check_dispatches, resolve_indirect_from_chain
from airlean.hazard.trace import Op, Trace, events_path, load_traces
from airlean.record.recorder import ensure_built, recorder_env

_INDIRECT_CHAIN_SCRIPT = """
import sys
import Metal

mode = sys.argv[1]  # "buggy" or "clean"
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void write_args(device uint* args [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    if (i == 0) { args[0] = 2u; args[1] = 1u; args[2] = 1u; }
}
kernel void consume(device float* out [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    out[i] = float(i);
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
p_args, _ = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("write_args"), None)
p_use, _ = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("consume"), None)
q = dev.newCommandQueue()

args = dev.newBufferWithLength_options_(16, Metal.MTLResourceStorageModeShared)
# 2 threadgroups x 32 threads = 64 floats; buggy allocates only 32 floats.
out_n = 32 if mode == "buggy" else 64
out = dev.newBufferWithLength_options_(out_n * 4, Metal.MTLResourceStorageModeShared)

cb = q.commandBuffer()
enc = cb.computeCommandEncoder()
enc.setComputePipelineState_(p_args)
enc.setBuffer_offset_atIndex_(args, 0, 0)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(1, 1, 1), Metal.MTLSizeMake(1, 1, 1))
enc.setComputePipelineState_(p_use)
enc.setBuffer_offset_atIndex_(out, 0, 0)
enc.dispatchThreadgroupsWithIndirectBuffer_indirectBufferOffset_threadsPerThreadgroup_(
    args, 0, Metal.MTLSizeMake(32, 1, 1))
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
"""


def _record_no_gpu_snap(tmp_path: Path, name: str, mode: str) -> Path:
    ensure_built()
    rec = tmp_path / f"{name}.jsonl"
    env = recorder_env(rec, os.environ, snapshot=True)
    # Disable recorder GPU snapshots so the indirect dispatch stays unresolved until Stage A chaining.
    env["MTLREC_GPU_SNAPSHOT"] = "0"
    proc = subprocess.run([sys.executable, "-c", _INDIRECT_CHAIN_SCRIPT, mode],
                          env=env, capture_output=True, text=True, timeout=60)
    assert proc.returncode == 0, f"child failed:\n{proc.stderr}"
    return rec


@pytest.mark.gpu
def test_stage_a_chains_and_confirms_buggy_indirect_dispatch(tmp_path: Path):
    rec = _record_no_gpu_snap(tmp_path, "ind_buggy", "buggy")
    ds = load_jsonl(rec)
    assert len(ds) == 2
    assert ds[1].dispatch_kind == "indirect"
    assert "indirect(unresolved)" in ds[1].origin

    res = check_dispatches(ds, validate=True, workers=1, timeout_s=30, events=load_traces(events_path(rec)))
    assert len(res) == 2
    assert res[1].dispatch.dispatch_kind == "threadgroups"
    assert tuple(res[1].dispatch.grid) == (2, 1, 1)
    assert "indirect(resolved-by-chain)" in res[1].dispatch.origin
    assert any(f.tier == "confirmed" for f in res[1].findings), res[1].findings


@pytest.mark.gpu
def test_stage_a_and_b_clean_chained_indirect_dispatch_zero_fp(tmp_path: Path):
    rec = _record_no_gpu_snap(tmp_path, "ind_clean", "clean")
    ds = load_jsonl(rec)
    assert len(ds) == 2 and ds[1].dispatch_kind == "indirect"

    out = run_pipeline(ds, rec, Options(gpu=True, sem=True, hazard=False, workers=1))
    assert not out.findings, f"unexpected findings on clean indirect dispatch: {out.findings}"
    assert out.stats["gpu:ok"] >= 2


@pytest.mark.gpu
def test_metal4_24byte_indirect_threads_chained_resolution():
    src = """
    #include <metal_stdlib>
    using namespace metal;
    kernel void write24(device uint* a [[buffer(0)]], uint i [[thread_position_in_grid]]) {
        if (i == 0) { a[0] = 40u; a[1] = 1u; a[2] = 1u; a[3] = 8u; a[4] = 1u; a[5] = 1u; }
    }
    kernel void fill40(device float* out [[buffer(0)]], uint i [[thread_position_in_grid]]) {
        out[i] = float(i);
    }
    """
    d0 = Dispatch(
        kernel="write24", library_kind="source", source=src,
        dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
        buffers=[BufferBinding(index=0, length=24, offset=0, buffer_id="0xargs", alloc_length=24,
                               data=bytes(24), data_valid=True)],
        seq=0, command_buffer=1, pid=1, epoch=1, origin="rec:pid=1 mtl4",
    )
    d1 = Dispatch(
        kernel="fill40", library_kind="source", source=src,
        dispatch_kind="indirect", grid=(0, 0, 0), threads_per_threadgroup=(0, 0, 0),
        buffers=[BufferBinding(index=0, length=160, offset=0, buffer_id="0xout", alloc_length=160,
                               data=bytes(160), data_valid=True)],
        seq=1, command_buffer=1, pid=1, epoch=1, origin="rec:pid=1 mtl4 indirect(unresolved)",
        extra={"indirect_args": {"buffer": "0xargs", "offset": 0, "len": 24}},
    )
    trace = Trace(
        pid=1, epoch=1,
        cbs={1: {"q": 1, "unretained": 0, "n": 0, "commit": 10, "enqueue": None,
                 "complete": 11, "status": 4, "error": "", "host": None, "encs": [1], "mtl4": True}},
        encs={1: {"cb": 1, "kind": "compute", "n": 1, "end": 9, "concurrent": False,
                  "barriers": [], "buf_barriers": [], "res_barriers": {}, "updates": [], "waits": [], "mtl4": True}},
        ops=[
            Op(n=2, pid=1, enc=1, cb=1, kind="dispatch", seq=0, bufs={1: "0xargs"}),
            Op(n=3, pid=1, enc=1, cb=1, kind="indirect_args", seq=None, bufs={1: "0xargs"}, reads={1: [(0, 24)]}),
            Op(n=4, pid=1, enc=1, cb=1, kind="dispatch", seq=1, bufs={2: "0xout"}),
        ],
        buffers={1: {"buf": "0xargs", "len": 24}, 2: {"buf": "0xout", "len": 160}},
        mtl4=True,
    )
    res = check_dispatches([d0, d1], validate=True, workers=1, timeout_s=30, events={(1, 1): trace})
    assert res[1].status == "ok", res[1]
    assert res[1].dispatch.dispatch_kind == "threads"
    assert tuple(res[1].dispatch.grid) == (40, 1, 1)
    assert tuple(res[1].dispatch.threads_per_threadgroup) == (8, 1, 1)
    assert not res[1].findings


def test_unresolved_indirect_without_chained_state_stays_not_replayable():
    d = Dispatch(
        kernel="consume", library_kind="source",
        source="#include <metal_stdlib>\nkernel void consume(device float* a [[buffer(0)]]) {}\n",
        dispatch_kind="indirect", grid=(0, 0, 0), threads_per_threadgroup=(32, 1, 1),
        origin="rec:pid=1 indirect(unresolved)",
        extra={"indirect_args": {"buffer": "0xmissing", "offset": 0}},
    )
    d2 = resolve_indirect_from_chain({}, d)
    assert d2.dispatch_kind == "indirect"
    res = check_dispatches([d], validate=False, workers=1, timeout_s=10)
    assert res[0].status == "not-replayable"
