"""Data-dependent kernel snapshot keep-list and data-sensitive Stage B dedupe."""
from __future__ import annotations

import numpy as np
import pytest

from airlean import analyze
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.engine.pipeline import ll_for_dispatch
from airlean.lean import covcheck

SRC = r"""
#include <metal_stdlib>
using namespace metal;
kernel void elem_add(device const int* a [[buffer(0)]], device const int* b [[buffer(1)]],
                     device int* out [[buffer(2)]], uint g [[thread_position_in_grid]]) {
  out[g] = a[g] + b[g];
}
kernel void gather_buggy(device const int* idx [[buffer(0)]], device const int* x [[buffer(1)]],
                         device int* out [[buffer(2)]], uint g [[thread_position_in_grid]]) {
  out[g] = x[idx[g]];
}
kernel void gather_fixed(device const int* idx [[buffer(0)]], device const int* x [[buffer(1)]],
                         device int* out [[buffer(2)]], uint g [[thread_position_in_grid]]) {
  int k = idx[g];
  out[g] = (k >= 0 && k < 8) ? x[k] : 0;
}
kernel void scatter_buggy(device const int* idx [[buffer(0)]], device const int* x [[buffer(1)]],
                          device int* out [[buffer(2)]], uint g [[thread_position_in_grid]]) {
  out[idx[g]] = x[g];
}
"""


def _buf(i, arr):
    raw = np.ascontiguousarray(arr, dtype=np.int32).tobytes()
    return BufferBinding(index=i, length=len(raw), data=raw, data_valid=True, buffer_id=f"b{i}")


def _disp(kernel, idx, seq):
    return Dispatch(kernel=kernel, dispatch_kind="threads", grid=(4, 1, 1),
                    threads_per_threadgroup=(4, 1, 1), source=SRC, seq=seq,
                    buffers=[_buf(0, idx), _buf(1, np.arange(8, dtype=np.int32)),
                             _buf(2, np.zeros(8, dtype=np.int32))])


@pytest.mark.toolchain
def test_lean_static_data_dep_buffers():
    """Lean `coveragecheck` statically identifies buffer slots whose data feeds addresses/branches."""
    ll_add, _ = ll_for_dispatch(_disp("elem_add", [0, 1, 2, 3], 0), None)
    ll_gat, _ = ll_for_dispatch(_disp("gather_buggy", [0, 1, 2, 3], 0), None)
    ll_sca, _ = ll_for_dispatch(_disp("scatter_buggy", [0, 1, 2, 3], 0), None)
    deps = covcheck.data_dep_buffers([(str(ll_add), "elem_add"),
                                      (str(ll_gat), "gather_buggy"),
                                      (str(ll_sca), "scatter_buggy")])
    assert deps[(str(ll_add), "elem_add")] == ()
    assert deps[(str(ll_gat), "gather_buggy")] == (0,)
    assert deps[(str(ll_sca), "scatter_buggy")] == (0,)


@pytest.mark.toolchain
def test_gather_different_indices_not_represented_and_buggy_fixed_pair():
    """When launch 0 has valid indices and launch 1 has an OOB index, gather is NOT collapsed
    into 'represented': both launches run in stage B, buggy finds DEFINITE oob-read on launch 1,
    and fixed twin reports 0 findings."""
    d0 = _disp("gather_buggy", [0, 1, 2, 3], seq=0)
    d1 = _disp("gather_buggy", [0, 1, 2, 99], seq=1)
    a_bug = analyze.analyze_dispatches([d0, d1], gpu=False, sem=True, workers=1)
    assert a_bug.coverage.full == 2 and a_bug.coverage.represented == 0
    oobs = [f for f in a_bug.findings if f.kind == "oob-read" and f.tier == DEFINITE]
    assert len(oobs) == 1 and oobs[0].witness == d1.key()

    # Identical index data still deduplicates normally
    d0b = _disp("gather_buggy", [0, 1, 2, 3], seq=2)
    a_same = analyze.analyze_dispatches([d0, d0b], gpu=False, sem=True, workers=1)
    assert a_same.coverage.full == 1 and a_same.coverage.represented == 1
    assert a_same.findings == []

    # Fixed twin: both launches analysed, 0 findings
    f0 = _disp("gather_fixed", [0, 1, 2, 3], seq=0)
    f1 = _disp("gather_fixed", [0, 1, 2, 99], seq=1)
    a_fix = analyze.analyze_dispatches([f0, f1], gpu=False, sem=True, workers=1)
    assert a_fix.coverage.full == 2 and a_fix.coverage.represented == 0
    assert a_fix.findings == []


@pytest.mark.gpu
def test_keep_kernels_records_snapshots_past_dedupe_n(tmp_path):
    """MTLREC_KEEP_KERNELS routes a data-dependent kernel through `g_keepsigs` so launches
    past `dedupe_n=2` keep snapshots and a bad index on launch #3 is still caught."""
    from airlean.record.recorder import record
    prog = """
import Metal, numpy as np
dev = Metal.MTLCreateSystemDefaultDevice()
src = '''
#include <metal_stdlib>
using namespace metal;
kernel void gather_k(device const int* idx [[buffer(0)]], device const int* x [[buffer(1)]],
                     device int* out [[buffer(2)]], uint g [[thread_position_in_grid]]) {
  out[g] = x[idx[g]];
}
'''
lib, _ = dev.newLibraryWithSource_options_error_(src, None, None)
pso, _ = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("gather_k"), None)
q = dev.newCommandQueue()
x_raw = np.arange(8, dtype=np.int32).tobytes()
xb = dev.newBufferWithBytes_length_options_(x_raw, len(x_raw), Metal.MTLResourceStorageModeShared)
ob = dev.newBufferWithLength_options_(16, Metal.MTLResourceStorageModeShared)
for idxs in ([0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 2, 99]):
    raw = np.array(idxs, dtype=np.int32).tobytes()
    ib = dev.newBufferWithBytes_length_options_(raw, len(raw), Metal.MTLResourceStorageModeShared)
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(pso)
    enc.setBuffer_offset_atIndex_(ib, 0, 0)
    enc.setBuffer_offset_atIndex_(xb, 0, 1)
    enc.setBuffer_offset_atIndex_(ob, 0, 2)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(4, 1, 1), Metal.MTLSizeMake(4, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
"""
    rec = tmp_path / "keep.jsonl"
    ds = record(prog, rec, dedupe_n=2, keep_kernels=["gather_k"])
    assert len(ds) == 4
    assert all(not d.extra.get("skipped") and all(b.exact() for b in d.buffers) for d in ds)
    res = analyze.run_pipeline(ds, str(rec), analyze.Options(gpu=False, sem=True, hazard=False, workers=1, cache=False))
    assert res.coverage.full == 4 and res.coverage.represented == 0
    assert any(f.kind == "oob-read" and f.tier == DEFINITE for f in res.findings)
