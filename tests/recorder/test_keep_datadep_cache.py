"""Regression tests for Stage A keep(chk) preserving data_dep split inputs, accurate
from_cache counting on split signatures, DataDep indirect/alloca/threadgroup/helper analysis,
and MTLREC_KEEP_KERNELS wildcard keep-list."""
from __future__ import annotations

from pathlib import Path

import numpy as np
import pytest

from airlean import analyze
from airlean.dispatch import BufferBinding, Dispatch
from airlean.engine import cache
from airlean.engine.pipeline import ll_for_dispatch
from airlean.gpu.check import GpuCheck
from airlean.lean import covcheck

GATHER_SRC = r"""
#include <metal_stdlib>
using namespace metal;

kernel void gather_buggy(device const int* idx [[buffer(0)]], device const int* x [[buffer(1)]],
                         device int* out [[buffer(2)]], uint g [[thread_position_in_grid]]) {
  out[g] = x[idx[g]];
}

kernel void gather_fixed(device const int* idx [[buffer(0)]], device const int* x [[buffer(1)]],
                         device int* out [[buffer(2)]], uint g [[thread_position_in_grid]]) {
  int k = idx[g];
  out[g] = (k >= 0 && k < 8) ? x[k] : 0;
}

kernel void alloca_indirect_gather(device const int* idx [[buffer(0)]], device const int* x [[buffer(1)]],
                                   device int* out [[buffer(2)]], uint g [[thread_position_in_grid]]) {
  int local_idx[4];
  for (uint i = 0; i < 4; ++i) local_idx[i] = idx[i];
  out[g] = x[local_idx[g & 3]];
}

kernel void tg_indirect_gather(device const int* idx [[buffer(0)]], device const int* x [[buffer(1)]],
                               device int* out [[buffer(2)]], uint g [[thread_position_in_grid]],
                               uint tid [[thread_index_in_threadgroup]]) {
  threadgroup int tg_idx[4];
  tg_idx[tid & 3] = idx[g];
  threadgroup_barrier(mem_flags::mem_threadgroup);
  out[g] = x[tg_idx[tid & 3]];
}

static __attribute__((noinline)) int helper_load(device const int* idx, device const int* x, uint g) {
  return x[idx[g]];
}

kernel void helper_gather(device const int* idx [[buffer(0)]], device const int* x [[buffer(1)]],
                          device int* out [[buffer(2)]], uint g [[thread_position_in_grid]]) {
  out[g] = helper_load(idx, x, g);
}

kernel void elem_plain(device const int* a [[buffer(0)]], device const int* b [[buffer(1)]],
                       device int* out [[buffer(2)]], uint g [[thread_position_in_grid]]) {
  out[g] = a[g] + b[g];
}
"""


def _buf(i: int, arr, *, valid: bool = True) -> BufferBinding:
    if arr is None:
        return BufferBinding(index=i, length=16, alloc_length=16, data=None, data_valid=False, buffer_id=f"b{i}")
    raw = np.ascontiguousarray(arr, dtype=np.int32).tobytes()
    return BufferBinding(index=i, length=len(raw), alloc_length=len(raw), data=raw, data_valid=valid, buffer_id=f"b{i}")


def _disp(kernel: str, idx, seq: int) -> Dispatch:
    return Dispatch(
        kernel=kernel, dispatch_kind="threads", grid=(4, 1, 1),
        threads_per_threadgroup=(4, 1, 1), source=GATHER_SRC, seq=seq, pid=1,
        buffers=[
            _buf(0, idx),
            _buf(1, np.arange(8, dtype=np.int32)),
            _buf(2, np.zeros(8, dtype=np.int32)),
        ],
    )


@pytest.mark.toolchain
def test_datadep_handles_alloca_tg_and_helper_indirect_loads():
    kernels = ["alloca_indirect_gather", "tg_indirect_gather", "helper_gather", "elem_plain"]
    pairs = []
    for k in kernels:
        ll, _ = ll_for_dispatch(_disp(k, [0, 1, 2, 3], 0), None)
        assert ll is not None
        pairs.append((str(ll), k))
    deps = covcheck.data_dep_buffers(pairs)
    by_k = {k: deps[(ll, k)] for ll, k in pairs}
    assert 0 in by_k["alloca_indirect_gather"]
    assert 0 in by_k["tg_indirect_gather"]
    assert 0 in by_k["helper_gather"]
    assert by_k["elem_plain"] == ()


@pytest.mark.toolchain
def test_stage_a_keep_preserves_reconstructed_inputs_for_data_dep_splits(monkeypatch):
    """When two chained gather launches share one base signature, Stage A keep(chk) must
    keep reconstructed inputs for BOTH distinct index buffers so Stage B splits them."""
    idx_ok = np.array([0, 1, 2, 3], dtype=np.int32).tobytes()
    idx_oob = np.array([0, 1, 2, 99], dtype=np.int32).tobytes()
    reconstructed_by_seq = {0: idx_ok, 1: idx_oob}

    def fake_check(ds, only=None, keep=None, **kw):
        kept: dict = {}
        out = []
        for d in ds:
            chk = GpuCheck(d, "ok", True, inputs={0: reconstructed_by_seq[d.seq]})
            if keep is not None:
                k_rank = keep(chk)
                if k_rank is None:
                    chk.inputs = {}
                else:
                    k, rank = k_rank
                    prev = kept.get(k)
                    if prev is None or rank < prev[0]:
                        if prev is not None:
                            prev[1].inputs = {}
                        kept[k] = (rank, chk)
                    else:
                        chk.inputs = {}
            out.append(chk)
        return out

    monkeypatch.setattr("airlean.gpu.check.check_dispatches", fake_check)

    # Buggy pair: launch 0 valid, launch 1 OOB (both initially missing input 0)
    a_bug = analyze.analyze_dispatches(
        [_disp("gather_buggy", None, 0), _disp("gather_buggy", None, 1)],
        gpu=True, sem=True, repeats=0, workers=1,
    )
    assert a_bug.coverage.full == 2 and a_bug.coverage.represented == 0
    oobs = [f for f in a_bug.findings
            if f.kind == "oob-read" and f.details.get("lean_monitor") == "definite"]
    assert len(oobs) == 1 and oobs[0].witness == (1, 0, 1)

    # Fixed pair: both analysed, 0 findings
    a_fix = analyze.analyze_dispatches(
        [_disp("gather_fixed", None, 0), _disp("gather_fixed", None, 1)],
        gpu=True, sem=True, repeats=0, workers=1,
    )
    assert a_fix.coverage.full == 2 and a_fix.coverage.represented == 0
    assert a_fix.findings == []


@pytest.mark.toolchain
def test_from_cache_does_not_overcount_split_signatures(tmp_path: Path, monkeypatch):
    """When only 1 of 2 data-dependent split buckets is served from cache, from_cache must
    count only the cached bucket, not the freshly-run bucket sharing the base signature."""
    monkeypatch.setattr(cache, "ROOT", tmp_path / "cache")
    d0 = _disp("gather_fixed", [0, 1, 2, 3], 0)
    d1 = _disp("gather_fixed", [0, 1, 2, 7], 1)

    # First run caches ONLY d0
    r1 = analyze.analyze_dispatches([d0], gpu=False, sem=True, workers=1, cache_ctx="ctx")
    assert r1.coverage.from_cache == 0

    # Second run has d0 (cached) and d1 (fresh, different index buffer, same base signature)
    r2 = analyze.analyze_dispatches([d0, d1], gpu=False, sem=True, workers=1, cache_ctx="ctx")
    assert r2.coverage.full == 2 and r2.coverage.represented == 0
    assert r2.coverage.from_cache == 1


@pytest.mark.gpu
def test_keep_kernels_wildcard_matches_under_dedupe_n(tmp_path: Path):
    """MTLREC_KEEP_KERNELS wildcard patterns (e.g. *gather*) keep snapshots past dedupe_n."""
    from airlean.record.recorder import record
    prog = """
import Metal, numpy as np
dev = Metal.MTLCreateSystemDefaultDevice()
src = '''
#include <metal_stdlib>
using namespace metal;
kernel void my_gather_op(device const int* idx [[buffer(0)]], device const int* x [[buffer(1)]],
                         device int* out [[buffer(2)]], uint g [[thread_position_in_grid]]) {
  out[g] = x[idx[g]];
}
'''
lib, _ = dev.newLibraryWithSource_options_error_(src, None, None)
pso, _ = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("my_gather_op"), None)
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
    ctrl = tmp_path / "ctrl.jsonl"
    ds_ctrl = record(prog, ctrl, dedupe_n=2, keep_kernels=None)
    assert len(ds_ctrl) == 4
    assert all(d.extra.get("skipped") == "dedupe" or not all(b.exact() for b in d.buffers) for d in ds_ctrl[2:])

    rec = tmp_path / "wild.jsonl"
    ds = record(prog, rec, dedupe_n=2, keep_kernels=["*gather*"])
    assert len(ds) == 4
    assert all(not d.extra.get("skipped") and all(b.exact() for b in d.buffers) for d in ds)
