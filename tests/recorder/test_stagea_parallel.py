"""Regression tests for Stage A Phase-1 wave parallelism under plain_isolate=False,
thread-safe runner._STATE, and addCompletedHandler_ event completion."""
from __future__ import annotations

import concurrent.futures as cf
import struct
import threading
import time

import pytest

from airlean.dispatch import BufferBinding, Dispatch
from airlean.gpu import check as gpucheck
from airlean.gpu import runner


def test_wait_completed_uses_handler_without_polling(monkeypatch):
    sleep_calls = []
    monkeypatch.setattr(runner.time, "sleep", lambda s: sleep_calls.append(s))

    class FakeCB:
        def __init__(self, fire: bool):
            self._handlers = []
            self._fire = fire

        def addCompletedHandler_(self, fn):
            self._handlers.append(fn)

        def commit(self):
            if self._fire:
                threading.Timer(0.005, lambda: [h(self) for h in self._handlers]).start()

    assert runner._wait_completed(FakeCB(fire=True), None, 2.0) is True
    assert sleep_calls == []
    assert runner._wait_completed(FakeCB(fire=False), None, 0.02) is False
    assert sleep_calls == []


def test_plain_isolate_false_runs_phase1_waves_in_parallel(monkeypatch):
    """Under plain_isolate=False with workers>1 and >1 independent CB waves, Phase 1
    submits waves concurrently instead of serializing on one thread."""
    src = """
#include <metal_stdlib>
using namespace metal;
kernel void noop(device uint* a [[buffer(0)]], uint i [[thread_position_in_grid]]) { a[i] = i; }
"""
    ds = [
        Dispatch(
            kernel="noop", pid=1, epoch=1, seq=i, command_buffer=i + 1,
            grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1), source=src,
            buffers=[BufferBinding(index=0, length=16, alloc_length=16, data=bytes(16),
                                   data_valid=True, buffer_id=f"0x{i + 1}")],
        )
        for i in range(4)
    ]

    barrier = threading.Barrier(2, timeout=2.0)
    tids = set()
    tids_lock = threading.Lock()
    concurrent_observed = False

    def fake_run_on_gpu(d, **kw):
        nonlocal concurrent_observed
        with tids_lock:
            tids.add(threading.get_ident())
        try:
            barrier.wait()
            concurrent_observed = True
        except threading.BrokenBarrierError:
            pass
        return runner.GpuResult(status="ok", buffers_out={0: bytes(16)})

    monkeypatch.setattr(runner, "run_on_gpu", fake_run_on_gpu)
    out = gpucheck.check_dispatches(ds, validate=False, plain_isolate=False, workers=4)
    assert len(out) == 4
    assert all(r.status == "ok" for r in out)
    assert concurrent_observed, "expected at least 2 Phase-1 waves to overlap under plain_isolate=False"
    assert len(tids) >= 2


@pytest.mark.gpu
def test_concurrent_inprocess_gpu_execution_thread_safe():
    """Concurrent isolate=False calls across 4 threads with distinct kernels and shared _STATE
    complete cleanly with exact outputs via addCompletedHandler_."""
    def make_dispatch(k: int) -> Dispatch:
        src = f"""
#include <metal_stdlib>
using namespace metal;
kernel void add_{k}(device uint* a [[buffer(0)]], uint i [[thread_position_in_grid]]) {{
    a[i] = a[i] + {k + 1}u;
}}
"""
        return Dispatch(
            kernel=f"add_{k}", dispatch_kind="threads", pid=1, epoch=1, seq=k, command_buffer=k + 1,
            grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1), source=src,
            buffers=[BufferBinding(index=0, length=256, alloc_length=256,
                                   data=struct.pack("<64I", *range(64)),
                                   data_valid=True, buffer_id=f"0x{k + 1}")],
        )

    ds = [make_dispatch(k) for k in range(16)]
    t0 = time.monotonic()
    with cf.ThreadPoolExecutor(4) as ex:
        results = list(ex.map(lambda d: runner.run_on_gpu(d, isolate=False, timeout_s=10.0), ds))
    elapsed = time.monotonic() - t0
    assert elapsed < 10.0
    for k, r in enumerate(results):
        assert r.status == "ok", r.error
        got = struct.unpack("<64I", r.buffers_out[0])
        assert got == tuple(i + k + 1 for i in range(64))


@pytest.mark.gpu
def test_parallel_phase1_plain_isolate_false_matches_serial(tmp_path):
    """Multi-CB recording with intra-CB chaining under plain_isolate=False matches serial."""
    import sys

    from airlean.gpu.check import check_dispatches
    from airlean.hazard import events_path, load_traces
    from airlean.record.recorder import record

    prog = r"""
import struct, Metal
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void fill_idx(device int* idx [[buffer(0)]], constant int& bias [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    idx[i] = int(i) + bias;
}
kernel void use_idx(device const int* idx [[buffer(0)]], device const float* src [[buffer(1)]],
                    device float* out [[buffer(2)]], uint i [[thread_position_in_grid]]) {
    out[i] = src[idx[i]];
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
p_fill = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("fill_idx"), None)[0]
p_use = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("use_idx"), None)[0]
q = dev.newCommandQueue()
for N, bias in ((32, 0), (36, 0), (40, 100000), (44, 0)):
    idx = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
    src = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
    out = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
    src.contents().as_buffer(N * 4)[:] = struct.pack(f"<{N}f", *range(N))
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(p_fill)
    enc.setBuffer_offset_atIndex_(idx, 0, 0)
    enc.setBytes_length_atIndex_(struct.pack("<i", bias), 4, 1)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(min(N, 32), 1, 1))
    enc.setComputePipelineState_(p_use)
    enc.setBuffer_offset_atIndex_(idx, 0, 0)
    enc.setBuffer_offset_atIndex_(src, 0, 1)
    enc.setBuffer_offset_atIndex_(out, 0, 2)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(min(N, 32), 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
"""
    rec = tmp_path / "cbs_inproc.jsonl"
    ds = record([sys.executable, "-c", prog], rec)
    assert len(ds) == 8
    evs = load_traces(events_path(rec))
    serial = check_dispatches(ds, repeats=2, plain_isolate=False, workers=1, events=evs)
    par = check_dispatches(ds, repeats=2, plain_isolate=False, workers=4, events=evs)

    def _sig(rs):
        return [(r.dispatch.seq, r.status, r.inputs_exact, sorted((f.kind, f.tier) for f in r.findings)) for r in rs]

    assert _sig(par) == _sig(serial)
    assert any(f.kind == "oob-read" for r in par for f in r.findings)
