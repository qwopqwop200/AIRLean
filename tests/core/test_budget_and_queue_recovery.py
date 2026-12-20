"""Tests for --budget deadline propagation into Stage A GPU timeouts & Phase 2 drain,
and automatic in-process Metal command queue recovery after a timeout."""
from __future__ import annotations

import struct
import threading
import time

import pytest

from airlean.dispatch import BufferBinding, Dispatch
from airlean.gpu import runner
from airlean.gpu.check import ValidationWorker, check_dispatches


def _make_dispatch(seq: int, src: str, n: int = 8) -> Dispatch:
    raw = struct.pack(f"<{n}f", *[float(i) for i in range(n)])
    return Dispatch(
        seq=seq, kernel="k", library_kind="source", source=src,
        dispatch_kind="threads", grid=(n, 1, 1), threads_per_threadgroup=(n, 1, 1),
        buffers=[
            BufferBinding(index=0, length=n * 4, offset=0, buffer_id=f"0xa{seq}",
                          alloc_length=n * 4, data=raw, data_valid=True),
            BufferBinding(index=1, length=n * 4, offset=0, buffer_id=f"0xb{seq}",
                          alloc_length=n * 4, data=bytes(n * 4), data_valid=True),
        ],
    )


def test_deadline_clamps_stage_a_timeouts_and_stops_phase2_drain(monkeypatch):
    """When `deadline` is set, Stage A clamps every GPU call's timeout_s to the remaining
    budget and aborts Phase 2 collect(0) promptly once the budget expires."""
    plain_timeouts: list[float] = []
    val_timeouts: list[float] = []
    closed = []
    stop_val = threading.Event()

    def fake_run_on_gpu(d, **kw):
        plain_timeouts.append(kw["timeout_s"])
        return runner.GpuResult(status="ok", buffers_out={0: d.buffer(0).data, 1: d.buffer(1).data})

    def fake_val_run(self, d, *, code=None, inputs=None, timeout_s=120):
        val_timeouts.append(timeout_s)
        # Simulate a slow validation worker that would overrun budget if collect(0) waited.
        stop_val.wait(timeout=10.0)
        return runner.GpuResult(status="ok")

    def fake_close(self):
        closed.append(self)
        stop_val.set()

    monkeypatch.setattr(runner, "run_on_gpu", fake_run_on_gpu)
    monkeypatch.setattr("airlean.gpu.check._producer_uses_atomics", lambda *a, **k: False)
    monkeypatch.setattr(ValidationWorker, "run", fake_val_run)
    monkeypatch.setattr(ValidationWorker, "close", fake_close)

    src = "kernel void k(device float* a [[buffer(0)]], device float* b [[buffer(1)]]) {}"
    ds = [_make_dispatch(i, src) for i in range(4)]
    budget_s = 0.6
    t0 = time.monotonic()
    res = check_dispatches(ds, timeout_s=120, repeats=0, plain_isolate=False,
                           validate=True, workers=2, dedupe=False, deadline=t0 + budget_s)
    elapsed = time.monotonic() - t0

    assert plain_timeouts, "expected at least one Phase-1 plain run"
    assert all(t <= budget_s + 0.05 for t in plain_timeouts), plain_timeouts
    assert val_timeouts, "expected at least one Phase-2 validation run"
    assert all(t <= budget_s + 0.05 for t in val_timeouts), val_timeouts
    assert elapsed < 5.0, f"Phase 2 drain waited for full worker sleep instead of closing: {elapsed:.2f}s"
    assert closed, "expected validation workers to be closed on budget expiry"
    assert all(r is not None for r in res)


def test_reset_queue_replaces_main_and_worker_queues():
    """_reset_queue replaces st['queue'] on the main thread and _THREAD_LOCAL.queue on workers."""
    created = []

    class FakeDev:
        def newCommandQueue(self):
            q = object()
            created.append(q)
            return q

    dev = FakeDev()
    q0 = dev.newCommandQueue()
    st = {"dev": dev, "queue": q0}
    runner._reset_queue(st)
    assert st["queue"] is not q0

    worker_qs = []

    def worker():
        w0 = runner._queue(st)
        runner._reset_queue(st)
        w1 = runner._queue(st)
        worker_qs.append((w0, w1))

    t = threading.Thread(target=worker)
    t.start()
    t.join()
    w0, w1 = worker_qs[0]
    assert w1 is not w0 and w1 is not st["queue"]


@pytest.mark.gpu
def test_inprocess_queue_recovers_after_timeout():
    """An in-process timeout replaces the poisoned MTLCommandQueue so the very next
    in-process launch succeeds cleanly."""
    slow_src = """
    #include <metal_stdlib>
    using namespace metal;
    kernel void k(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                  uint i [[thread_position_in_grid]]) {
        float acc = a[i];
        for (uint n = 0; n < 40000000u; ++n) {
            acc = fma(acc, 1.0000001f, 0.0000001f);
        }
        out[i] = acc;
    }
    """
    fast_src = """
    #include <metal_stdlib>
    using namespace metal;
    kernel void k(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                  uint i [[thread_position_in_grid]]) {
        out[i] = a[i] * 2.0f + 3.0f;
    }
    """
    # Warm up Metal state and capture the initial queue object.
    d_fast = _make_dispatch(1, fast_src)
    r0 = runner.run_on_gpu(d_fast, isolate=False, timeout_s=10)
    assert r0.status == "ok", r0.error
    old_queue = runner._STATE["queue"]

    # Force a short in-process timeout (bounded kernel finishes quickly on GPU).
    d_slow = _make_dispatch(2, slow_src)
    r_slow = runner.run_on_gpu(d_slow, isolate=False, timeout_s=0.005)
    assert r_slow.status == "timeout", r_slow
    assert runner._STATE["queue"] is not old_queue, "expected _STATE['queue'] to be recreated after timeout"

    # Immediately run a clean kernel in-process on the recovered queue.
    r_next = runner.run_on_gpu(d_fast, isolate=False, timeout_s=10)
    assert r_next.status == "ok", r_next.error
    got = struct.unpack("<8f", r_next.buffers_out[1])
    assert got == tuple(float(i) * 2.0 + 3.0 for i in range(8))
