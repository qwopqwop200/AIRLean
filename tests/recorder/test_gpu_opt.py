"""Regression tests for selective GPU readback, readonly copy-on-write Chained weights,
MTLBuffer pool with buffer reset/isolation, batched QUIET drain, and zero-copy blob_dir IPC."""
from __future__ import annotations

import os
import struct
import time
from pathlib import Path

import pytest

from airlean.dispatch import BufferBinding, DiskBytes, Dispatch, LazyBytes
from airlean.gpu import check as gpucheck
from airlean.gpu import runner
from airlean.report import perf

SCALE_SRC = """
#include <metal_stdlib>
using namespace metal;
kernel void scale_ro(device const float* w [[buffer(0)]],
                     device float* out [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    out[i] = w[i] * 2.0f;
}
"""

DIRTY_AND_CLEAN_SRC = """
#include <metal_stdlib>
using namespace metal;
kernel void write_dirty(device uint* a [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    a[i] = 0xDEADBEEFu;
}
kernel void copy_check(device const uint* src [[buffer(0)]],
                       device uint* dst [[buffer(1)]],
                       uint i [[thread_position_in_grid]]) {
    dst[i] = src[i];
}
kernel void oob_bug(device uint* a [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    if (i == 0) a[100000] = 42u;
}
"""


def test_chained_from_readonly_is_copy_on_write():
    reads = []

    class TrackLazy(LazyBytes):
        def __init__(self, payload: bytes):
            self._p = payload

        def __len__(self) -> int:
            return len(self._p)

        def get(self) -> bytes:
            reads.append(len(self._p))
            return self._p

    payload = bytes(range(64))
    ref = TrackLazy(payload)
    st = gpucheck.Chained.from_readonly(64, 0, ref)
    # No bytearray allocated and no lazy read performed until read/write
    assert st.data is None
    assert st.size == 64
    assert st.has(0, 64)
    assert reads == []

    # Read works without allocating st.data
    assert st.read(4, 12) == payload[4:12]
    assert st.data is None
    assert len(reads) == 1

    # Write materializes copy-on-write and preserves untouched bytes
    assert st.write(8, b"\xff\xff")
    assert st.data is not None
    assert st.read(4, 12) == payload[4:8] + b"\xff\xff" + payload[10:12]


def test_request_and_perf_job_use_zero_copy_blob_dir(tmp_path: Path):
    blob_file = tmp_path / "weights.bin"
    blob_file.write_bytes(b"\x11\x22\x33\x44" * 64)
    disk = DiskBytes(str(blob_file), 256)
    d = Dispatch(
        kernel="scale_ro", dispatch_kind="threads", grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1),
        source=SCALE_SRC,
        buffers=[
            BufferBinding(index=0, length=256, alloc_length=256, data=disk, data_valid=True, buffer_id="0x1"),
            BufferBinding(index=1, length=256, alloc_length=256, data=bytes(256), data_valid=True, buffer_id="0x2"),
        ],
    )
    bd = tmp_path / "ipc"
    req = runner._request(d, "source", SCALE_SRC, {}, 10.0, False, {1}, blob_dir=bd, blob_outputs=True)
    assert req["inputs"] == []
    assert req["outputs"] == [1]
    assert req["blob_outputs"] is True
    assert req["dispatch"]["buffers"][0]["data"] is None
    snap_path = bd / req["snapshot_files"][0][3]
    assert os.stat(snap_path).st_ino == os.stat(blob_file).st_ino

    pdir = tmp_path / "perf_ipc"
    pjob = perf._job(d, blob_dir=pdir, subdir="j0")
    assert pjob["_blob_subdir"] == "j0"
    assert pjob["dispatch"]["buffers"][0]["data"] is None
    psnap = pdir / "j0" / pjob["snapshot_files"][0][3]
    assert os.stat(psnap).st_ino == os.stat(blob_file).st_ino


@pytest.mark.toolchain
def test_writable_indices_excludes_readonly_weights():
    d = Dispatch(
        kernel="scale_ro", dispatch_kind="threads", grid=(16, 1, 1), threads_per_threadgroup=(16, 1, 1),
        source=SCALE_SRC,
        buffers=[
            BufferBinding(index=0, length=64, alloc_length=64, data=bytes(64), data_valid=True, buffer_id="0x1"),
            BufferBinding(index=1, length=64, alloc_length=64, data=bytes(64), data_valid=True, buffer_id="0x2"),
        ],
    )
    assert gpucheck._writable_indices(d) == {1}

    # Aliasing: if both bindings share the same buffer_id, both indices stay writable
    d_alias = Dispatch(
        kernel="scale_ro", dispatch_kind="threads", grid=(16, 1, 1), threads_per_threadgroup=(16, 1, 1),
        source=SCALE_SRC,
        buffers=[
            BufferBinding(index=0, length=64, alloc_length=64, data=bytes(64), data_valid=True, buffer_id="0x1"),
            BufferBinding(index=1, length=64, alloc_length=64, data=bytes(64), data_valid=True, buffer_id="0x1"),
        ],
    )
    assert gpucheck._writable_indices(d_alias) == {0, 1}


@pytest.mark.gpu
def test_mtlbuffer_pool_zero_contamination_on_reuse():
    """Pooled MTLBuffers are strictly zero-filled on reuse so dirty bytes from a prior
    dispatch never leak into a later dispatch with missing or shorter input data."""
    n = 1024
    sz = n * 4
    st = runner._metal()
    pool = st["bufpool"]
    pool.clear()
    hits_before = pool.hits

    d_dirty = Dispatch(
        kernel="write_dirty", dispatch_kind="threads", grid=(n, 1, 1), threads_per_threadgroup=(64, 1, 1),
        source=DIRTY_AND_CLEAN_SRC,
        buffers=[BufferBinding(index=0, length=sz, alloc_length=sz, data=bytes(sz), data_valid=True, buffer_id="0x1")],
    )
    r1 = runner.run_on_gpu(d_dirty, isolate=False, timeout_s=10.0)
    assert r1.status == "ok", r1.error
    assert struct.unpack("<4I", r1.buffers_out[0][:16]) == (0xDEADBEEF,) * 4

    # Second dispatch uses the exact same 4096-byte buffer size with data=None (must read zeros!)
    d_clean = Dispatch(
        kernel="copy_check", dispatch_kind="threads", grid=(n, 1, 1), threads_per_threadgroup=(64, 1, 1),
        source=DIRTY_AND_CLEAN_SRC,
        buffers=[
            BufferBinding(index=0, length=sz, alloc_length=sz, data=None, data_valid=False, buffer_id="0x2"),
            BufferBinding(index=1, length=sz, alloc_length=sz, data=None, data_valid=False, buffer_id="0x3"),
        ],
    )
    r2 = runner.run_on_gpu(d_clean, isolate=False, timeout_s=10.0, outputs={1})
    assert r2.status == "ok", r2.error
    assert pool.hits > hits_before, "expected MTLBuffer pool hit on matching exact buffer size"
    assert 0 not in r2.buffers_out and 1 in r2.buffers_out
    assert r2.buffers_out[1] == bytes(sz), "dirty bytes leaked from pooled MTLBuffer!"


@pytest.mark.gpu
def test_selective_readback_and_blob_ipc_isolated_and_perf():
    w = struct.pack("<16f", *[float(i + 1) for i in range(16)])
    d = Dispatch(
        kernel="scale_ro", dispatch_kind="threads", grid=(16, 1, 1), threads_per_threadgroup=(16, 1, 1),
        source=SCALE_SRC,
        buffers=[
            BufferBinding(index=0, length=64, alloc_length=64, data=w, data_valid=True, buffer_id="0x1"),
            BufferBinding(index=1, length=64, alloc_length=64, data=bytes(64), data_valid=True, buffer_id="0x2"),
        ],
    )
    # Isolated subprocess via zero-copy blob_dir IPC + selective readback of buffer 1 only
    r = runner.run_on_gpu(d, isolate=True, timeout_s=20.0, outputs={1})
    assert r.status == "ok", r.error
    assert 0 not in r.buffers_out and 1 in r.buffers_out
    assert struct.unpack("<16f", r.buffers_out[1]) == tuple(float((i + 1) * 2) for i in range(16))

    # perf._time_batch uses zero-copy blob_dir IPC cleanly
    (times,) = perf._time_batch([d])
    assert isinstance(times, list) and len(times) == perf.TIME_RUNS
    assert all(isinstance(t, float) and t >= 0.0 for t in times)


@pytest.mark.gpu
def test_validation_worker_batched_quiet_drain_clean_and_buggy():
    clean_d = Dispatch(
        kernel="scale_ro", dispatch_kind="threads", grid=(16, 1, 1), threads_per_threadgroup=(16, 1, 1),
        source=SCALE_SRC,
        buffers=[
            BufferBinding(index=0, length=64, alloc_length=64, data=bytes(64), data_valid=True, buffer_id="0x1"),
            BufferBinding(index=1, length=64, alloc_length=64, data=bytes(64), data_valid=True, buffer_id="0x2"),
        ],
    )
    buggy_d = Dispatch(
        kernel="oob_bug", dispatch_kind="threads", grid=(16, 1, 1), threads_per_threadgroup=(16, 1, 1),
        source=DIRTY_AND_CLEAN_SRC,
        buffers=[
            BufferBinding(index=0, length=64, alloc_length=64, data=bytes(64), data_valid=True, buffer_id="0x9"),
        ],
    )
    w = gpucheck.ValidationWorker()
    try:
        # Warm up the worker process first
        assert w.run(clean_d, timeout_s=30.0).status == "ok"

        # Batch of 6 clean launches pays QUIET (0.25s) once instead of 6 * 0.25s = 1.5s
        t0 = time.monotonic()
        res_clean = w.run_batch([(clean_d, None, {}, 30.0)] * 6)
        elapsed = time.monotonic() - t0
        assert all(r.status == "ok" for r in res_clean)
        assert elapsed < 1.2, f"batched QUIET drain took too long: {elapsed:.2f}s"

        # Mixed batch with an OOB bug attributes validation ONLY to the buggy launch
        res_mix = w.run_batch([
            (clean_d, None, {}, 30.0),
            (buggy_d, None, {}, 30.0),
            (clean_d, None, {}, 30.0),
        ])
        assert res_mix[0].status == "ok"
        assert res_mix[1].status == "validation"
        assert res_mix[2].status == "ok"
    finally:
        w.close()
