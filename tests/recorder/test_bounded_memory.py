"""Unit tests for memory-bounded input storage, zero-copy launch handoff, and
memory-aware worker capping."""
from __future__ import annotations

import json
import os
import pickle
from pathlib import Path

from airlean import analyze
from airlean.dispatch import BufferBinding, ContentStore, DiskBytes, Dispatch, LazyBytes, SharedBytes, stored
from airlean.gpu import check as gpucheck
from airlean.lean import monitor as monitorlean


def _dispatch_with(data, length: int | None = None, *, valid: bool = True) -> Dispatch:
    n = length if length is not None else len(data)
    b = BufferBinding(index=0, length=n, alloc_length=n, buffer_id="b0", data=data, data_valid=valid)
    return Dispatch(kernel="k", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1), buffers=[b])


def test_content_store_dedupes_and_disk_bytes_pickle_is_tiny(tmp_path: Path):
    store = ContentStore(tmp_path / "store")
    payload = bytes(range(256)) * (8 * 1024)  # 2 MiB
    ref1 = store.put(payload)
    ref2 = store.put(memoryview(payload))
    ref3 = store.put(ref1)

    assert isinstance(ref1, DiskBytes)
    assert ref1 is ref2 is ref3
    assert len(ref1) == len(payload)
    assert len(list((tmp_path / "store").glob("*.bin"))) == 1
    assert ref1.get() == payload

    blob = pickle.dumps(ref1)
    assert len(blob) < 512
    back = pickle.loads(blob)
    assert isinstance(back, DiskBytes)
    assert back.path == ref1.path
    assert len(back) == len(payload)
    assert back.get() == payload


def test_with_reconstructed_inputs_preserves_disk_bytes(tmp_path: Path):
    store = ContentStore(tmp_path / "store")
    payload = b"ABCD" * 32
    ref = store.put(payload)

    d = _dispatch_with(None, length=len(payload), valid=False)
    chk = gpucheck.GpuCheck(dispatch=d, status="ok", inputs_exact=True, inputs={0: ref})
    d2 = gpucheck.with_reconstructed_inputs(d, chk)

    assert stored(d2.buffers[0]) is ref
    assert d2.buffers[0].exact()
    assert d2.buffers[0].data == payload


def test_write_launch_hardlinks_disk_bytes_and_skips_base64_load(tmp_path: Path):
    class CountingDiskBytes(DiskBytes):
        reads = 0

        def get(self) -> bytes:
            type(self).reads += 1
            return super().get()

    store = ContentStore(tmp_path / "store")
    payload = b"\x11\x22\x33\x44" * 2048
    ref = store.put(payload)
    tracked = CountingDiskBytes(ref.path, len(ref))
    d = _dispatch_with(tracked, length=len(payload))

    from airlean.engine.runopts import SemOptions
    out = tmp_path / "launch"
    monitorlean.write_launch(out, tmp_path / "k.ll", d, [(0, 0, 0)], 1000, 0, SemOptions())

    assert CountingDiskBytes.reads == 0
    bin_path = out / "b0.bin"
    assert bin_path.read_bytes() == payload
    assert os.stat(bin_path).st_ino == os.stat(ref.path).st_ino
    dj = json.loads((out / "dispatch.json").read_text())
    assert dj["buffers"][0]["data"] is None
    launch = json.loads((out / "launch.json").read_text())
    assert ["buffers", 0, "data", "b0.bin"] in launch["snapshots"]


def test_spill_dispatch_moves_large_in_memory_without_mutating_original(tmp_path: Path):
    class AlreadyOnDisk(LazyBytes):
        def __len__(self) -> int:
            return 256 * 1024

        def get(self) -> bytes:
            raise AssertionError("already disk-backed LazyBytes must not be read by _spill_dispatch")

    store = ContentStore(tmp_path / "store")
    big = b"\x5a" * (128 * 1024)
    small = b"\x3c" * 1024
    b_big = BufferBinding(index=0, length=len(big), alloc_length=len(big), data=SharedBytes(memoryview(big)),
                          data_valid=True)
    b_small = BufferBinding(index=1, length=len(small), alloc_length=len(small), data=small, data_valid=True)
    b_lazy = BufferBinding(index=2, length=256 * 1024, alloc_length=256 * 1024, data=AlreadyOnDisk(), data_valid=True)
    d = Dispatch(kernel="k", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1), buffers=[b_big, b_small, b_lazy])

    d2 = analyze._spill_dispatch(d, store)

    assert d2 is not d
    assert isinstance(stored(d2.buffers[0]), DiskBytes)
    assert isinstance(stored(d.buffers[0]), SharedBytes)
    assert stored(d2.buffers[1]) is small
    assert isinstance(stored(d2.buffers[2]), AlreadyOnDisk)
    assert d2.buffers[0].data == big


def test_memory_workers_caps_large_launches(monkeypatch):
    def fake_launch(nbytes: int) -> Dispatch:
        b = BufferBinding(index=0, length=nbytes, alloc_length=nbytes, data=None, data_valid=False)
        return Dispatch(kernel="k", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1), buffers=[b])

    small = [fake_launch(1024) for _ in range(16)]
    assert analyze._memory_workers(small, 8, budget_bytes=4 * 1024**3) == 8

    # 8 launches each needing ~4 * 512 MiB = 2 GiB -> under 4 GiB budget, cap at 2 workers
    huge = [fake_launch(512 * 1024**2) for _ in range(8)]
    assert analyze._memory_workers(huge, 8, budget_bytes=4 * 1024**3) == 2

    # Even if a single launch exceeds budget, always keep at least 1 worker
    giant = [fake_launch(2 * 1024**3) for _ in range(4)]
    assert analyze._memory_workers(giant, 8, budget_bytes=1 * 1024**3) == 1

    # Env override works
    monkeypatch.setenv("AIRLEAN_MEM_BUDGET_MB", "1024")
    assert analyze._mem_budget_bytes() == 1024 * 1024**2
    assert analyze._memory_workers(small, 8) == 4
