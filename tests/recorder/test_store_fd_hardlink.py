"""Regression tests for persistent Store fd and single format-2 Blob materialization
with zero-copy hardlinks via ContentStore."""
from __future__ import annotations

import hashlib
import json
import os
import struct
import zlib
from pathlib import Path

import pytest

from airlean.dispatch import ContentStore, DiskBytes, use_content_store
from airlean.engine import cache
from airlean.engine.runopts import SemOptions
from airlean.errors import ToolError
from airlean.lean import monitor as monitorlean
from airlean.record import reader as recording


def _put_record(fh, data: bytes, *, kind: int = 0, compress: bool = True) -> bytes:
    bid = hashlib.sha256(bytes([kind]) + data).digest()[:16]
    stored_bytes = zlib.compress(data, 1) if compress else data
    codec = 1 if compress else 0
    fh.write(struct.pack("<16sIIBB2x", bid, len(data), len(stored_bytes), kind, codec))
    fh.write(stored_bytes)
    return bid


def _make_format2_recording(tmp_path: Path, payloads: list[bytes]) -> tuple[Path, list[bytes]]:
    rec = tmp_path / "r.jsonl"
    blobs = tmp_path / "r.jsonl.blobs"
    bids = []
    with open(blobs, "wb") as fh:
        for data in payloads:
            bids.append(_put_record(fh, data, kind=0, compress=True))
    meta = tmp_path / "r.jsonl.meta.jsonl"
    meta.write_text(json.dumps({
        "type": "start", "pid": 1, "epoch": 0, "format": "airlean-rec",
        "format_version": "2.0", "requires": ["snapshot-validity", "blob-store"],
    }) + "\n")
    lines = []
    for i, (data, bid) in enumerate(zip(payloads, bids)):
        lines.append(json.dumps({
            "fmt": 2, "pid": 1, "epoch": 0, "seq": i, "kernel": "k",
            "grid": [1, 1, 1], "threads_per_threadgroup": [1, 1, 1],
            "buffers": [{
                "index": 0, "length": len(data), "offset": 0, "alloc_length": len(data),
                "buffer_id": f"0x{i + 1}", "data_valid": True,
                "blob": {"id": bid.hex(), "start": 0, "len": len(data)},
            }],
        }))
    rec.write_text("\n".join(lines) + "\n")
    return rec, bids


def test_store_keeps_persistent_fd_across_reads(tmp_path: Path, monkeypatch):
    p1 = bytes(range(256)) * 16
    p2 = bytes(reversed(range(256))) * 16
    rec, bids = _make_format2_recording(tmp_path, [p1, p2])
    blobs_path = str(rec) + ".blobs"
    recording._close_stores()
    recording._cache.clear()
    recording._cached[0] = 0

    real_open = os.open
    blob_opens = []

    def counting_open(path, flags, *args, **kw):
        if str(path) == blobs_path:
            blob_opens.append(path)
        return real_open(path, flags, *args, **kw)

    monkeypatch.setattr(os, "open", counting_open)
    st = recording.store((blobs_path, recording._stamp(blobs_path)))
    assert len(blob_opens) == 1
    assert st._fd is not None

    # Repeated cache-missing reads reuse the single open fd without calling os.open again
    for bid, want in [(bids[0], p1), (bids[1], p2), (bids[0], p1)]:
        recording._cache.clear()
        recording._cached[0] = 0
        assert st.read(bid, 0, len(want)) == want
    assert len(blob_opens) == 1

    # In-place modification is still detected via fstat on the persistent fd
    with open(blobs_path, "ab") as fh:
        fh.write(b"\0")
    recording._cache.clear()
    recording._cached[0] = 0
    with pytest.raises(ToolError, match="changed while it was read"):
        st.read(bids[0], 0, len(p1))
    st.close()
    assert st._fd is None


def test_write_launch_materializes_format2_blob_once_and_hardlinks(tmp_path: Path, monkeypatch):
    payload = b"METAL_WEIGHTS_1234" * 256
    rec, _ = _make_format2_recording(tmp_path, [payload])
    recording._close_stores()
    recording._cache.clear()
    recording._cached[0] = 0
    (d,) = recording.read_dispatches(rec)

    reads = []
    real_get = recording.Blob.get

    def counting_get(self):
        reads.append((self.src, self.lo, self.n))
        return real_get(self)

    monkeypatch.setattr(recording.Blob, "get", counting_get)

    store_dir = tmp_path / "cstore"
    cstore = ContentStore(store_dir)
    ll = tmp_path / "k.ll"
    ll.write_text("")

    with use_content_store(cstore):
        # First handoff materializes the format-2 Blob once
        out1 = tmp_path / "launch1"
        monitorlean.write_launch(out1, ll, d, [(0, 0, 0)], 1000, 0, SemOptions())
        assert len(reads) == 1

        # Second handoff in the same process hardlinks with zero Blob.get() calls
        out2 = tmp_path / "launch2"
        monitorlean.write_launch(out2, ll, d, [(0, 0, 0)], 1000, 0, SemOptions())
        assert len(reads) == 1

        # A fresh ContentStore pointing at the same root (spawn worker) also avoids Blob.get()
        worker_store = ContentStore(store_dir)
        ref = worker_store.put(d.buffers[0].__dict__["_data"])
        assert isinstance(ref, DiskBytes)
        assert len(reads) == 1

    ino1 = os.stat(out1 / "b0.bin").st_ino
    ino2 = os.stat(out2 / "b0.bin").st_ino
    ino_ref = os.stat(ref.path).st_ino
    assert ino1 == ino2 == ino_ref
    assert (out1 / "b0.bin").read_bytes() == payload
    assert (out2 / "b0.bin").read_bytes() == payload


def test_content_store_env_does_not_invalidate_cache_context(tmp_path: Path):
    ctx_before = cache.context({"sem": True})
    with use_content_store(ContentStore(tmp_path / "cstore")):
        ctx_during = cache.context({"sem": True})
    assert ctx_before == ctx_during
