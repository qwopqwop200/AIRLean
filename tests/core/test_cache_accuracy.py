"""Regression tests for cache.py cross-run hit rate, dylib/linked invalidation,
zero-decompression Blob keying, split ctx_a/ctx_b, chained Stage B caching, and preserving
gres for triage_suspects / cross_oracle_disagreements on Stage A cache hits."""
from __future__ import annotations

import hashlib
import json
import struct
import zlib
from pathlib import Path

from forged import fault

from airlean import analyze
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.engine import cache
from airlean.engine.pipeline import DispatchReport
from airlean.gpu.check import GpuCheck
from airlean.record import reader as recording

SRC = "kernel void k(device float *a [[buffer(0)]]) {}"


def _launch(seq: int, *, data=b"\0" * 16, gpu_address=None, library_path=None, source=SRC,
            compile_options=None, extra=None, pointer_fixups=None, resources=None) -> Dispatch:
    b = BufferBinding(0, 16, offset=0, buffer_id=f"0x{seq:x}", data=data,
                      data_valid=data is not None, gpu_address=gpu_address)
    return Dispatch(
        kernel="k", source=source, library_path=library_path,
        compile_options=compile_options or {},
        buffers=[b], resources=resources or [], pointer_fixups=pointer_fixups or [],
        seq=seq, pid=100 + seq, origin=f"rec:pid={100 + seq}",
        extra=dict(extra or {}),
    )


def test_cross_run_hit_ignores_random_gpu_address_library_path_and_python_site(tmp_path: Path):
    lib1 = tmp_path / "run1" / "k.metallib"
    lib2 = tmp_path / "run2" / "k.metallib"
    lib1.parent.mkdir()
    lib2.parent.mkdir()
    lib1.write_bytes(b"MTLB_IDENTICAL_BYTES")
    lib2.write_bytes(b"MTLB_IDENTICAL_BYTES")

    d1 = _launch(1, source=None, library_path=str(lib1), gpu_address=0x1_0000_1000,
                 extra={"python": {"at": "a.py:10", "op": "add"}})
    d2 = _launch(2, source=None, library_path=str(lib2), gpu_address=0x7_DEAD_BEE0,
                 extra={"python": {"at": "b.py:99", "op": "add"}})
    assert cache.launch_key(d1, "ctx") == cache.launch_key(d2, "ctx") is not None

    # When pointer_fixups or resources are present, gpu_address remains keyed for soundness
    r1 = BufferBinding(0, 16, buffer_id="0x10", data=b"\0" * 16, data_valid=True, gpu_address=0x1_0000_2000)
    r2 = BufferBinding(0, 16, buffer_id="0x20", data=b"\0" * 16, data_valid=True, gpu_address=0x2_0000_2000)
    dp1 = _launch(1, gpu_address=0x1_0000_1000, resources=[r1],
                  pointer_fixups=[{"in": "buffer", "index": 0, "offset": 0, "target": "0x10", "target_offset": 0}])
    dp2 = _launch(2, gpu_address=0x2_0000_1000, resources=[r2],
                  pointer_fixups=[{"in": "buffer", "index": 0, "offset": 0, "target": "0x20", "target_offset": 0}])
    assert cache.launch_key(dp1, "ctx") != cache.launch_key(dp2, "ctx")


def test_dylib_modification_invalidates_code_hash(tmp_path: Path):
    dylib = tmp_path / "libhelper.metallib"
    dylib.write_bytes(b"MTLB_V1")

    d = _launch(1, compile_options={"libraries": [{"install_name": "libhelper", "library_path": str(dylib)}]})
    h1 = cache.code_hash(d)
    assert h1 is not None

    # Modifying the dylib file in place at the same path must change code_hash (no stale hit)
    dylib.write_bytes(b"MTLB_V2_FIXED")
    h2 = cache.code_hash(d)
    assert h2 is not None and h2 != h1

    # Missing or unknown dylib returns None (never cached unsafely)
    dylib.unlink()
    assert cache.code_hash(d) is None
    d_unknown = _launch(1, extra={"preloaded_libraries": [{"install_name": "libx", "unknown": True}]})
    assert cache.code_hash(d_unknown) is None


def test_linked_pipeline_is_content_hashed_and_cached(tmp_path: Path):
    lib = tmp_path / "vis.metallib"
    lib.write_bytes(b"VIS_V1")
    d1 = _launch(1, extra={"linked_functions": [{"name": "helper", "library_path": str(lib)}]})
    d2 = _launch(2, extra={"linked_functions": [{"name": "helper", "library_path": str(lib)}]})
    h1 = cache.code_hash(d1)
    assert h1 is not None and h1 == cache.code_hash(d2)
    assert cache.launch_key(d1, "ctx") == cache.launch_key(d2, "ctx") is not None

    # Modifying the linked library invalidates the key
    lib.write_bytes(b"VIS_V2_CHANGED")
    assert cache.code_hash(d1) != h1


def test_blob_launch_key_avoids_decompression(tmp_path: Path, monkeypatch):
    payload = b"ABCD" * 512
    rec = tmp_path / "r.jsonl"
    blobs = tmp_path / "r.jsonl.blobs"
    bid = hashlib.sha256(b"\x00" + payload).digest()[:16]
    comp = zlib.compress(payload, 1)
    blobs.write_bytes(struct.pack("<16sIIBB2x", bid, len(payload), len(comp), 0, 1) + comp)
    (tmp_path / "r.jsonl.meta.jsonl").write_text(json.dumps({
        "phase": "start", "pid": 1, "epoch": 0, "format": "airlean-recording",
        "format_version": "2.0", "requires": ["snapshot-validity", "blob-store"],
    }) + "\n")
    rec.write_text(json.dumps({
        "fmt": 2, "pid": 1, "epoch": 0, "seq": 0, "kernel": "k", "source": SRC,
        "grid": [1, 1, 1], "threads_per_threadgroup": [1, 1, 1],
        "buffers": [{
            "index": 0, "length": len(payload), "offset": 0, "alloc_length": len(payload),
            "buffer_id": "0x1", "data_valid": True,
            "blob": {"id": bid.hex(), "start": 0, "len": len(payload)},
        }],
    }) + "\n")
    recording._close_stores()
    recording._cache.clear()
    recording._cached[0] = 0
    (d,) = recording.read_dispatches(rec)

    def fail_get(self):
        raise AssertionError("launch_key must not decompress format-2 Blob")

    monkeypatch.setattr(recording.Blob, "get", fail_get)
    key = cache.launch_key(d, "ctx")
    assert key is not None


def test_split_ctx_a_ctx_b_preserves_independent_hits(tmp_path: Path, monkeypatch):
    monkeypatch.delenv("AIRLEAN_NO_GPU", raising=False)
    monkeypatch.setattr(cache, "ROOT", tmp_path / "cache")
    ran_a, ran_b = [], []

    def fake_check(ds, only=None, **kw):
        out = []
        for d in ds:
            if only is None or d.key() in only:
                ran_a.append(d.key())
                out.append(GpuCheck(d, "ok", True))
        return out

    def fake_sem(args):
        d = args[0]
        ran_b.append(d.key())
        return DispatchReport(dispatch=analyze.without_snapshots(d), ll=None, how="stub", tgs=(1, 1))

    monkeypatch.setattr("airlean.gpu.check.check_dispatches", fake_check)
    monkeypatch.setattr(analyze, "_sem_one", fake_sem)

    # First run populates both A and B
    analyze.run_pipeline([_launch(1)], None, analyze.Options(
        gpu=True, sem=True, hazard=False, canaries=False, repeats=3, sem_time_limit=60, workers=1, cache=True))
    assert len(ran_a) == 1 and len(ran_b) == 1

    # Changing sem_time_limit invalidates B only -> Stage A still hits cache!
    analyze.run_pipeline([_launch(2)], None, analyze.Options(
        gpu=True, sem=True, hazard=False, canaries=False, repeats=3, sem_time_limit=120, workers=1, cache=True))
    assert len(ran_a) == 1 and len(ran_b) == 2

    # Changing repeats invalidates A only -> Stage B still hits cache!
    analyze.run_pipeline([_launch(3)], None, analyze.Options(
        gpu=True, sem=True, hazard=False, canaries=False, repeats=5, sem_time_limit=120, workers=1, cache=True))
    assert len(ran_a) == 2 and len(ran_b) == 2


def test_chained_stage_b_is_cached_and_cached_stage_a_preserves_cross_oracle(tmp_path: Path, monkeypatch):
    monkeypatch.setattr(cache, "ROOT", tmp_path / "cache")
    ran_b = []

    def fake_check(ds, only=None, **kw):
        out = []
        for d in ds:
            if only is None or d.key() in only:
                # Reconstruct exact input for chained dispatch
                out.append(GpuCheck(d, "ok", True, inputs={0: b"\x01" * 16}))
        return out

    def fake_sem(args):
        d = args[0]
        ran_b.append(d.key())
        r = DispatchReport(dispatch=analyze.without_snapshots(d), ll=None, how="stub", tgs=(1, 1))
        r.findings = [fault("oob-read", DEFINITE, d.kernel, "read past end", line=3,
                            thread=((0, 0, 0), (0, 0, 0)), dispatch_origin=d.origin)]
        r.symb_findings = []
        return r

    monkeypatch.setattr("airlean.gpu.check.check_dispatches", fake_check)
    monkeypatch.setattr(analyze, "_sem_one", fake_sem)
    monkeypatch.setattr(analyze, "lean_replay", lambda *a, **k: None)

    # 1. Chained dispatch (data=None at record time) gets reconstructed by Stage A -> Stage B caches it
    d_chain1 = _launch(1, data=None)
    d_chain2 = _launch(2, data=None)
    analyze.analyze_dispatches([d_chain1], gpu=True, sem=True, repeats=1, workers=1,
                               cache_ctx_a="a", cache_ctx_b="b")
    analyze.analyze_dispatches([d_chain2], gpu=True, sem=True, repeats=1, workers=1,
                               cache_ctx_a="a", cache_ctx_b="b")
    assert len(ran_b) == 1

    # 2. Cached Stage A hit preserves gres so cross_oracle_disagreements still fires
    d_exact1 = _launch(3, data=b"\x02" * 16)
    d_exact2 = _launch(4, data=b"\x02" * 16)
    r1 = analyze.analyze_dispatches([d_exact1], gpu=True, sem=True, repeats=1, workers=1,
                                    cache_ctx_a="a2", cache_ctx_b="b2")
    assert len(r1.disagreements) == 1
    r2 = analyze.analyze_dispatches([d_exact2], gpu=True, sem=True, repeats=1, workers=1,
                                    cache_ctx_a="a2", cache_ctx_b="b2")
    assert r2.coverage.from_cache == 1
    assert len(r2.disagreements) == 1
    assert r2.findings[0].kind == "oob-read"
    assert r2.findings[0].tier == r1.findings[0].tier
