"""Targeted regression tests for recorder Python bug audit (BUG061-BUG062, BUG064-BUG069)."""
from __future__ import annotations

import base64
import hashlib
import json
import os
import signal
import struct
import subprocess
import sys
import types
from pathlib import Path

import pytest

from airlean.analyze import Analysis, Coverage
from airlean.dispatch import BufferBinding, Dispatch
from airlean.errors import ToolError
from airlean.gpu.runner import GpuResult
from airlean.record import recorder
from airlean.record.pack import pack_recording, unpack_recording
from airlean.record.reader import _RECORD, dynamic_library_entries, iter_dispatches
from airlean.record.replay import replay_and_compare
from airlean.record.stream import StreamAnalyzer, _segment_closed
from airlean.record.validate import validate


def _write_blob(fh, content: bytes, kind: int = 0) -> str:
    bid = hashlib.sha256(bytes([kind]) + content).digest()[:16]
    fh.write(_RECORD.pack(bid, len(content), len(content), kind, 0))
    fh.write(content)
    return bid.hex()


# --------------------------------------------------------------------------- BUG061


def test_bug061_prune_blobs_reassembles_chunked_linked_blob(tmp_path: Path) -> None:
    """Chunked (kind==1) linked_blob manifests >64 KiB keep nested source_blob/dag_blob refs."""
    rec = tmp_path / "src_rec" / "r.jsonl"
    rec.parent.mkdir(parents=True)
    blobs = Path(f"{rec}.blobs")

    helper_src = b"float helper_fn(float x) { return x + 1.0f; }\n"
    dag_text = b'{"dag":"node_graph"}'
    secret_weight = b"WEIGHT_DATA_" * 8192  # ~98 KiB >= 64 KiB (should be pruned)

    with blobs.open("wb") as bf:
        helper_src_id = _write_blob(bf, helper_src)
        dag_id = _write_blob(bf, dag_text)
        weight_id = _write_blob(bf, secret_weight)

        # Build a linked_blob JSON > 64 KiB so it is stored as a kind==1 manifest of 2 chunks
        linked_spec = {
            "linked_functions": [
                {
                    "name": "helper_fn",
                    "source_blob": helper_src_id,
                    "dag_blob": dag_id,
                    "pad": "x" * 70_000,
                }
            ],
            "linked_groups": {},
        }
        linked_bytes = json.dumps(linked_spec, separators=(",", ":")).encode("utf-8")
        assert len(linked_bytes) > 65536
        c0 = _write_blob(bf, linked_bytes[:65536], kind=0)
        c1 = _write_blob(bf, linked_bytes[65536:], kind=0)
        manifest_payload = bytes.fromhex(c0) + bytes.fromhex(c1)
        linked_manifest_id = _write_blob(bf, manifest_payload, kind=1)

    d = {
        "fmt": 2,
        "pid": 1,
        "epoch": 1,
        "seq": 0,
        "kernel": "k_linked",
        "library_kind": "source",
        "source": "kernel void k_linked() {}",
        "linked_blob": linked_manifest_id,
        "dispatch_kind": "threads",
        "grid": [1, 1, 1],
        "threads_per_threadgroup": [1, 1, 1],
        "buffers": [
            {
                "index": 0,
                "buffer_id": "0x20",
                "length": len(secret_weight),
                "offset": 0,
                "blob": {"id": weight_id, "start": 0, "len": len(secret_weight)},
                "data_valid": True,
            }
        ],
        "bytes_args": [],
        "resources": [],
    }
    rec.write_text(json.dumps(d) + "\n", encoding="utf-8")

    arc = tmp_path / "linked_redacted.tar.gz"
    pack_recording(rec, arc, redact_weights=True, weight_min_bytes=65536)

    unpacked = unpack_recording(arc, tmp_path / "unpacked")
    raw_blobs = Path(f"{unpacked}.blobs").read_bytes()
    assert b"WEIGHT_DATA_" not in raw_blobs

    # Must read cleanly without ToolError: has no blob
    ds = list(iter_dispatches(unpacked))
    assert len(ds) == 1
    lfs = ds[0].extra["linked_functions"]
    assert len(lfs) == 1
    assert lfs[0]["source"] == helper_src.decode()
    assert lfs[0]["dag"] == dag_text.decode()


def test_bug061_prune_blobs_rejects_cyclic_linked_manifest(tmp_path: Path) -> None:
    """Cycle check in _prune_blobs rejects self-referential kind==1 manifests."""
    from airlean.record.pack import _prune_blobs

    blobs = tmp_path / "cyclic.blobs"
    bid = b"\xab" * 16
    with blobs.open("wb") as bf:
        bf.write(_RECORD.pack(bid, 16, 16, 1, 0))
        bf.write(bid)

    with pytest.raises(ToolError, match="cyclic blob manifest"):
        _prune_blobs(blobs, tmp_path / "out.blobs", {bid}, {bid})


# --------------------------------------------------------------------------- BUG062


def test_bug062_pack_unpack_compile_options_libraries_dict_and_str(tmp_path: Path) -> None:
    """compile_options.libraries (both str and nested dict) and preloaded_libraries round-trip."""
    lib_dir = tmp_path / "host_libs"
    lib_dir.mkdir()
    lib_str = lib_dir / "str_dep.metallib"
    lib_outer = lib_dir / "outer.metallib"
    lib_inner = lib_dir / "inner.metallib"
    lib_pre = lib_dir / "pre.metallib"
    for p, tag in ((lib_str, b"STR"), (lib_outer, b"OUTER"), (lib_inner, b"INNER"), (lib_pre, b"PRE")):
        p.write_bytes(b"MTLB" + tag)

    fake_user = "/" + "Users" + "/secret_dev/proj"
    rec = tmp_path / "dyn.jsonl"
    d = {
        "fmt": "2.4",
        "pid": 1,
        "epoch": 1,
        "seq": 0,
        "kernel": "k_dyn",
        "library_kind": "source",
        "source": "kernel void k_dyn() {}",
        "compile_options": {
            "libraries": [
                str(lib_str),
                {
                    "install_name": f"{fake_user}/outer.metallib",
                    "library_kind": "metallib",
                    "library_path": str(lib_outer),
                    "caller_image": f"{fake_user}/libcaller.dylib",
                    "loader_image": f"{fake_user}/libloader.dylib",
                    "compile_options": {
                        "libraries": [
                            {
                                "library_kind": "metallib",
                                "library_path": str(lib_inner),
                            }
                        ]
                    },
                },
            ]
        },
        "preloaded_libraries": [
            {
                "library_kind": "metallib",
                "library_path": str(lib_pre),
                "caller_image": f"{fake_user}/precaller.dylib",
            }
        ],
        "dispatch_kind": "threads",
        "grid": [1, 1, 1],
        "threads_per_threadgroup": [1, 1, 1],
        "buffers": [],
        "bytes_args": [],
        "resources": [],
    }
    rec.write_text(json.dumps(d) + "\n", encoding="utf-8")

    arc = tmp_path / "dyn.tar.gz"
    pack_recording(rec, arc)

    # Delete original files to verify self-contained bundling
    for p in (lib_str, lib_outer, lib_inner, lib_pre):
        p.unlink()

    out_dir = tmp_path / "unpacked"
    unpacked = unpack_recording(arc, out_dir)
    libs_root = (out_dir / "libs").resolve()
    raw = unpacked.read_text(encoding="utf-8")
    assert "secret_dev" not in raw
    assert "host_libs" not in raw

    obj = json.loads(raw.splitlines()[0])
    co_libs = obj["compile_options"]["libraries"]
    assert isinstance(co_libs[0], str)
    assert Path(co_libs[0]).is_file() and Path(co_libs[0]).is_relative_to(libs_root)

    outer_entry = co_libs[1]
    assert Path(outer_entry["library_path"]).is_file()
    assert Path(outer_entry["library_path"]).is_relative_to(libs_root)
    assert outer_entry["caller_image"] == "<redacted>/libcaller.dylib"
    assert outer_entry["loader_image"] == "<redacted>/libloader.dylib"

    inner_entry = outer_entry["compile_options"]["libraries"][0]
    assert Path(inner_entry["library_path"]).is_file()
    assert Path(inner_entry["library_path"]).is_relative_to(libs_root)

    pre_entry = obj["preloaded_libraries"][0]
    assert Path(pre_entry["library_path"]).is_file()
    assert Path(pre_entry["library_path"]).is_relative_to(libs_root)
    assert pre_entry["caller_image"] == "<redacted>/precaller.dylib"

    # Strip the string entry to verify dynamic_library_entries walks the nested dicts cleanly
    obj_dicts = {**obj, "compile_options": {"libraries": [outer_entry]}}
    walked = dynamic_library_entries(obj_dicts)
    assert len(walked) == 3
    assert all(Path(e["library_path"]).is_file() for e in walked)


# --------------------------------------------------------------------------- BUG068


def test_bug068_redact_kernel_mark_with_space_prefix(tmp_path: Path) -> None:
    """`airlean:kernel ` (with space) redacts `file` even outside /Users|/home."""
    rec = tmp_path / "kmark.jsonl"
    rec.write_text("", encoding="utf-8")
    meta = Path(f"{rec}.meta.jsonl")
    label = "airlean:kernel " + json.dumps(
        {"source": "kernel void k() {}", "file": "/opt/acme/internal_repo/my_shader.py"},
        separators=(",", ":"),
    )
    meta.write_text(
        json.dumps({"pid": 1, "epoch": 1, "phase": "start", "format": "airlean-recording",
                    "format_version": "2.5", "dispatches": 0, "command_buffers": 0}) + "\n"
        + json.dumps({"pid": 1, "epoch": 1, "phase": "mark", "seq": 0, "label": label}) + "\n"
        + json.dumps({"pid": 1, "epoch": 1, "phase": "exit", "dispatches": 0, "command_buffers": 0}) + "\n",
        encoding="utf-8",
    )

    arc = tmp_path / "kmark.tar.gz"
    pack_recording(rec, arc)
    unpacked = unpack_recording(arc, tmp_path / "out")
    meta_lines = [json.loads(ln) for ln in Path(f"{unpacked}.meta.jsonl").read_text(encoding="utf-8").splitlines()]
    mark_line = [m for m in meta_lines if m.get("phase") == "mark"][0]
    assert mark_line["label"].startswith("airlean:kernel ")
    payload = json.loads(mark_line["label"][len("airlean:kernel "):])
    assert payload["file"] == "my_shader.py"
    assert "acme" not in mark_line["label"]
    assert "internal_repo" not in mark_line["label"]


# --------------------------------------------------------------------------- BUG064


def test_bug064_stream_discover_natural_sort_and_toctou(tmp_path: Path, monkeypatch) -> None:
    """discover() sorts numeric suffixes naturally on mtime ties and ignores vanished files."""
    names = ["seg10.jsonl", "seg2.jsonl", "seg9.jsonl", "seg1.jsonl", "vanished.jsonl"]
    for name in names:
        p = tmp_path / name
        p.write_text("{}\n", encoding="utf-8")
        os.utime(p, (1000.0, 1000.0))

    vanished = tmp_path / "vanished.jsonl"
    orig_stat = Path.stat

    def _flaky_stat(self: Path, *args, **kwargs):
        if self == vanished:
            raise FileNotFoundError(self)
        return orig_stat(self, *args, **kwargs)

    monkeypatch.setattr(Path, "stat", _flaky_stat)
    sa = StreamAnalyzer(tmp_path)
    discovered = [p.name for p in sa.discover()]
    assert discovered == ["seg1.jsonl", "seg2.jsonl", "seg9.jsonl", "seg10.jsonl"]


def test_bug064_stream_does_not_close_active_segment_with_meta_on_settle(tmp_path: Path) -> None:
    """An active newest segment with `.meta.jsonl` lacking exit/crashed is NOT sealed after settle_s."""
    seg = tmp_path / "server.jsonl"
    meta = Path(f"{seg}.meta.jsonl")
    d0 = Dispatch(kernel="k0", seq=0, pid=1, epoch=1).to_json()
    d1 = Dispatch(kernel="k1", seq=1, pid=1, epoch=1).to_json()
    seg.write_text(d0 + "\n", encoding="utf-8")
    meta.write_text(json.dumps({"phase": "start", "pid": 1, "epoch": 1}) + "\n", encoding="utf-8")
    os.utime(seg, (1000.0, 1000.0))

    # Even 100 seconds past mtime, active segment with meta lacking exit/crashed stays open
    assert _segment_closed(seg, [seg], settle_s=0.25, now=1100.0) is False

    seen_counts: list[int] = []

    def _stub_runner(ds, _path, _opts):
        seen_counts.append(len(ds))
        return Analysis(coverage=Coverage(launches=len(ds), full=len(ds)))

    sa = StreamAnalyzer(tmp_path, settle_s=0.0, runner=_stub_runner)
    assert sa.poll_once(force_all=False) == []

    # Subsequent dispatch arrives, then recorder writes exit line -> both dispatches analysed!
    with seg.open("a", encoding="utf-8") as fh:
        fh.write(d1 + "\n")
    with meta.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps({"phase": "exit", "pid": 1, "epoch": 1, "dispatches": 2}) + "\n")

    batch = sa.poll_once(force_all=False)
    assert len(batch) == 1 and batch[0].analysed is True
    assert seen_counts == [2]

    # Segments WITHOUT a `.meta.jsonl` file still honour `--settle` fallback
    standalone = tmp_path / "plain.jsonl"
    standalone.write_text(d0 + "\n", encoding="utf-8")
    os.utime(standalone, (1000.0, 1000.0))
    assert _segment_closed(standalone, [standalone], settle_s=5.0, now=1002.0) is False
    assert _segment_closed(standalone, [standalone], settle_s=5.0, now=1006.0) is True


# --------------------------------------------------------------------------- BUG065


def _write_indirect_gpu_rec(
    tmp_path: Path,
    *,
    commit_recheck: bool = False,
    cb_checked: bool = False,
    icb_invalid: bool = False,
) -> Path:
    rec = tmp_path / "ind.jsonl"
    d = {
        "fmt": "2.5",
        "pid": 1,
        "epoch": 1,
        "seq": 0,
        "command_buffer": 7,
        "kernel": "k_ind",
        "dispatch_kind": "indirect",
        "grid": [0, 0, 0],
        "threads_per_threadgroup": [1, 1, 1],
        "origin": "rec:pid=1 indirect(unresolved)",
        "indirect_args": {"buffer": "0xi", "offset": 0},
        "buffers": [],
        "bytes_args": [],
        "resources": [],
    }
    rec.write_text(json.dumps(d) + "\n", encoding="utf-8")

    meta_lines: list[dict] = [
        {
            "phase": "start",
            "pid": 1,
            "epoch": 1,
            "format": "airlean-recording",
            "format_version": "2.5",
            "requires": ["snapshot-validity"],
            **({"commit_recheck": True} if commit_recheck else {}),
        }
    ]
    if cb_checked:
        meta_lines.append({"phase": "cb-checked", "pid": 1, "epoch": 1, "cb": 7})
    if icb_invalid:
        meta_lines.append({"phase": "invalid", "pid": 1, "epoch": 1, "seq": 0, "buffer": "*icb*"})
    Path(f"{rec}.meta.jsonl").write_text("".join(json.dumps(m) + "\n" for m in meta_lines), encoding="utf-8")

    grid_b64 = base64.b64encode(struct.pack("<3I", 3, 4, 5)).decode()
    Path(f"{rec}.gpu.jsonl").write_text(
        json.dumps({"pid": 1, "epoch": 1, "seq": 0, "buffer": "0xi", "start": 0, "status": 4, "data": grid_b64})
        + "\n",
        encoding="utf-8",
    )
    return rec


def test_bug065_indirect_gpu_resolution_respects_commit_recheck_and_icb(tmp_path: Path) -> None:
    """apply_gpu_snapshots refuses to resolve indirect_args on uncommitted or *icb*-invalid launches."""
    for sub, kwargs, expect_resolved in (
        ("uncommitted", dict(commit_recheck=True, cb_checked=False, icb_invalid=False), False),
        ("committed", dict(commit_recheck=True, cb_checked=True, icb_invalid=False), True),
        ("icb_invalid", dict(commit_recheck=False, cb_checked=False, icb_invalid=True), False),
    ):
        d_dir = tmp_path / sub
        d_dir.mkdir()
        rec = _write_indirect_gpu_rec(d_dir, **kwargs)
        ds = list(iter_dispatches(rec))
        assert len(ds) == 1
        if expect_resolved:
            assert ds[0].dispatch_kind == "threadgroups"
            assert ds[0].grid == (3, 4, 5)
            assert "indirect(resolved-on-gpu)" in ds[0].origin
        else:
            assert ds[0].dispatch_kind == "indirect"
            assert ds[0].grid == (0, 0, 0)
            assert "indirect(unresolved)" in ds[0].origin


# --------------------------------------------------------------------------- BUG066


def test_bug066_validate_provenance_tracks_uncommitted_and_icb_invalid(tmp_path: Path) -> None:
    """validate() matches reader.apply_validity for commit_recheck and *icb* invalidations."""
    raw_b64 = base64.b64encode(bytes(16)).decode()

    def _make(sub: str, meta_lines: list[dict]) -> Path:
        d_dir = tmp_path / sub
        d_dir.mkdir()
        rec = d_dir / "r.jsonl"
        d = {
            "fmt": "2.5",
            "pid": 1,
            "epoch": 1,
            "seq": 0,
            "command_buffer": 9,
            "kernel": "k_val",
            "dispatch_kind": "threads",
            "grid": [1, 1, 1],
            "threads_per_threadgroup": [1, 1, 1],
            "buffers": [
                {
                    "index": 0,
                    "buffer_id": "0x1",
                    "length": 16,
                    "offset": 0,
                    "alloc_length": 16,
                    "data": raw_b64,
                    "data_valid": True,
                },
                {
                    "index": 1,
                    "buffer_id": "0x2",
                    "length": 16,
                    "offset": 0,
                    "alloc_length": 16,
                    "snap": "gpu",
                    "data_valid": False,
                },
            ],
            "bytes_args": [],
            "resources": [],
        }
        rec.write_text(json.dumps(d) + "\n", encoding="utf-8")
        Path(f"{rec}.meta.jsonl").write_text("".join(json.dumps(m) + "\n" for m in meta_lines), encoding="utf-8")
        Path(f"{rec}.gpu.jsonl").write_text(
            json.dumps({"pid": 1, "epoch": 1, "seq": 0, "buffer": "0x2", "start": 0, "status": 4, "data": raw_b64})
            + "\n",
            encoding="utf-8",
        )
        return rec

    start = {
        "phase": "start",
        "pid": 1,
        "epoch": 1,
        "format": "airlean-recording",
        "format_version": "2.5",
        "requires": ["snapshot-validity"],
        "commit_recheck": True,
    }
    r_uncomm = validate(_make("uncomm", [start]))
    assert r_uncomm.validity.get("exact", 0) == 0
    assert r_uncomm.validity.get("exact (GPU)", 0) == 0
    assert r_uncomm.validity["uncommitted command buffer"] == 1

    r_comm = validate(_make("comm", [start, {"phase": "cb-checked", "pid": 1, "epoch": 1, "cb": 9}]))
    assert r_comm.validity == {"exact": 1, "exact (GPU)": 1}

    r_icb = validate(
        _make(
            "icb",
            [
                start,
                {"phase": "cb-checked", "pid": 1, "epoch": 1, "cb": 9},
                {"phase": "invalid", "pid": 1, "epoch": 1, "seq": 0, "buffer": "*icb*"},
            ],
        )
    )
    assert r_icb.validity.get("exact", 0) == 0
    assert r_icb.validity.get("exact (GPU)", 0) == 0
    assert r_icb.validity["changed before commit"] == 1


# --------------------------------------------------------------------------- BUG067


def test_bug067_torch_compile_shader_large_source_emits_truncation_metadata(monkeypatch) -> None:
    """compile_shader sources > _MAX_SOURCE_BYTES emit truncated/source_sha256/source_len in airlean:kcall."""
    pyhook_dir = str(Path(__file__).resolve().parents[2] / "airlean" / "record" / "pyhook")
    if pyhook_dir not in sys.path:
        sys.path.insert(0, pyhook_dir)
    import _airlean_torch_extents as te

    marks: list[bytes] = []
    seq_val = [0]

    def fake_mark(b: bytes) -> None:
        marks.append(b)

    def fake_seq() -> int:
        return seq_val[0]

    class FakeMetalKernel:
        def __call__(self, *args, **kwargs):
            seq_val[0] += 1
            return "ok"

    class FakeShaderLibrary:
        def __getattr__(self, name: str):
            return FakeMetalKernel()

    fake_torch = types.SimpleNamespace(
        _C=types.SimpleNamespace(_mps_ShaderLibrary=FakeShaderLibrary, _mps_MetalKernel=FakeMetalKernel),
        mps=types.SimpleNamespace(compile_shader=lambda source: FakeShaderLibrary()),
    )

    monkeypatch.setattr(te, "_mark", lambda: fake_mark)
    monkeypatch.setattr(te, "_shader_getattr_wrapped", False)
    te._wrap_compile_shader(fake_torch)
    te._wrap_shader_kernels(fake_torch, lambda *a: None, lambda *a: None, fake_seq, fake_mark, None)

    # 1) Large source (> _MAX_SOURCE_BYTES = 256 KiB)
    big_source = "kernel void big_k() {} // " + ("A" * (te._MAX_SOURCE_BYTES + 1024))
    lib_big = fake_torch.mps.compile_shader(big_source)
    kern_big = lib_big.big_k
    assert kern_big() == "ok"

    kcalls = [
        json.loads(m.decode()[len("airlean:kcall "):])
        for m in marks
        if m.startswith(b"airlean:kcall ")
    ]
    assert len(kcalls) == 1
    kc = kcalls[0]
    assert kc["name"] == "big_k"
    assert kc["truncated"] is True
    assert kc["source"] == big_source[: te._PREFIX_BYTES]
    assert kc["source_len"] == len(big_source)
    assert kc["source_sha256"] == hashlib.sha256(big_source.encode("utf-8")).hexdigest()

    # 2) Short source (<= _MAX_SOURCE_BYTES) stays untruncated
    marks.clear()
    small_source = "kernel void small_k() {}"
    lib_small = fake_torch.mps.compile_shader(small_source)
    assert lib_small.small_k() == "ok"
    kcalls_small = [
        json.loads(m.decode()[len("airlean:kcall "):])
        for m in marks
        if m.startswith(b"airlean:kcall ")
    ]
    assert len(kcalls_small) == 1
    assert kcalls_small[0]["source"] == small_source
    assert "truncated" not in kcalls_small[0]


# --------------------------------------------------------------------------- BUG069


def test_bug069_stop_handles_permission_error_without_hanging(monkeypatch) -> None:
    """_stop falls back to p.send_signal on killpg PermissionError and never hangs when unsignalable."""
    monkeypatch.setattr(recorder, "GRACE_SECONDS", 0.02)

    # Case 1: killpg raises PermissionError, fallback p.send_signal succeeds and reaps child
    sent: list[int] = []
    waited: list[float | None] = []

    class _FallbackProc:
        pid = 424242

        def send_signal(self, sig: int) -> None:
            sent.append(sig)

        def wait(self, timeout: float | None = None) -> int:
            waited.append(timeout)
            return -signal.SIGTERM

    monkeypatch.setattr(os, "killpg", lambda _pid, _sig: (_ for _ in ()).throw(PermissionError("EPERM")))
    recorder._stop(_FallbackProc())  # type: ignore[arg-type]
    assert signal.SIGTERM in sent
    assert len(waited) >= 1

    # Case 2: both killpg and p.send_signal raise PermissionError -> bounded wait, no exception/hang
    wait_timeouts: list[float | None] = []

    class _UnsignalableProc:
        pid = 424243

        def send_signal(self, _sig: int) -> None:
            raise PermissionError("EPERM")

        def wait(self, timeout: float | None = None) -> int:
            wait_timeouts.append(timeout)
            if timeout is None:
                raise AssertionError("unbounded wait would hang on unsignalable process")
            raise subprocess.TimeoutExpired(cmd="x", timeout=timeout)

    recorder._stop(_UnsignalableProc())  # type: ignore[arg-type]
    assert wait_timeouts == [0.02]


def test_bug069_replay_ignores_misaligned_data_before(tmp_path: Path, monkeypatch) -> None:
    """replay_and_compare only writes data_before at offset 0 when offset > 0 and len(data_before) == offset."""
    from airlean.hazard.trace import load_traces

    ev_file = tmp_path / "r.jsonl.events.jsonl"
    ev_lines = [
        {"ev": "cb", "n": 0, "pid": 1, "epoch": 1, "cb": 1, "q": 1},
        {"ev": "enc", "n": 1, "pid": 1, "epoch": 1, "enc": 1, "cb": 1, "kind": "compute", "concurrent": 0},
        {"ev": "dispatch", "n": 2, "pid": 1, "epoch": 1, "enc": 1, "cb": 1, "seq": 0, "bufs": [["0xbuf", 1]]},
        {"ev": "dispatch", "n": 3, "pid": 1, "epoch": 1, "enc": 1, "cb": 1, "seq": 1, "bufs": [["0xbuf", 1]]},
    ]
    ev_file.write_text("".join(json.dumps(e) + "\n" for e in ev_lines), encoding="utf-8")
    events = load_traces(ev_file)

    d0 = Dispatch(
        kernel="producer",
        pid=1,
        epoch=1,
        seq=0,
        command_buffer=1,
        library_kind="source",
        source="kernel void producer() {}",
        buffers=[
            BufferBinding(
                index=0,
                length=4,
                offset=8,
                buffer_id="0xbuf",
                alloc_length=12,
                data=b"\x01\x02\x03\x04",
                data_before=b"\xaa\xbb",  # len 2 != offset 8 -> MUST NOT be written at offset 0
                data_valid=True,
            )
        ],
    )
    d1 = Dispatch(
        kernel="consumer",
        pid=1,
        epoch=1,
        seq=1,
        command_buffer=1,
        library_kind="source",
        source="kernel void consumer() {}",
        buffers=[
            BufferBinding(
                index=0,
                length=2,
                offset=0,
                buffer_id="0xbuf",
                alloc_length=12,
                data=None,
                data_valid=False,
            )
        ],
    )

    seen_inputs: list[dict] = []

    def _fake_run(d, **kw):
        seen_inputs.append(dict(kw.get("inputs") or {}))
        return GpuResult(status="ok", buffers_out={0: b"\x11\x22\x33\x44"})

    monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", _fake_run)
    outcomes = replay_and_compare([d0, d1], after={}, chain=True, events=events)
    assert outcomes[0].status == "no-oracle"
    # Because misaligned data_before (len 2 != offset 8) was NOT written at offset 0, d1 cannot chain [0, 2)
    assert outcomes[1].status == "not-replayable"

    # When len(data_before) == offset, d1 DOES chain [0, 2) cleanly
    d0_good = Dispatch(
        kernel="producer",
        pid=1,
        epoch=1,
        seq=0,
        command_buffer=1,
        library_kind="source",
        source="kernel void producer() {}",
        buffers=[
            BufferBinding(
                index=0,
                length=4,
                offset=8,
                buffer_id="0xbuf",
                alloc_length=12,
                data=b"\x01\x02\x03\x04",
                data_before=b"\xaa\xbb" + b"\xcc" * 6,
                data_valid=True,
            )
        ],
    )
    seen_inputs.clear()
    outcomes_ok = replay_and_compare([d0_good, d1], after={}, chain=True, events=events)
    assert outcomes_ok[1].status == "no-oracle"
    assert outcomes_ok[1].chained == [0]
    assert seen_inputs[1][0] == b"\xaa\xbb"
