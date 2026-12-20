"""Tests for `airlean rec pack` / `airlean rec unpack` and `analyze --untrusted`."""
from __future__ import annotations

import base64
import json
import subprocess
import tarfile
from pathlib import Path

import pytest

from airlean import cli
from airlean.record.pack import pack_recording, unpack_recording
from airlean.record.reader import file_sha256
from airlean.record.validate import validate

pytestmark = pytest.mark.toolchain

_OOB_METAL = """
#include <metal_stdlib>
using namespace metal;

kernel void packed_oob(device const float *a [[buffer(0)]],
                       device float *b [[buffer(1)]],
                       uint gid [[thread_position_in_grid]]) {
    b[gid] = a[gid + 1];
}
"""


def _make_synthetic_metallib_recording(tmp_path: Path) -> tuple[Path, Path]:
    """Create a real compiled .metallib + valid recording referencing it by absolute path."""
    src = tmp_path / "secret_project" / "packed_oob.metal"
    src.parent.mkdir(parents=True)
    src.write_text(_OOB_METAL, encoding="utf-8")
    air = src.parent / "packed_oob.air"
    lib = src.parent / "secret.metallib"
    subprocess.run(["xcrun", "-sdk", "macosx", "metal", "-c", str(src), "-o", str(air)], check=True, timeout=120)
    subprocess.run(["xcrun", "-sdk", "macosx", "metallib", str(air), "-o", str(lib)], check=True, timeout=120)

    rec = tmp_path / "orig" / "run.jsonl"
    rec.parent.mkdir(parents=True)

    small_bytes = b"\x00" * 16  # 4 floats
    big_bytes = b"\x01" * 131072  # 128 KiB weight buffer
    dispatch = {
        "fmt": "2.4",
        "pid": 1234,
        "epoch": 1,
        "seq": 0,
        "cb": 0,
        "enc": 0,
        "kernel": "packed_oob",
        "library_kind": "metallib",
        "library_path": str(lib),
        "dispatch_kind": "threads",
        "grid": [4, 1, 1],
        "threads_per_threadgroup": [4, 1, 1],
        "buffers": [
            {"index": 0, "buffer_id": "0x1000", "length": len(small_bytes), "offset": 0,
             "data": base64.b64encode(small_bytes).decode(), "data_valid": True},
            {"index": 1, "buffer_id": "0x2000", "length": len(big_bytes), "offset": 0,
             "data": base64.b64encode(big_bytes).decode(), "data_valid": True},
        ],
        "bytes_args": [],
        "resources": [],
        "origin": f"{src}:7",
    }
    rec.write_text(json.dumps(dispatch) + "\n", encoding="utf-8")

    fake_home = "/" + "Users" + "/secretuser/private_app"
    meta = Path(f"{rec}.meta.jsonl")
    meta_lines = [
        {
            "pid": 1234,
            "epoch": 1,
            "phase": "start",
            "format": "airlean-recording",
            "format_version": "2.4",
            "requires": ["snapshot-validity", "blob-store", "icb-range", "mtl4-order", "aligned-chunks"],
            "executable": f"{fake_home}/bin/runner",
            "argv": [f"{fake_home}/bin/runner", "--api-key=SUPERSECRET"],
            "cwd": fake_home,
            "env": {
                "executable": f"{fake_home}/bin/runner",
                "python": None,
                "macos": "27.2",
                "macos_build": "26B123",
                "gpu": "Apple M4 Pro",
                "gpu_family": "apple9",
                "metal": "4.1",
            },
            "dispatches": 0,
            "command_buffers": 0,
        },
        {
            "pid": 1234,
            "epoch": 1,
            "phase": "library",
            "path": str(lib),
            "size": lib.stat().st_size,
            "sha256": file_sha256(lib),
        },
        {
            "pid": 1234,
            "epoch": 1,
            "phase": "mark",
            "seq": 0,
            "label": f'airlean:at:{{"lo":0,"hi":1,"at":"{fake_home}/train.py:42"}}',
        },
        {
            "pid": 1234,
            "epoch": 1,
            "phase": "exit",
            "dispatches": 1,
            "command_buffers": 1,
        },
    ]
    meta.write_text("".join(json.dumps(x) + "\n" for x in meta_lines), encoding="utf-8")
    return rec, lib


def test_rec_pack_redacts_bundles_and_analyzes_untrusted(tmp_path: Path):
    rec, lib = _make_synthetic_metallib_recording(tmp_path)
    arc_exact = tmp_path / "portable_exact.tar.gz"
    arc_redacted = tmp_path / "portable_redacted.tar.gz"

    assert cli.main(["rec", "pack", str(rec), "--out", str(arc_exact)]) == 0
    assert cli.main(["rec", "pack", str(rec), "--out", str(arc_redacted), "--redact-weights"]) == 0
    assert arc_exact.is_file() and arc_redacted.is_file()

    # Delete original metallib & recording to prove archives are completely self-contained
    lib.unlink()
    rec.unlink()
    Path(f"{rec}.meta.jsonl").unlink()

    # 1) Unpack weight-redacted archive: zero secrets, large buffer stripped, sandboxed analysis succeeds
    unpacked_red = tmp_path / "other_redacted"
    assert cli.main(["rec", "unpack", str(arc_redacted), "--out", str(unpacked_red)]) == 0
    red_rec = unpacked_red / "recording.jsonl"
    red_meta = Path(f"{red_rec}.meta.jsonl")

    raw_text = red_rec.read_text(encoding="utf-8") + red_meta.read_text(encoding="utf-8")
    assert "secretuser" not in raw_text
    assert "SUPERSECRET" not in raw_text
    assert "private_app" not in raw_text
    assert "train.py:42" in raw_text
    assert '"gpu_family":"apple9"' in raw_text or '"gpu_family": "apple9"' in raw_text

    d0 = json.loads(red_rec.read_text(encoding="utf-8").splitlines()[0])
    assert Path(d0["library_path"]).is_relative_to((unpacked_red / "libs").resolve())
    assert "data" in d0["buffers"][0] and d0["buffers"][0]["data_valid"] is True
    assert "data" not in d0["buffers"][1] and d0["buffers"][1]["data_valid"] is False

    v_red = validate(str(red_rec))
    assert not v_red.problems and not v_red.gaps, (v_red.problems, v_red.gaps)
    out_red = tmp_path / "untrusted_red.json"
    # Even with buffer 1's weights redacted, Lean's taint monitor proves `a[gid+1]` OOB is input-independent (DEFINITE)!
    assert cli.main(["analyze", "--untrusted", "--json", str(out_red), str(red_rec)]) == 1
    doc_red = json.loads(out_red.read_text(encoding="utf-8"))
    assert doc_red["coverage"]["generated_inputs"] == 1
    assert any(f["kind"] == "oob-read" and f["tier"] == "definite" for f in doc_red["findings"])

    # 2) Unpack exact archive: `analyze --untrusted` confirms DEFINITE with full exact-input coverage
    unpacked_ex = tmp_path / "other_exact"
    assert cli.main(["rec", "unpack", str(arc_exact), "--out", str(unpacked_ex)]) == 0
    ex_rec = unpacked_ex / "recording.jsonl"
    v_ex = validate(str(ex_rec))
    assert not v_ex.problems and not v_ex.gaps, (v_ex.problems, v_ex.gaps)
    out_ex = tmp_path / "untrusted_exact.json"
    assert cli.main(["analyze", "--untrusted", "--json", str(out_ex), str(ex_rec)]) == 1
    doc_ex = json.loads(out_ex.read_text(encoding="utf-8"))
    assert doc_ex["coverage"]["full"] == 1
    assert any(f["kind"] == "oob-read" and f["tier"] == "definite" for f in doc_ex["findings"])


def test_unpack_refuses_path_traversal(tmp_path: Path):
    bad = tmp_path / "evil.tar.gz"
    payload = tmp_path / "x.txt"
    payload.write_text("hi", encoding="utf-8")
    with tarfile.open(bad, "w:gz") as tf:
        tf.add(payload, arcname="../escape.txt")
    with pytest.raises(Exception, match="path traversal"):
        unpack_recording(bad, tmp_path / "dst")


def test_pack_preserves_gpu_family_for_cross_family_demotion(tmp_path: Path):
    rec, _ = _make_synthetic_metallib_recording(tmp_path)
    arc = tmp_path / "p.tar.gz"
    m = pack_recording(rec, arc, redact_weights=False)
    assert len(m["libraries"]) == 1
    unpacked = unpack_recording(arc, tmp_path / "out")
    meta = Path(f"{unpacked}.meta.jsonl")
    # Simulate recording taken on Apple7 (different GPU family)
    meta.write_text(meta.read_text(encoding="utf-8").replace('"apple9"', '"apple7"'), encoding="utf-8")
    from airlean.cli import recorded_environment
    envs = recorded_environment(str(unpacked))
    assert envs and envs[0]["gpu_family"] == "apple7"


def test_b3_redact_weights_prunes_blobs_and_unpack_enforces_bomb_limits(tmp_path: Path):
    """B3: --redact-weights purges redacted weight blobs from .blobs while keeping referenced
    small/source blobs, and unpack_recording enforces member-count and extracted-size caps."""
    import hashlib

    from airlean.errors import ToolError
    from airlean.record.reader import _RECORD, iter_dispatches

    rec = tmp_path / "src_rec" / "r.jsonl"
    rec.parent.mkdir(parents=True)
    blobs = Path(f"{rec}.blobs")

    def write_blob(fh, content: bytes, kind: int = 0) -> str:
        bid = hashlib.sha256(bytes([kind]) + content).digest()[:16]
        fh.write(_RECORD.pack(bid, len(content), len(content), kind, 0))
        fh.write(content)
        return bid.hex()

    small_bytes = b"SMALL_KEEP_BYTES"
    secret_weight = b"SECRET_MODEL_WEIGHT_PAYLOAD_" * 4096  # ~114 KiB >= 64 KiB
    source_bytes = b"kernel void k(device float* a [[buffer(0)]], device float* w [[buffer(1)]]) {}"

    with blobs.open("wb") as bf:
        small_id = write_blob(bf, small_bytes)
        weight_id = write_blob(bf, secret_weight)
        src_id = write_blob(bf, source_bytes)

    d = {
        "fmt": 2,
        "pid": 1,
        "epoch": 1,
        "seq": 0,
        "kernel": "k",
        "library_kind": "source",
        "source_blob": src_id,
        "dispatch_kind": "threads",
        "grid": [1, 1, 1],
        "threads_per_threadgroup": [1, 1, 1],
        "buffers": [
            {"index": 0, "buffer_id": "0x10", "length": len(small_bytes), "offset": 0,
             "blob": {"id": small_id, "start": 0, "len": len(small_bytes)}, "data_valid": True},
            {"index": 1, "buffer_id": "0x20", "length": len(secret_weight), "offset": 0,
             "blob": {"id": weight_id, "start": 0, "len": len(secret_weight)}, "data_valid": True},
        ],
        "bytes_args": [],
        "resources": [],
    }
    rec.write_text(json.dumps(d) + "\n", encoding="utf-8")

    arc = tmp_path / "redacted.tar.gz"
    pack_recording(rec, arc, redact_weights=True, weight_min_bytes=65536)

    out_dir = tmp_path / "unpacked"
    unpacked = unpack_recording(arc, out_dir)
    unpacked_blobs = Path(f"{unpacked}.blobs")
    assert unpacked_blobs.is_file()
    raw_blobs = unpacked_blobs.read_bytes()
    assert b"SECRET_MODEL_WEIGHT_PAYLOAD_" not in raw_blobs
    assert b"SMALL_KEEP_BYTES" in raw_blobs
    assert unpacked_blobs.stat().st_size < len(secret_weight) // 2

    # Unpacked recording still reads small buffer and source cleanly!
    ds = list(iter_dispatches(unpacked))
    assert len(ds) == 1
    assert ds[0].source == source_bytes.decode()
    assert ds[0].buffer(0).data == small_bytes
    assert ds[0].buffer(1).data is None and ds[0].buffer(1).data_valid is False

    # Unpack bomb defenses: member count cap and total/member byte caps
    with pytest.raises(ToolError, match="members, above cap"):
        unpack_recording(arc, tmp_path / "u1", max_members=1)
    with pytest.raises(ToolError, match="exceeds cap"):
        unpack_recording(arc, tmp_path / "u2", max_total_bytes=64)
    with pytest.raises(ToolError, match="exceeds cap"):
        unpack_recording(arc, tmp_path / "u3", max_member_bytes=32)


def test_rec_pack_redacts_nested_paths_and_rejects_malformed_unpack(tmp_path: Path):
    """B6: loader_image, preloaded_libraries, linked_libraries, linked_functions, compile_options,
    and source #line paths are redacted; unpack rejects non-dict JSON lines cleanly."""
    from airlean.errors import ToolError
    from airlean.record import recorder

    fake_u = "/" + "Users" + "/alice/work/secret_repo"
    fake_h = "/" + "home" + "/bob/ci/private_build"
    fake_t = "/" + "private" + "/tmp/scratch_dir"
    rec = tmp_path / "nested.jsonl"
    d = {
        "fmt": "2.4",
        "pid": 1,
        "epoch": 0,
        "seq": 0,
        "kernel": "k_link",
        "library_kind": "source",
        "source": f'#line 1 "{fake_u}/kernels/my_k.metal"\nkernel void k_link() {{}}\n',
        "origin": f"{fake_h}/src/call.py:12",
        "caller_image": [f"{fake_u}/lib/libfoo.dylib", "/System/Library/Frameworks/Metal.framework/Metal"],
        "loader_image": f"{fake_t}/bin/python3",
        "linked_libraries": [f"{fake_u}/missing_linked.metallib"],
        "linked_functions": [
            {"name": "helper", "library_path": f"{fake_h}/helper.metallib",
             "caller_image": f"{fake_u}/caller.dylib", "loader_image": f"{fake_t}/loader.dylib"},
        ],
        "compile_options": {"libraries": [f"{fake_u}/opt_lib.metallib"], "include": f"{fake_h}/inc"},
        "dispatch_kind": "threads",
        "grid": [1, 1, 1],
        "threads_per_threadgroup": [1, 1, 1],
        "buffers": [],
        "bytes_args": [],
        "resources": [],
    }
    rec.write_text(json.dumps(d) + "\n", encoding="utf-8")
    meta = Path(f"{rec}.meta.jsonl")
    meta.write_text(json.dumps({
        "pid": 1,
        "epoch": 0,
        "phase": "start",
        "format": "airlean-recording",
        "format_version": "2.4",
        "loader_image": f"{fake_u}/bin/driver",
        "preloaded_libraries": [
            {"path": f"{fake_h}/pre.metallib", "caller_image": f"{fake_u}/a.dylib",
             "loader_image": f"{fake_t}/b.dylib"},
        ],
        "dispatches": 0,
        "command_buffers": 0,
    }) + "\n", encoding="utf-8")

    arc = tmp_path / "nested.tar.gz"
    pack_recording(rec, arc)
    out_dir = tmp_path / "out"
    unpacked = unpack_recording(arc, out_dir)
    combined = unpacked.read_text(encoding="utf-8") + Path(f"{unpacked}.meta.jsonl").read_text(encoding="utf-8")
    for leak in ("alice", "bob", "secret_repo", "private_build", "scratch_dir",
                 "/" + "Users/", "/" + "home/", "/" + "private/tmp/"):
        assert leak not in combined, f"leaked {leak!r} in packed recording"
    assert "/System/Library/Frameworks/Metal.framework/Metal" in combined

    # Non-dict JSON line inside archive raises ToolError cleanly (not AttributeError)
    bad_arc = tmp_path / "bad.tar.gz"
    bad_rec = tmp_path / "bad_rec.jsonl"
    bad_rec.write_text("[1, 2, 3]\n", encoding="utf-8")
    with tarfile.open(bad_arc, "w:gz") as tf:
        tf.add(bad_rec, arcname="recording.jsonl")
    with pytest.raises(ToolError, match="must be a JSON object"):
        unpack_recording(bad_arc, tmp_path / "bad_out")

    # Cached recorder dylib permission check rejects group/world-writable files
    fake_dylib = tmp_path / "libmtlrec-test.dylib"
    fake_dylib.write_bytes(b"stub")
    fake_dylib.chmod(0o777)
    with pytest.raises(recorder.RecorderError, match="group/world-writable"):
        recorder._check_cached_dylib(fake_dylib)
    fake_dylib.chmod(0o700)
    recorder._check_cached_dylib(fake_dylib)


def test_pack_redacts_shell_note_cmd_and_unpack_streams_member_cap(tmp_path: Path):
    """S2/S4: pack redacts `cmd` in `unrecorded-child` notes; unpack stops at max_members."""
    from airlean.errors import ToolError

    rec = tmp_path / "shell.jsonl"
    rec.write_text("", encoding="utf-8")
    meta = Path(f"{rec}.meta.jsonl")
    meta.write_text(
        json.dumps({"pid": 1, "epoch": 0, "phase": "start", "format": "airlean-recording",
                    "format_version": "2.5", "dispatches": 0, "command_buffers": 0}) + "\n"
        + json.dumps({"pid": 1, "epoch": 0, "phase": "note", "what": "unrecorded-child",
                      "path": "/bin/sh", "why": "protected",
                      "cmd": "curl -H 'Authorization: Bearer SUPER_SECRET_TOKEN_999' https://example.com",
                      "cmd_len": 78}) + "\n"
        + json.dumps({"pid": 1, "epoch": 0, "phase": "exit", "dispatches": 0, "command_buffers": 0}) + "\n",
        encoding="utf-8",
    )
    arc = tmp_path / "shell.tar.gz"
    pack_recording(rec, arc)
    unpacked = unpack_recording(arc, tmp_path / "unpacked")
    meta_text = Path(f"{unpacked}.meta.jsonl").read_text(encoding="utf-8")
    assert "SUPER_SECRET_TOKEN_999" not in meta_text
    assert '"cmd":"<redacted>"' in meta_text
    assert '"cmd_len"' not in meta_text

    # S4: archive with more members than max_members is rejected via streaming tf.next()
    bomb = tmp_path / "many.tar.gz"
    f = tmp_path / "x.txt"
    f.write_text("hi", encoding="utf-8")
    with tarfile.open(bomb, "w:gz") as tf:
        for i in range(6):
            tf.add(f, arcname=f"m{i}.txt")
    with pytest.raises(ToolError, match="members, above cap"):
        unpack_recording(bomb, tmp_path / "many_out", max_members=3)


