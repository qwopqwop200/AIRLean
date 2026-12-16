"""Tests for `airlean rec pack` / `airlean rec unpack` and `analyze --untrusted`."""
from __future__ import annotations

import base64
import json
import subprocess
import tarfile
from pathlib import Path

import pytest

from airlean import cli
from airlean.pack import pack_recording, unpack_recording
from airlean.recording import file_sha256
from airlean.validate import validate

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
    subprocess.run(["xcrun", "-sdk", "macosx", "metal", "-c", str(src), "-o", str(air)], check=True)
    subprocess.run(["xcrun", "-sdk", "macosx", "metallib", str(air), "-o", str(lib)], check=True)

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
