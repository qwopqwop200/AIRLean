"""Tests for Lean AIR provenance binding in witness certificates."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import numpy as np
import pytest

from airlean.air.compile import compile_ll_to_metallib, compile_metal, ll_from_metallib
from airlean.dispatch import BufferBinding, Dispatch
from airlean.engine import verify
from airlean.lean import stageb as leanstageb
from airlean.paths import REPO

_BUG_SRC = r"""
#include <metal_stdlib>
using namespace metal;
kernel void prov_oob(device float* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {
    out[gid + 8] = float(gid);
}
"""

_ALT_SRC = r"""
#include <metal_stdlib>
using namespace metal;
kernel void prov_oob(device float* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {
    out[gid + 8] = float(gid) + 1.0f;
}
"""


def _write_metallib_recording(rec: Path, lib_path: Path, kernel: str, buf_bytes: bytes) -> tuple[Dispatch, dict]:
    import base64
    lib_bytes = lib_path.read_bytes()
    lib_sha = hashlib.sha256(lib_bytes).hexdigest()
    meta = [
        {"phase": "start", "pid": 1, "epoch": 1, "format": "airlean-recording", "format_version": "1.2",
         "requires": ["snapshot-validity"], "dispatches": 0, "command_buffers": 0},
        {"phase": "library", "pid": 1, "epoch": 1, "path": str(lib_path), "size": len(lib_bytes),
         "sha256": lib_sha},
        {"phase": "exit", "pid": 1, "epoch": 1, "dispatches": 1, "command_buffers": 1},
    ]
    Path(str(rec) + ".meta.jsonl").write_text("".join(json.dumps(m) + "\n" for m in meta))
    line_obj = {
        "pid": 1, "epoch": 1, "seq": 0, "command_buffer": 1,
        "kernel": kernel, "library_kind": "metallib", "library_path": str(lib_path),
        "dispatch_kind": "threads", "grid": [8, 1, 1], "threads_per_threadgroup": [8, 1, 1],
        "buffers": [{
            "index": 0, "length": len(buf_bytes), "offset": 0, "alloc_length": len(buf_bytes),
            "buffer_id": "0x1000", "data_valid": True,
            "data": base64.b64encode(buf_bytes).decode(),
        }],
        "bytes_args": [],
    }
    raw = json.dumps(line_obj).encode()
    rec.write_bytes(raw + b"\n")
    d = Dispatch(
        kernel=kernel, library_kind="metallib", library_path=str(lib_path),
        dispatch_kind="threads", grid=(8, 1, 1), threads_per_threadgroup=(8, 1, 1),
        buffers=[BufferBinding(0, len(buf_bytes), 0, "0x1000", len(buf_bytes), buf_bytes, True)],
        pid=1, epoch=1, seq=0, command_buffer=1,
    )
    line_info = {"offset": 0, "sha256": hashlib.sha256(raw).hexdigest()}
    return d, line_info


def test_trust_base_documents_apple_disassembler():
    doc = (REPO / "docs" / "lean.md").read_text()
    tb = doc.split("## Trust base", 1)[1].split("\n## ", 1)[0]
    assert "metal-opt" in tb and "disassembler" in tb.lower()


@pytest.mark.toolchain
def test_certificate_binds_air_to_recorded_metallib_bitcode(tmp_path: Path):
    src1 = tmp_path / "k1.metal"
    src1.write_text(_BUG_SRC)
    ll1_orig = compile_metal(src1)
    mlib = tmp_path / "k1.metallib"
    compile_ll_to_metallib(ll1_orig, mlib, verify_load=False)
    ll1 = ll_from_metallib(mlib, "prov_oob", out_dir=tmp_path / "disasm")

    buf = np.zeros(8, dtype=np.float32).tobytes()
    rec = tmp_path / "r.jsonl"
    d, line_info = _write_metallib_recording(rec, mlib, "prov_oob", buf)

    rep = leanstageb.run_dispatch(str(ll1), d)
    oob = next(f for f in rep.findings if f.kind == "oob-write" and f.tier == "definite")

    cert = verify.certificate(oob, d, d, str(ll1), rec, line=line_info)
    assert "bitcode_sha256" in cert and len(cert["bitcode_sha256"]) == 64

    # 1. Legitimate certificate verifies cleanly.
    c1 = tmp_path / "cert1.json"
    c1.write_text(json.dumps(cert))
    v, why = verify.lean_check(c1)
    assert v == verify.VERIFIED, why

    # 2. Swapping the AIR file AND updating air_sha256 must be rejected by bitcode provenance.
    src2 = tmp_path / "k2.metal"
    src2.write_text(_ALT_SRC)
    ll2_orig = compile_metal(src2)
    mlib2 = tmp_path / "k2.metallib"
    compile_ll_to_metallib(ll2_orig, mlib2, verify_load=False)
    ll2 = ll_from_metallib(mlib2, "prov_oob", out_dir=tmp_path / "disasm2")

    swapped = json.loads(json.dumps(cert))
    swapped["air_path"] = str(ll2.resolve())
    swapped["air_sha256"] = hashlib.sha256(ll2.read_bytes()).hexdigest()
    c2 = tmp_path / "cert2.json"
    c2.write_text(json.dumps(swapped))
    v2, why2 = verify.lean_check(c2)
    assert v2 == verify.UNCHECKED, (v2, why2)
    assert "does not match the recorded metallib's bitcode" in why2

    # 3. Tampering bitcode_sha256 must also be rejected.
    bad_bc = json.loads(json.dumps(cert))
    bad_bc["bitcode_sha256"] = "0" * 64
    c3 = tmp_path / "cert3.json"
    c3.write_text(json.dumps(bad_bc))
    v3, why3 = verify.lean_check(c3)
    assert v3 == verify.UNCHECKED, (v3, why3)
    assert "bitcode hash differs" in why3

    # 4. Stripping bitcode_sha256 on a v2 metallib certificate must fail closed (C5).
    no_bc = json.loads(json.dumps(cert))
    del no_bc["bitcode_sha256"]
    c4 = tmp_path / "cert4.json"
    c4.write_text(json.dumps(no_bc))
    v4, why4 = verify.lean_check(c4)
    assert v4 == verify.UNCHECKED, (v4, why4)
    assert "omits bitcode_sha256" in why4
