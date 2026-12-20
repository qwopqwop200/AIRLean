"""Tests for aliased buffer-backed texture writes in witness replay and configurable
replay resource limits (`airlean-check --max-*` / `airlean verify --max-*`)."""
from __future__ import annotations

import json
import struct
from pathlib import Path

import pytest

from airlean import cli
from airlean.analyze import Options, run_pipeline
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch, Finding
from airlean.engine import verify

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]

H = "#include <metal_stdlib>\nusing namespace metal;\n"


def _make_aliased_tex_dispatch(tmp_path, name: str, write_val: int):
    src = H + f"""
kernel void {name}(device int* out [[buffer(0)]],
                   device uint* backing [[buffer(1)]],
                   texture2d<uint, access::write> tex [[texture(0)]],
                   uint i [[thread_position_in_grid]]) {{
    if (i == 0u) {{
        tex.write(uint4({write_val}u, 0u, 0u, 1u), uint2(0u, 0u));
    }}
    threadgroup_barrier(mem_flags::mem_device);
    if (i == 0u) {{
        uint idx = backing[0];
        out[idx] = 7;
    }}
}}
"""
    # MTLPixelFormatR32Uint = 53 (4 bytes per pixel), 2D texture (type=2) backed by buffer "0xb"
    tex_entry = {
        "index": 0,
        "type": 2,
        "pixel_format": 53,
        "width": 4,
        "height": 4,
        "depth": 1,
        "mipmap_levels": 1,
        "array_length": 1,
        "buffer": "0xb",
        "buffer_offset": 0,
        "bytes_per_row": 16,
    }
    d = Dispatch(
        kernel=name,
        library_kind="source",
        source=src,
        dispatch_kind="threads",
        grid=(32, 1, 1),
        threads_per_threadgroup=(32, 1, 1),
        pid=1,
        seq=0,
        buffers=[
            BufferBinding(0, 64, buffer_id="0xa", alloc_length=64, data=bytes(64), data_valid=True),
            BufferBinding(1, 64, buffer_id="0xb", alloc_length=64, data=bytes(64), data_valid=True),
        ],
        extra={"textures": [tex_entry]},
    )
    rec = tmp_path / f"{name}.jsonl"
    rec.write_text(d.to_json() + "\n", encoding="utf-8")
    return d, rec


def test_aliased_buffer_texture_write_buggy_and_fixed(tmp_path):
    """Writing an OOB index through a buffer-backed writable 2D texture and reading it via the
    aliased device buffer is verified by airlean-check; writing an in-bounds index refutes."""
    d_bug, rec_bug = _make_aliased_tex_dispatch(tmp_path, "tex_alias_bug", 32)
    res_bug = run_pipeline([d_bug], rec_bug, Options(gpu=False, hazard=False, workers=1))
    # Build an explicit certificate for the OOB write driven by the aliased texture write
    ll_bug = next(iter(res_bug.air.values()))
    ll_text = Path(ll_bug).read_text(encoding="utf-8")
    # Find the store i32 7 line in the AIR
    store_line = next(
        idx for idx, ln in enumerate(ll_text.splitlines(), 1)
        if "store i32 7," in ln
    )
    f_bug = Finding(
        "oob-write", DEFINITE, "tex_alias_bug", "OOB write via aliased texture",
        line=store_line, thread=((0, 0, 0), (0, 0, 0)),
        details={"source": "sem", "rule": "out-of-bounds", "alloc": "buffer(0)",
                 "offset": 128, "bytes": 4, "size": 64},
    )
    cert_bug = verify.certificate(
        f_bug, d_bug, d_bug, ll_bug, rec_bug,
        verify.dispatch_lines(rec_bug, {d_bug.key()}).get(d_bug.key()),
    )
    cpath_bug = tmp_path / "tex_bug.cert.json"
    cpath_bug.write_text(json.dumps(cert_bug), encoding="utf-8")
    verdict, why = verify.lean_check(cpath_bug)
    assert verdict == verify.VERIFIED, (verdict, why)

    # Fixed twin: writes in-bounds index 2 -> no OOB write, and forged cert is refuted
    d_fix, rec_fix = _make_aliased_tex_dispatch(tmp_path, "tex_alias_fix", 2)
    res_fix = run_pipeline([d_fix], rec_fix, Options(gpu=False, hazard=False, workers=1))
    assert not [f for f in res_fix.findings if f.tier == DEFINITE], res_fix.findings
    ll_fix = next(iter(res_fix.air.values()))
    store_line_fix = next(
        idx for idx, ln in enumerate(Path(ll_fix).read_text(encoding="utf-8").splitlines(), 1)
        if "store i32 7," in ln
    )
    f_forged = Finding(
        "oob-write", DEFINITE, "tex_alias_fix", "forged",
        line=store_line_fix, thread=((0, 0, 0), (0, 0, 0)),
        details={"source": "sem", "rule": "out-of-bounds", "alloc": "buffer(0)",
                 "offset": 128, "bytes": 4, "size": 64},
    )
    cert_fix = verify.certificate(
        f_forged, d_fix, d_fix, ll_fix, rec_fix,
        verify.dispatch_lines(rec_fix, {d_fix.key()}).get(d_fix.key()),
    )
    cpath_fix = tmp_path / "tex_fix.cert.json"
    cpath_fix.write_text(json.dumps(cert_fix), encoding="utf-8")
    verdict_fix, why_fix = verify.lean_check(cpath_fix)
    assert verdict_fix == verify.REFUTED, (verdict_fix, why_fix)


def test_configurable_replay_limits(tmp_path):
    """--max-bytes, --max-steps, and AIRLEAN_REPLAY_MAX_* control airlean-check's resource limits."""
    src = H + """
kernel void oob_lim(device int* out [[buffer(0)]], device const int* a [[buffer(1)]],
                    uint i [[thread_position_in_grid]]) {
    int acc = 0;
    for (int k = 0; k < 20; k++) acc += a[(i + uint(k)) & 31u];
    out[i + 32u] = acc;
}
"""
    d = Dispatch(
        kernel="oob_lim",
        library_kind="source",
        source=src,
        dispatch_kind="threads",
        grid=(32, 1, 1),
        threads_per_threadgroup=(32, 1, 1),
        pid=1,
        seq=0,
        buffers=[
            BufferBinding(0, 128, buffer_id="0xa", alloc_length=128, data=bytes(128), data_valid=True),
            BufferBinding(1, 128, buffer_id="0xb", alloc_length=128,
                          data=struct.pack("<32i", *([1] * 32)), data_valid=True),
        ],
    )
    rec = tmp_path / "oob_lim.jsonl"
    rec.write_text(d.to_json() + "\n", encoding="utf-8")
    res = run_pipeline([d], rec, Options(gpu=False, hazard=False, workers=1, witness=True))
    assert res.certificates, res.findings
    cpath = tmp_path / "oob_lim.cert.json"
    cpath.write_text(json.dumps(res.certificates[0][1]), encoding="utf-8")

    # Default limits: verified (exit 0 via CLI)
    assert cli.main(["verify", str(cpath)]) == 0

    # Tight byte cap: cannot check (exit 3)
    v_bytes, why_bytes = verify.lean_check(cpath, limits={"max_bytes": 64})
    assert v_bytes == verify.UNCHECKED and "64 bytes" in why_bytes, (v_bytes, why_bytes)
    assert cli.main(["verify", str(cpath), "--max-bytes", "64"]) == 3

    # Tight step cap: cannot check (exit 3)
    v_steps, why_steps = verify.lean_check(cpath, limits={"max_steps": 2})
    assert v_steps == verify.UNCHECKED and "limit" in why_steps, (v_steps, why_steps)
    assert cli.main(["verify", str(cpath), "--max-steps", "2"]) == 3

    # Generous limits: verified again
    assert cli.main(["verify", str(cpath), "--max-bytes", "1048576", "--max-steps", "500000"]) == 0
