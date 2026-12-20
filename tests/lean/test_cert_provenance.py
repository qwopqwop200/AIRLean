"""Witness & `prove --cert` provenance integrity (`bitcode_sha256` required on v2
metallib witness certificates, and full manifest/kernel/FC/option binding on `prove --cert`)."""
from __future__ import annotations

import json
import shutil
import struct
from pathlib import Path

import pytest

from airlean.analyze import Options, run_pipeline
from airlean.checks import kernel, prove
from airlean.dispatch import BufferBinding, Dispatch
from airlean.engine import verify

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]


def test_b9_v2_metallib_witness_cert_requires_bitcode_sha256(tmp_path: Path):
    """A v2 witness certificate for a `metallib` launch verifies with valid `bitcode_sha256`,
    and fails closed when `bitcode_sha256` is stripped, tampered, or the metallib is deleted."""
    src = tmp_path / "oob_mlib.metal"
    src.write_text(
        """#include <metal_stdlib>
using namespace metal;
kernel void oob_mlib(device const float* inp [[buffer(0)]],
                     device float* out [[buffer(1)]],
                     uint tid [[thread_position_in_grid]]) {
    out[tid] = inp[tid + 1];
}
"""
    )
    mlib = kernel.compile_to_metallib(src)
    # Copy metallib into tmp_path so we can test deleting it without touching shared cache
    local_mlib = tmp_path / "oob_mlib.metallib"
    shutil.copy2(mlib, local_mlib)

    rec = tmp_path / "rec.jsonl"
    a = struct.pack("<16f", *range(16))
    d = Dispatch(
        kernel="oob_mlib",
        library_kind="metallib",
        library_path=str(local_mlib),
        dispatch_kind="threads",
        grid=(16, 1, 1),
        threads_per_threadgroup=(16, 1, 1),
        pid=1,
        seq=0,
        buffers=[
            BufferBinding(0, 64, buffer_id="0xa", alloc_length=64, data=a, data_valid=True),
            BufferBinding(1, 64, buffer_id="0xb", alloc_length=64, data=bytes(64), data_valid=True),
        ],
    )
    rec.write_text(d.to_json() + "\n")

    res = run_pipeline(
        [d], str(rec), Options(gpu=False, hazard=False, diffexec=False, workers=1, cache=False, witness=True)
    )
    assert res.certificates, "expected at least one witness certificate"
    _f, cert_raw = res.certificates[0]
    cert = dict(cert_raw)
    assert cert["schema_version"] == 2
    assert cert.get("bitcode_sha256"), "v2 metallib cert must carry bitcode_sha256"

    cert_ok = tmp_path / "ok.json"
    cert_ok.write_text(json.dumps(cert))
    st, why = verify.lean_check(cert_ok, rec)
    assert st == verify.VERIFIED, why

    # 1. Stripping bitcode_sha256 fails closed
    stripped = dict(cert)
    stripped.pop("bitcode_sha256", None)
    cert_stripped = tmp_path / "stripped.json"
    cert_stripped.write_text(json.dumps(stripped))
    st_s, why_s = verify.lean_check(cert_stripped, rec)
    assert st_s == "cannot check" and "bitcode_sha256" in why_s

    # 2. Tampering bitcode_sha256 fails closed
    tampered = dict(cert, bitcode_sha256="0" * 64)
    cert_tampered = tmp_path / "tampered.json"
    cert_tampered.write_text(json.dumps(tampered))
    st_t, why_t = verify.lean_check(cert_tampered, rec)
    assert st_t == "cannot check" and "bitcode" in why_t

    # 3. Deleting the metallib fails closed (even when bitcode_sha256 is present)
    local_mlib.unlink()
    st_gone, why_gone = verify.lean_check(cert_ok, rec)
    assert st_gone == "cannot check" and "metallib" in why_gone


def test_b9_prove_cert_rejects_missing_manifest_and_cross_kernel_reuse(tmp_path: Path):
    """`airlean prove --check-cert` rejects deleted `manifest.json`, wrong kernel name,
    and mismatched function constants."""
    prove.require()
    src = tmp_path / "two_k.metal"
    src.write_text(
        """#include <metal_stdlib>
using namespace metal;
constant uint K [[function_constant(0)]];
kernel void k_one(device const uint* a [[buffer(0)]], device uint* out [[buffer(1)]],
                  uint tid [[thread_position_in_grid]]) {
    out[tid] = a[tid] * 2u + K;
}
kernel void k_two(device const uint* a [[buffer(0)]], device uint* out [[buffer(1)]],
                  uint tid [[thread_position_in_grid]]) {
    out[tid] = a[tid] * 2u + K;
}
"""
    )
    spec1 = tmp_path / "k1.spec"
    spec1.write_text(
        "kernel k_one\ngrid 4\nthreadgroup 4\n"
        "buffer 0 a u32[4]\nbuffer 1 out u32[4]\n"
        "ensure for i in 0..4: out[i] == a[i] + a[i] + 3\n"
    )
    spec2 = tmp_path / "k2.spec"
    spec2.write_text(spec1.read_text().replace("kernel k_one", "kernel k_two"))

    cert_dir = tmp_path / "cert_k1"
    r = prove.prove(src, spec1, cert=cert_dir, fcs=["0=uint32:3"])
    assert r["status"] == "proved", r

    # Valid re-check passes
    assert prove.prove(src, spec1, check_cert=cert_dir, fcs=["0=uint32:3"])["status"] == "proved"

    # Reusing k_one's cert for k_two is rejected
    r_cross = prove.prove(src, spec2, check_cert=cert_dir, fcs=["0=uint32:3"])
    assert r_cross["status"] == "unknown" and "kernel" in r_cross["reason"]

    # Reusing with different --fc is rejected
    r_fc = prove.prove(src, spec1, check_cert=cert_dir, fcs=["0=uint32:4"])
    assert r_fc["status"] == "unknown" and "manifest rejected" in r_fc["reason"]

    # Deleting manifest.json is rejected (cannot bypass provenance checks)
    no_man = tmp_path / "cert_no_manifest"
    shutil.copytree(cert_dir, no_man)
    (no_man / "manifest.json").unlink()
    r_nom = prove.prove(src, spec1, check_cert=no_man, fcs=["0=uint32:3"])
    assert r_nom["status"] == "unknown" and "missing manifest.json" in r_nom["reason"]


def _craft_metallib(entries: list[tuple[bytes, int, int]], *, fl_off: int = 0x58, bc_off: int | None = None) -> bytes:
    """Build a minimal synthetic MTLB container for testing Metallib.findBitcodeRange."""
    body = bytearray()
    for name_bytes, rel, mdsz in entries:
        tags = bytearray()
        tags += b"NAME" + struct.pack("<H", len(name_bytes)) + name_bytes
        tags += b"MDSZ" + struct.pack("<H", 8) + struct.pack("<Q", mdsz)
        tags += b"OFFT" + struct.pack("<H", 24) + struct.pack("<QQQ", 0, 0, rel)
        tags += b"ENDT"
        body += struct.pack("<I", 4 + len(tags)) + tags
    fl_size = len(body)
    fl_table = struct.pack("<I", len(entries)) + body
    if bc_off is None:
        bc_off = fl_off + len(fl_table)
    hdr = bytearray(0x58)
    hdr[0:4] = b"MTLB"
    struct.pack_into("<Q", hdr, 0x18, fl_off)
    struct.pack_into("<Q", hdr, 0x20, fl_size)
    struct.pack_into("<Q", hdr, 0x48, bc_off)
    buf = bytearray(max(bc_off + 32, fl_off + len(fl_table)))
    buf[0:0x58] = hdr
    buf[fl_off:fl_off + len(fl_table)] = fl_table
    if bc_off >= fl_off + len(fl_table) and bc_off + 4 <= len(buf):
        buf[bc_off:bc_off + 4] = b"\xde\xc0\x17\x0b"
    return bytes(buf)


def test_metallib_malformed_utf8_overlap_and_duplicate_fail_closed(tmp_path: Path):
    """Malformed MTLB containers (invalid UTF-8 NAME, overlapping bitcode/table, duplicate entry)
    return 'cannot check' cleanly without panicking."""
    src = tmp_path / "oob_mlib2.metal"
    src.write_text(
        """#include <metal_stdlib>
using namespace metal;
kernel void oob_mlib2(device const float* inp [[buffer(0)]],
                      device float* out [[buffer(1)]],
                      uint tid [[thread_position_in_grid]]) {
    out[tid] = inp[tid + 1];
}
"""
    )
    mlib = kernel.compile_to_metallib(src)
    local_mlib = tmp_path / "oob_mlib2.metallib"
    shutil.copy2(mlib, local_mlib)
    rec = tmp_path / "rec2.jsonl"
    d = Dispatch(
        kernel="oob_mlib2",
        library_kind="metallib",
        library_path=str(local_mlib),
        dispatch_kind="threads",
        grid=(16, 1, 1),
        threads_per_threadgroup=(16, 1, 1),
        pid=1,
        seq=0,
        buffers=[
            BufferBinding(
                0, 64, buffer_id="0xa", alloc_length=64,
                data=struct.pack("<16f", *range(16)), data_valid=True,
            ),
            BufferBinding(1, 64, buffer_id="0xb", alloc_length=64, data=bytes(64), data_valid=True),
        ],
    )
    rec.write_text(d.to_json() + "\n")
    res = run_pipeline(
        [d], str(rec), Options(gpu=False, hazard=False, diffexec=False, workers=1, cache=False, witness=True)
    )
    assert res.certificates
    cert_path = tmp_path / "cert2.json"
    cert_path.write_text(json.dumps(res.certificates[0][1]))

    # 1. Invalid UTF-8 in NAME tag must not panic (returns cannot check)
    local_mlib.write_bytes(_craft_metallib([(b"\xff\xfe\x00", 0, 16)]))
    st1, why1 = verify.lean_check(cert_path, rec)
    assert st1 == verify.UNCHECKED and "UTF-8" in why1, (st1, why1)

    # 2. Bitcode range overlapping function table fails closed
    local_mlib.write_bytes(_craft_metallib([(b"oob_mlib2\x00", 0, 16)], fl_off=0x58, bc_off=0x58))
    st2, why2 = verify.lean_check(cert_path, rec)
    assert st2 == verify.UNCHECKED and "overlaps" in why2, (st2, why2)

    # 3. Duplicate function entries for the same kernel fail closed
    local_mlib.write_bytes(_craft_metallib([(b"oob_mlib2\x00", 0, 8), (b"oob_mlib2\x00", 8, 8)]))
    st3, why3 = verify.lean_check(cert_path, rec)
    assert st3 == verify.UNCHECKED and "duplicate" in why3, (st3, why3)
