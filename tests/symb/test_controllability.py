"""Tests for DEFINITE OOB primitive and input-controllability labeling."""
from __future__ import annotations

import struct

import pytest

from airlean.air.compile import compile_metal
from airlean.checks import controllability
from airlean.dispatch import DEFINITE, BufferBinding, BytesBinding, Dispatch
from airlean.engine.runopts import SemOptions
from airlean.lean import stageb as leanstageb
from airlean.report import output

pytestmark = pytest.mark.toolchain

_METAL_SRC = """\
#include <metal_stdlib>
using namespace metal;

kernel void gather_oob_write(device const uint* idx [[buffer(0)]],
                             device float* out [[buffer(1)]],
                             uint tid [[thread_position_in_grid]]) {
    out[idx[tid]] = 1.0f;
}

kernel void setbytes_oob_read(device const float* src [[buffer(0)]],
                              device float* out [[buffer(1)]],
                              constant uint& off [[buffer(2)]],
                              uint tid [[thread_position_in_grid]]) {
    out[tid] = src[tid + off];
}

kernel void fixed_offset_oob_write(device const float* src [[buffer(0)]],
                                   device float* out [[buffer(1)]],
                                   uint tid [[thread_position_in_grid]]) {
    out[tid + 10] = src[tid];
}
"""


def test_controllable_oob_write_via_index_buffer(tmp_path):
    src = tmp_path / "ctrl.metal"
    src.write_text(_METAL_SRC)
    ll = compile_metal(src, std="metal3.1")

    d = Dispatch(
        kernel="gather_oob_write",
        grid=(1, 1, 1),
        threads_per_threadgroup=(4, 1, 1),
        buffers=[
            BufferBinding(index=0, length=16, data=struct.pack("<IIII", 10, 11, 12, 13), data_valid=True),
            BufferBinding(index=1, length=16, data=b"\x00" * 16, data_valid=True),
        ],
    )
    res = leanstageb.run_dispatch(str(ll), d, options=SemOptions())
    oob = [f for f in res.findings if f.kind == "oob-write" and f.tier == DEFINITE]
    assert oob, f"expected DEFINITE oob-write, got {res.findings}"
    f = oob[0]
    tier_before = f.tier
    info = controllability.check_finding(f, d, str(ll))
    assert f.tier == tier_before == DEFINITE
    assert info["primitive"] == "device-oob-write"
    assert info["input_controllable"] is True
    wit = info["input_controllable_witness"]
    assert wit["binding"] == "buffer(0)"
    assert wit["original_address"] != wit["perturbed_address"]


def test_controllable_oob_read_via_setbytes(tmp_path):
    src = tmp_path / "ctrl_sb.metal"
    src.write_text(_METAL_SRC)
    ll = compile_metal(src, std="metal3.1")

    d = Dispatch(
        kernel="setbytes_oob_read",
        grid=(1, 1, 1),
        threads_per_threadgroup=(4, 1, 1),
        buffers=[
            BufferBinding(index=0, length=16, data=b"\x00" * 16, data_valid=True),
            BufferBinding(index=1, length=16, data=b"\x00" * 16, data_valid=True),
        ],
        bytes_args=[BytesBinding(index=2, data=struct.pack("<I", 10))],
    )
    res = leanstageb.run_dispatch(str(ll), d, options=SemOptions())
    oob = [f for f in res.findings if f.kind == "oob-read" and f.tier == DEFINITE]
    assert oob, f"expected DEFINITE oob-read, got {res.findings}"
    f = oob[0]
    info = controllability.check_finding(f, d, str(ll))
    assert info["primitive"] == "device-oob-read"
    assert info["input_controllable"] is True
    assert info["input_controllable_witness"]["binding"] == "setBytes(2)"


def test_fixed_offset_oob_is_not_input_controllable(tmp_path):
    src = tmp_path / "fixed.metal"
    src.write_text(_METAL_SRC)
    ll = compile_metal(src, std="metal3.1")

    d = Dispatch(
        kernel="fixed_offset_oob_write",
        grid=(1, 1, 1),
        threads_per_threadgroup=(4, 1, 1),
        buffers=[
            BufferBinding(index=0, length=16, data=struct.pack("<ffff", 1.0, 2.0, 3.0, 4.0), data_valid=True),
            BufferBinding(index=1, length=16, data=b"\x00" * 16, data_valid=True),
        ],
    )
    res = leanstageb.run_dispatch(str(ll), d, options=SemOptions())
    oob = [f for f in res.findings if f.kind == "oob-write" and f.tier == DEFINITE]
    assert oob, f"expected DEFINITE oob-write, got {res.findings}"
    f = oob[0]
    info = controllability.check_finding(f, d, str(ll))
    assert f.tier == DEFINITE
    assert info["primitive"] == "device-oob-write"
    assert info["input_controllable"] is False
    assert "input_controllable_witness" not in info


def test_sarif_surfaces_primitive_and_input_controllable():
    doc = {
        "airlean_version": "0.1.0",
        "exit_code": 1,
        "notes": [],
        "findings": [
            {
                "kind": "oob-write",
                "tier": "definite",
                "kernel": "gather_oob_write",
                "line": 10,
                "src": "",
                "message": "write past buffer(1)",
                "details": {
                    "primitive": "device-oob-write",
                    "input_controllable": True,
                },
            },
            {
                "kind": "oob-write",
                "tier": "definite",
                "kernel": "fixed_offset_oob_write",
                "line": 20,
                "src": "",
                "message": "write past buffer(1)",
                "details": {
                    "primitive": "device-oob-write",
                    "input_controllable": False,
                },
            },
        ],
    }
    sar = output.sarif(doc)
    r0, r1 = sar["runs"][0]["results"]
    assert r0["level"] == "error"
    assert r0["properties"]["primitive"] == "device-oob-write"
    assert r0["properties"]["input-controllable"] is True
    assert "input-controllable" in r0["properties"]["tags"]

    assert r1["level"] == "error"
    assert r1["properties"]["primitive"] == "device-oob-write"
    assert r1["properties"]["input-controllable"] is False
    assert "tags" not in r1["properties"]


def test_candidate_probes_order_low_bytes_first_and_label_oob_caches_probes(monkeypatch):
    """Low bytes of every setBytes binding precede high bytes of 64-bit scalars, and label_oob
    reuses identical probe runs across multiple DEFINITE OOB findings on the same (dispatch, tg)."""
    from types import SimpleNamespace

    from airlean.dispatch import Finding
    from airlean.engine.runopts import SemResult

    d = Dispatch(
        kernel="k",
        grid=(1, 1, 1),
        threads_per_threadgroup=(256, 1, 1),
        bytes_args=[
            BytesBinding(index=2, data=struct.pack("<Q", 1)),
            BytesBinding(index=3, data=struct.pack("<Q", 512)),
        ],
    )
    f1 = Finding("oob-read", DEFINITE, "k", "oob", line=10, witness=d.key(),
                 thread=((0, 0, 0), (0, 0, 0)), address="buffer(0) +100 [4 bytes]")
    f2 = Finding("oob-write", DEFINITE, "k", "oob", line=20, witness=d.key(),
                 thread=((0, 0, 0), (1, 0, 0)), address="buffer(1) +200 [4 bytes]")

    probes = controllability._candidate_probes(d, f1, 10)
    assert probes[:4] == [("bytes", 2, 0), ("bytes", 3, 0), ("bytes", 2, 4), ("bytes", 3, 4)]
    assert controllability._probe_step_limit(d) == 8_192

    calls = []

    def fake_run(ll, d2, *, tg_sample, max_steps_per_thread, options):
        calls.append((tuple((b.index, b.data) for b in d2.bytes_args), max_steps_per_thread, options.fills))
        res = SemResult()
        if d2.bytes_args[1].data != d.bytes_args[1].data:
            res.findings = [
                Finding("oob-read", DEFINITE, "k", "oob", line=10, address="buffer(0) +104 [4 bytes]"),
                Finding("oob-write", DEFINITE, "k", "oob", line=20, address="buffer(1) +204 [4 bytes]"),
            ]
        return res

    from airlean.lean import covcheck
    monkeypatch.setattr(leanstageb, "run_dispatch", fake_run)
    monkeypatch.setattr(covcheck, "data_dep_buffers", lambda _items: {})
    rep = SimpleNamespace(dispatch=d, ll="fake.ll")
    controllability.label_oob([f1, f2], [d], [rep])

    assert f1.details["input_controllable"] is True
    assert f2.details["input_controllable"] is True
    assert len(calls) == 2  # f2 reused both cached probe runs from f1
    assert all(steps == 8_192 and fills == () for _, steps, fills in calls)
