"""Regression tests verifying Stage B already catches short `setBytes` blobs."""
from __future__ import annotations

import struct

import pytest

from airlean.air.compile import compile_metal
from airlean.dispatch import DEFINITE, BufferBinding, BytesBinding, Dispatch
from airlean.engine.runopts import SemOptions
from airlean.lean import stageb as leanstageb

pytestmark = pytest.mark.toolchain

_METAL_SRC = """\
#include <metal_stdlib>
using namespace metal;

struct Params {
    uint a;
    uint b;
    uint c;
    uint d;
};

kernel void use_all(constant Params& p [[buffer(0)]],
                    device uint* out [[buffer(1)]],
                    uint tid [[thread_position_in_grid]]) {
    if (tid < 4) {
        out[tid] = p.a + p.b + p.c + p.d;
    }
}

kernel void use_prefix_only(constant Params& p [[buffer(0)]],
                            device uint* out [[buffer(1)]],
                            uint tid [[thread_position_in_grid]]) {
    if (tid < 4) {
        out[tid] = p.a + p.b;
    }
}
"""


def _run(ll, kernel: str, blob: bytes):
    d = Dispatch(
        kernel=kernel,
        grid=(1, 1, 1),
        threads_per_threadgroup=(4, 1, 1),
        buffers=[BufferBinding(index=1, length=16, data=b"\x00" * 16, data_valid=True)],
        bytes_args=[BytesBinding(index=0, data=blob)],
    )
    return leanstageb.run_dispatch(str(ll), d, options=SemOptions())


def test_stage_b_catches_short_setbytes_read_as_definite_and_allows_prefix_only(tmp_path):
    src = tmp_path / "short_blob.metal"
    src.write_text(_METAL_SRC)
    ll = compile_metal(src, std="metal3.1")

    # Buggy: 8-byte setBytes blob passed to a 16-byte struct where fields c, d are read.
    res_buggy = _run(ll, "use_all", struct.pack("<II", 1, 2))
    assert res_buggy.unsupported is None
    oob = [f for f in res_buggy.findings if f.kind == "oob-read" and "setBytes(0)" in f.message]
    assert oob, f"expected DEFINITE oob-read on short setBytes(0), got {res_buggy.findings}"
    assert all(f.tier == DEFINITE for f in oob)

    # Fixed: full 16-byte setBytes blob -> clean.
    res_fixed = _run(ll, "use_all", struct.pack("<IIII", 1, 2, 3, 4))
    assert res_fixed.unsupported is None
    assert res_fixed.findings == []

    # Valid prefix-only: 8-byte setBytes blob when kernel only loads fields a, b -> clean (no FP).
    res_prefix = _run(ll, "use_prefix_only", struct.pack("<II", 1, 2))
    assert res_prefix.unsupported is None
    assert res_prefix.findings == []
