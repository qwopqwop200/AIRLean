"""Tests for MSL version and SDK compile matrix."""
from __future__ import annotations

import struct

import pytest

from airlean.lean import stageb as leanstageb

pytestmark = pytest.mark.toolchain
from airlean.air.compile import available_sdks, supported_stds
from airlean.air.matrix import compile_matrix
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch

_BUGGY_OOB_MSL = """
#include <metal_stdlib>
using namespace metal;
kernel void oob_pair(device const float* src [[buffer(0)]],
                     device float* dst [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    dst[i] = src[i + 1];
}
"""

_FIXED_OOB_MSL = """
#include <metal_stdlib>
using namespace metal;
kernel void oob_pair(device const float* src [[buffer(0)]],
                     device float* dst [[buffer(1)]],
                     constant uint& n [[buffer(2)]],
                     uint i [[thread_position_in_grid]]) {
    if (i < n) dst[i] = src[i];
}
"""

_MSL32_ONLY_MSL = """
#include <metal_stdlib>
using namespace metal;
#if __METAL_VERSION__ < 320
#error "requires Metal 3.2+"
#endif
kernel void msl32_only(device float* dst [[buffer(0)]],
                       uint i [[thread_position_in_grid]]) {
    dst[i] = float(i);
}
"""


def _dispatch_for(kernel: str, with_n: bool) -> Dispatch:
    n = 8
    bufs = [
        BufferBinding(index=0, length=n * 4, data=struct.pack(f"<{n}f", *range(n)), data_valid=True),
        BufferBinding(index=1, length=n * 4, data=bytes(n * 4), data_valid=True),
    ]
    if with_n:
        bufs.append(BufferBinding(index=2, length=4, data=struct.pack("<I", n), data_valid=True))
    return Dispatch(
        kernel=kernel,
        grid=(n, 1, 1),
        threads_per_threadgroup=(n, 1, 1),
        dispatch_kind="threads",
        buffers=bufs,
    )


def test_supported_stds_and_sdks_non_empty():
    sdks = available_sdks()
    assert "macosx" in sdks
    assert all("simulator" not in s.lower() for s in sdks)
    stds = supported_stds(sdk="macosx")
    assert len(stds) >= 3
    assert "metal3.2" in stds


def test_compile_matrix_all_supported_msl_versions_parse_and_evaluate(tmp_path):
    stds = supported_stds(sdk="macosx")
    buggy = compile_matrix(
        text=_BUGGY_OOB_MSL,
        stds=stds,
        sdks=("macosx",),
        fast_math_modes=(False, True),
        check_lean_parse=True,
        out_dir=tmp_path / "buggy",
    )
    assert len(buggy.cells) == len(stds) * 2
    assert not buggy.failed
    assert not buggy.divergent
    assert all(c.air_parsed is True for c in buggy.cells)

    fixed = compile_matrix(
        text=_FIXED_OOB_MSL,
        stds=stds,
        sdks=("macosx",),
        fast_math_modes=(False,),
        check_lean_parse=True,
        out_dir=tmp_path / "fixed",
    )
    assert len(fixed.cells) == len(stds)
    assert not fixed.failed

    # Every compiled AIR across metal3.0..metal4.x must keep buggy=DEFINITE and fixed=clean.
    d_bug = _dispatch_for("oob_pair", with_n=False)
    for c in buggy.cells:
        if c.target.fast_math:
            continue
        res = leanstageb.run_dispatch(c.ll_path, d_bug)
        assert any(f.kind == "oob-read" and f.tier == DEFINITE for f in res.findings), c.target.label()

    d_fix = _dispatch_for("oob_pair", with_n=True)
    for c in fixed.cells:
        res = leanstageb.run_dispatch(c.ll_path, d_fix)
        assert not [f for f in res.findings if f.kind == "oob-read"], c.target.label()


def test_compile_matrix_detects_version_divergence_and_routes_to_lean(tmp_path):
    stds = supported_stds(sdk="macosx")
    if "metal3.0" not in stds or "metal3.2" not in stds:
        pytest.skip("requires both metal3.0 and metal3.2 in local toolchain")
    res = compile_matrix(
        text=_MSL32_ONLY_MSL,
        stds=("metal3.0", "metal3.2"),
        sdks=("macosx",),
        out_dir=tmp_path,
    )
    assert res.divergent is True
    assert [c.target.std for c in res.failed] == ["metal3.0"]
    assert [c.target.std for c in res.passed] == ["metal3.2"]
    assert "requires Metal 3.2+" in res.failed[0].first_error
    assert "1/2 passed" in res.summary()

    fs = res.to_findings("msl32_only.metal")
    assert len(fs) == 1
    assert fs[0].kind == "kernel-build-failed"
    assert fs[0].tier == SUSPECT
    assert "verdictcheck build-fail" in fs[0].details["lean"]


def test_compile_matrix_multi_sdk_when_available(tmp_path):
    sdks = [s for s in available_sdks(("macosx", "iphoneos"))]
    if len(sdks) < 2:
        pytest.skip("only one Apple device SDK installed")
    res = compile_matrix(
        text=_FIXED_OOB_MSL,
        stds=("metal3.2",),
        sdks=sdks,
        check_lean_parse=True,
        out_dir=tmp_path,
    )
    assert len(res.cells) == len(sdks)
    assert not res.failed
    assert all(c.air_parsed is True for c in res.cells)
