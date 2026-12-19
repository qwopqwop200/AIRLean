"""Stage B and GPU cross-check tests for macOS 27 / Metal 4.1 FP8, FP4, and multi-plane MX tensors."""

from __future__ import annotations

import gzip
import subprocess
from pathlib import Path

import pytest

from airlean.air.compile import compile_metal, std_supported
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.gpu.runner import run_on_gpu
from airlean.hazard.access import access_sets
from airlean.lean.stageb import run_dispatch

_GPU_METAL41 = [
    pytest.mark.gpu,
    pytest.mark.skipif(not std_supported("metal4.1"), reason="Metal 4.1 toolchain required"),
]
_FIXTURE_LL_GZ = Path(__file__).parents[1] / "fixtures" / "air" / "fp8_mx_buggy_fixed.ll.gz"


@pytest.mark.lean
def test_fp8_fp4_mx_precompiled_air_buggy_and_fixed(tmp_path: Path) -> None:
    """L5: GPU-free and toolchain-free Stage B tests for Metal 4.1 FP8/FP4 pack/unpack and
    multi-plane MX tensors from precompiled AIR."""
    ll = tmp_path / "fp8_mx_buggy_fixed.ll"
    ll.write_bytes(gzip.decompress(_FIXTURE_LL_GZ.read_bytes()))

    # 1. Multi-plane MX tensor scale-plane OOB (buggy) vs in-bounds (fixed)
    data_buf = bytes([0x10 + (i % 64) for i in range(128)])
    d_mx_bug = Dispatch(
        kernel="mx_read", dispatch_kind="threads", grid=(128, 1, 1), threads_per_threadgroup=(32, 1, 1),
        buffers=[
            BufferBinding(0, len(data_buf), buffer_id="b0", data=data_buf, data_valid=True),
            BufferBinding(1, 2, buffer_id="b1", data=bytes([0x7F, 0x80]), data_valid=True),
            BufferBinding(2, 128 * 4, buffer_id="b2", data=bytes(128 * 4), data_valid=True),
        ],
    )
    r_mx_bug = run_dispatch(ll, d_mx_bug)
    assert not r_mx_bug.unsupported, r_mx_bug.unsupported
    assert any(f.kind == "oob-read" and f.tier == DEFINITE for f in r_mx_bug.findings), r_mx_bug.findings

    d_mx_ok = Dispatch(
        kernel="mx_read", dispatch_kind="threads", grid=(128, 1, 1), threads_per_threadgroup=(32, 1, 1),
        buffers=[
            BufferBinding(0, len(data_buf), buffer_id="b0", data=data_buf, data_valid=True),
            BufferBinding(1, 4, buffer_id="b1", data=bytes([0x7F, 0x80, 0x81, 0x82]), data_valid=True),
            BufferBinding(2, 128 * 4, buffer_id="b2", data=bytes(128 * 4), data_valid=True),
        ],
    )
    r_mx_ok = run_dispatch(ll, d_mx_ok)
    assert not r_mx_ok.unsupported, r_mx_ok.unsupported
    assert r_mx_ok.findings == [], r_mx_ok.findings

    # 2. FP8 E4M3/E5M2 + FP4 E2M1 unpack/pack: 0x48 == 4.0 -> OOB on 4-elem out; 0x38 == 1.0 -> clean
    d_fp_bug = Dispatch(
        kernel="fp8_fp4_pack_oob", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
        buffers=[
            BufferBinding(0, 4, buffer_id="b0", data=bytes([0x48, 0x38, 0x38, 0x38]), data_valid=True),
            BufferBinding(1, 16, buffer_id="b1", data=bytes(16), data_valid=True),
        ],
    )
    r_fp_bug = run_dispatch(ll, d_fp_bug)
    assert not r_fp_bug.unsupported, r_fp_bug.unsupported
    assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in r_fp_bug.findings), r_fp_bug.findings

    d_fp_ok = Dispatch(
        kernel="fp8_fp4_pack_oob", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
        buffers=[
            BufferBinding(0, 4, buffer_id="b0", data=bytes([0x38, 0x38, 0x38, 0x38]), data_valid=True),
            BufferBinding(1, 16, buffer_id="b1", data=bytes(16), data_valid=True),
        ],
    )
    r_fp_ok = run_dispatch(ll, d_fp_ok)
    assert not r_fp_ok.unsupported, r_fp_ok.unsupported
    assert r_fp_ok.findings == [], r_fp_ok.findings


def _compile_both(tmp_path: Path, name: str, src: str) -> tuple[Path, Path]:
    src_p = tmp_path / f"{name}.metal"
    src_p.write_text(src)
    ll = compile_metal(src_p, std="metal4.1")
    air = tmp_path / f"{name}.air"
    lib = tmp_path / f"{name}.metallib"
    subprocess.run(["xcrun", "-sdk", "macosx", "metal", "-std=metal4.1", "-c", str(src_p), "-o", str(air)], check=True)
    subprocess.run(["xcrun", "-sdk", "macosx", "metallib", str(air), "-o", str(lib)], check=True)
    return ll, lib


def _dispatch(
    kernel: str,
    lib: Path,
    inputs: dict[int, bytes],
    grid: tuple[int, int, int],
    tptg: tuple[int, int, int],
) -> Dispatch:
    return Dispatch(
        kernel=kernel,
        library_kind="file",
        library_path=str(lib),
        dispatch_kind="threads",
        grid=grid,
        threads_per_threadgroup=tptg,
        buffers=[BufferBinding(index=i, buffer_id=f"b{i}", length=len(b), data=b) for i, b in sorted(inputs.items())],
    )


@pytest.mark.gpu
@pytest.mark.skipif(not std_supported("metal4.1"), reason="Metal 4.1 toolchain required")
def test_fp8_fp4_unpack_and_pack_match_gpu_bit_for_bit(tmp_path: Path) -> None:
    """Lean evaluator matches M4 Pro Metal 4.1 hardware bit-for-bit on FP8 E4M3, FP8 E5M2, and FP4 E2M1."""
    src = """
#include <metal_stdlib>
#include <metal_packed_numeric>
using namespace metal;

kernel void fp8_fp4_roundtrip(
    device const uchar4 *in4 [[buffer(0)]],
    device uint4 *u_e4m3 [[buffer(1)]],
    device uint4 *u_e5m2 [[buffer(2)]],
    device uint4 *u_e2m1_lo [[buffer(3)]],
    device uchar4 *p_e4m3 [[buffer(4)]],
    device uchar4 *p_e5m2 [[buffer(5)]],
    device uchar4 *p_e2m1 [[buffer(6)]],
    uint tid [[thread_position_in_grid]])
{
    uchar4 b = in4[tid];
    float4 f43 = unpack<float>(packed_metal_fp8_e4m3<4>(b));
    float4 f52 = unpack<float>(packed_metal_fp8_e5m2<4>(b));
    auto f4 = unpack<float>(packed_metal_fp4_e2m1<8>(b));
    u_e4m3[tid] = as_type<uint4>(f43);
    u_e5m2[tid] = as_type<uint4>(f52);
    u_e2m1_lo[tid] = as_type<uint4>(float4(f4[0], f4[1], f4[2], f4[3]));
    p_e4m3[tid] = pack<metal_fp8_e4m3_format>(f43).as_storage_type();
    p_e5m2[tid] = pack<metal_fp8_e5m2_format>(f52).as_storage_type();
    p_e2m1[tid] = pack<metal_fp4_e2m1_format>(f4).as_storage_type();
}
"""
    ll, lib = _compile_both(tmp_path, "fp8_rt", src)
    # Cover finite, subnormal, zero, -0.0, max normal, Inf (E5M2), and NaN bytes
    sample = bytes([
        0x00, 0x01, 0x07, 0x08,
        0x38, 0x3C, 0x7B, 0x7E,
        0x80, 0x81, 0xB8, 0xFE,
        0x7C, 0xFC, 0x12, 0x7A,
    ])
    inputs = {
        0: sample,
        1: bytes(len(sample) * 4),
        2: bytes(len(sample) * 4),
        3: bytes(len(sample) * 4),
        4: bytes(len(sample)),
        5: bytes(len(sample)),
        6: bytes(len(sample)),
    }
    d = _dispatch("fp8_fp4_roundtrip", lib, inputs, grid=(4, 1, 1), tptg=(4, 1, 1))
    gpu = run_on_gpu(d, code=lib, inputs=inputs)
    assert gpu.status == "ok", gpu.error

    res = run_dispatch(ll, d)
    assert not res.unsupported
    assert res.findings == []
    acc = access_sets(d)
    for idx in (1, 2, 3, 4, 5, 6):
        assert acc.final[f"b{idx}"][0].tobytes() == gpu.buffers_out[idx], f"mismatch on buffer {idx}"


@pytest.mark.gpu
@pytest.mark.skipif(not std_supported("metal4.1"), reason="Metal 4.1 toolchain required")
def test_multiplane_mx_tensor_scale_oob_buggy_and_fixed(tmp_path: Path) -> None:
    """Multi-plane MX tensor catches scale-plane OOB read (DEFINITE) and clears the fixed launch."""
    src = """
#include <metal_stdlib>
#include <metal_tensor>
#include <metal_packed_numeric>
using namespace metal;

kernel void mx_read(
    device uchar *data [[buffer(0)]],
    device uchar *scales [[buffer(1)]],
    device uint *out [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    auto plane = tensor_blockwise<tensor_plane_scales, device metal_fp8_ue8m0_format, 32, 1>(scales);
    tensor<device metal_fp8_e4m3_format, dextents<int, 2>, tensor_inline,
           tensor_blockwise<tensor_plane_scales, device metal_fp8_ue8m0_format, 32, 1>>
        t(data, dextents<int, 2>(32, 4), plane);
    int ed = t.get_extent<tensor_plane_data>(0);
    int es = t.get_extent<tensor_plane_scales>(0);
    uchar d0 = t.get<tensor_plane_data>(int(tid % 32), int(tid / 32));
    uchar s0 = t.get<tensor_plane_scales>(0, int(tid / 32));
    out[tid] = uint(ed) + uint(es) + uint(d0) + uint(s0);
}
"""
    ll, lib = _compile_both(tmp_path, "mx_read", src)
    data_buf = bytes([0x10 + (i % 64) for i in range(128)])
    # Buggy: scales buffer only has 2 bytes instead of 4 (rows 2 and 3 read OOB on scale plane!)
    buggy_inputs = {0: data_buf, 1: bytes([0x7F, 0x80]), 2: bytes(128 * 4)}
    d_buggy = _dispatch("mx_read", lib, buggy_inputs, grid=(128, 1, 1), tptg=(32, 1, 1))
    r_buggy = run_dispatch(ll, d_buggy)
    assert not r_buggy.unsupported
    assert any(f.kind == "oob-read" and f.tier == "definite" for f in r_buggy.findings), r_buggy.findings

    # Fixed: scales buffer has all 4 bytes; output matches M4 Pro GPU bit-for-bit
    fixed_inputs = {0: data_buf, 1: bytes([0x7F, 0x80, 0x81, 0x82]), 2: bytes(128 * 4)}
    d_fixed = _dispatch("mx_read", lib, fixed_inputs, grid=(128, 1, 1), tptg=(32, 1, 1))
    r_fixed = run_dispatch(ll, d_fixed)
    assert not r_fixed.unsupported
    assert r_fixed.findings == []
    gpu = run_on_gpu(d_fixed, code=lib, inputs=fixed_inputs)
    assert gpu.status == "ok", gpu.error
    acc = access_sets(d_fixed)
    assert acc.final["b2"][0].tobytes() == gpu.buffers_out[2]


@pytest.mark.gpu
@pytest.mark.skipif(not std_supported("metal4.1"), reason="Metal 4.1 toolchain required")
def test_multiplane_mx_tensor_slice_and_data_oob_write(tmp_path: Path) -> None:
    """Multi-plane slice advances both data and scale planes and catches data-plane OOB writes."""
    src = """
#include <metal_stdlib>
#include <metal_tensor>
#include <metal_packed_numeric>
using namespace metal;

kernel void mx_slice_store(
    device uchar *data [[buffer(0)]],
    device uchar *scales [[buffer(1)]],
    device uchar *out [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    auto plane = tensor_blockwise<tensor_plane_scales, device metal_fp8_ue8m0_format, 32, 1>(scales);
    tensor<device metal_fp8_e4m3_format, dextents<int, 2>, tensor_inline,
           tensor_blockwise<tensor_plane_scales, device metal_fp8_ue8m0_format, 32, 1>>
        t(data, dextents<int, 2>(64, 2), plane);
    auto sl = t.slice(32, 1);
    uchar d = sl.get<tensor_plane_data>(int(tid), 0);
    uchar s = sl.get<tensor_plane_scales>(0, 0);
    sl.set<tensor_plane_data>(uchar(d ^ s), int(tid), 0);
    out[tid] = uchar(d ^ s);
}
"""
    ll, lib = _compile_both(tmp_path, "mx_slice", src)
    # Fixed: full 128-byte data buffer, 4-byte scale buffer (2x2 blocks)
    data_ok = bytes([i & 0xFF for i in range(128)])
    scales_ok = bytes([0x11, 0x22, 0x33, 0x44])
    fixed_inputs = {0: data_ok, 1: scales_ok, 2: bytes(32)}
    d_fixed = _dispatch("mx_slice_store", lib, fixed_inputs, grid=(32, 1, 1), tptg=(32, 1, 1))
    r_fixed = run_dispatch(ll, d_fixed)
    assert not r_fixed.unsupported
    assert r_fixed.findings == []
    gpu = run_on_gpu(d_fixed, code=lib, inputs=fixed_inputs)
    assert gpu.status == "ok", gpu.error
    acc = access_sets(d_fixed)
    assert acc.final["b0"][0].tobytes() == gpu.buffers_out[0]
    assert acc.final["b2"][0].tobytes() == gpu.buffers_out[2]

    # Buggy: truncated data buffer (96 bytes instead of 128) -> sliced store writes OOB!
    buggy_inputs = {0: data_ok[:96], 1: scales_ok, 2: bytes(32)}
    d_buggy = _dispatch("mx_slice_store", lib, buggy_inputs, grid=(32, 1, 1), tptg=(32, 1, 1))
    r_buggy = run_dispatch(ll, d_buggy)
    assert not r_buggy.unsupported
    assert any(f.kind in ("oob-read", "oob-write") and f.tier == "definite" for f in r_buggy.findings), r_buggy.findings


@pytest.mark.gpu
@pytest.mark.skipif(not std_supported("metal4.1"), reason="Metal 4.1 toolchain required")
def test_fp4_multiplane_tensor_matches_gpu(tmp_path: Path) -> None:
    """Sub-byte packed FP4 E2M1 multi-plane tensor loads match M4 Pro GPU bit-for-bit."""
    src = """
#include <metal_stdlib>
#include <metal_tensor>
#include <metal_packed_numeric>
using namespace metal;

kernel void mx_fp4_read(
    device uchar *data [[buffer(0)]],
    device uchar *scales [[buffer(1)]],
    device uchar4 *out [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    auto plane = tensor_blockwise<tensor_plane_scales, device metal_fp8_ue8m0_format, 32, 1>(scales);
    tensor<device metal_fp4_e2m1_format, dextents<int, 2>, tensor_inline,
           tensor_blockwise<tensor_plane_scales, device metal_fp8_ue8m0_format, 32, 1>>
        t(data, dextents<int, 2>(32, 2), plane);
    auto v = t.get<tensor_plane_data, packed_metal_fp4_e2m1<8>>(int((tid % 4) * 8), int(tid / 4));
    auto s = t.get<tensor_plane_scales>(0, int(tid / 4));
    out[tid] = v.as_storage_type() ^ uchar4(s);
}
"""
    ll, lib = _compile_both(tmp_path, "mx_fp4", src)
    # 32x2 FP4 elements = 64 nibbles = 32 bytes; 2 scales = 2 bytes
    inputs = {0: bytes(range(32)), 1: bytes([0x55, 0xAA]), 2: bytes(8 * 4)}
    d = _dispatch("mx_fp4_read", lib, inputs, grid=(8, 1, 1), tptg=(8, 1, 1))
    r = run_dispatch(ll, d)
    assert not r.unsupported
    assert r.findings == []
    gpu = run_on_gpu(d, code=lib, inputs=inputs)
    assert gpu.status == "ok", gpu.error
    acc = access_sets(d)
    assert acc.final["b2"][0].tobytes() == gpu.buffers_out[2]
