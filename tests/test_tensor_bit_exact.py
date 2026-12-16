"""Tests for 8-20 (L3): bit-exact tensor op value model for matmul2d and convolution2d."""
from __future__ import annotations

from pathlib import Path

import numpy as np
import pytest

from airlean.air.compile import compile_metal
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.hazard.access import access_sets
from airlean.leanstageb import run_dispatch
from research.harness import gpu

pytestmark = [pytest.mark.gpu, pytest.mark.toolchain, pytest.mark.lean]


def _f32_to_bf16_u16(arr: np.ndarray) -> np.ndarray:
    u = np.asarray(arr, np.float32).view(np.uint32)
    return ((u + 0x7FFF + ((u >> 16) & 1)) >> 16).astype(np.uint16)


@pytest.mark.parametrize(
    "lt,rt,dt,ta,tb,tc",
    [
        ("f16", "f32", "f32", "half", "float", "float"),
        ("f32", "bf16", "f32", "float", "bfloat", "float"),
        ("bf16", "f32", "f32", "bfloat", "float", "float"),
        ("f16", "bf16", "f32", "half", "bfloat", "float"),
        ("bf16", "f16", "f32", "bfloat", "half", "float"),
        ("u8", "u8", "i32", "uint8_t", "uint8_t", "int32_t"),
    ],
)
def test_matmul2d_newly_exact_types_match_gpu_bit_for_bit(lt, rt, dt, ta, tb, tc):
    M, N, K = 16, 16, 32
    src = f"""
#include <metal_stdlib>
#include <metal_tensor>
#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>
using namespace metal;
using namespace mpp::tensor_ops;
kernel void mm_exact(device {ta}* a [[buffer(0)]], device {tb}* b [[buffer(1)]], device {tc}* c [[buffer(2)]]) {{
  auto A = tensor<device {ta}, dextents<int32_t, 2>, tensor_inline>(a, dextents<int32_t, 2>({K}, {M}));
  auto B = tensor<device {tb}, dextents<int32_t, 2>, tensor_inline>(b, dextents<int32_t, 2>({N}, {K}));
  auto C = tensor<device {tc}, dextents<int32_t, 2>, tensor_inline>(c, dextents<int32_t, 2>({N}, {M}));
  constexpr auto desc = matmul2d_descriptor({M}, {N}, {K}, false, false, false);
  matmul2d<desc, execution_simdgroups<1>> op;
  auto cT = op.template get_destination_cooperative_tensor<decltype(A), decltype(B), {tc}>();
  for (uint16_t i = 0; i < cT.get_capacity(); ++i) if (cT.is_valid_element(i)) cT[i] = 0;
  op.run(A, B, cT);
  cT.store(C);
}}
"""
    rng = np.random.default_rng(77)

    def _mk(t: str, shape: tuple[int, int]) -> np.ndarray:
        if t == "u8":
            return rng.integers(0, 256, shape, dtype=np.uint8)
        raw = rng.standard_normal(shape).astype(np.float32) * 3.0
        if t == "f32":
            return raw
        if t == "f16":
            return raw.astype(np.float16)
        return _f32_to_bf16_u16(raw)

    A = _mk(lt, (M, K))
    B = _mk(rt, (K, N))
    C = np.zeros((M, N), dtype=np.int32 if dt == "i32" else np.float32)

    g = gpu()
    r_gpu = g.run(src, "mm_exact", (1,), (32,), [A, B, C], kind="threadgroups", std="4.0")
    assert r_gpu.ok, r_gpu.error

    ll = compile_metal(text=src, std="metal4.0")
    d = Dispatch(
        kernel="mm_exact",
        dispatch_kind="threadgroups",
        grid=(1, 1, 1),
        threads_per_threadgroup=(32, 1, 1),
        source=src,
        compile_options={"languageVersion": "4.0"},
        buffers=[
            BufferBinding(0, A.nbytes, data=A.tobytes(), data_valid=True, buffer_id="b0"),
            BufferBinding(1, B.nbytes, data=B.tobytes(), data_valid=True, buffer_id="b1"),
            BufferBinding(2, C.nbytes, data=C.tobytes(), data_valid=True, buffer_id="b2"),
        ],
    )
    res = run_dispatch(ll, d)
    assert not res.unsupported, res.unsupported
    assert res.findings == [], res.findings
    acc = access_sets(d)
    assert acc.final["b2"][0].tobytes() == r_gpu.bufs[2].tobytes()


@pytest.mark.parametrize(
    "ta_n,tw_n,ta,tw",
    [
        ("u8", "u8", "uint8_t", "uint8_t"),
        ("i8", "u8", "int8_t", "uint8_t"),
    ],
)
def test_conv2d_newly_exact_int8_types_match_gpu_bit_for_bit(ta_n, tw_n, ta, tw):
    O, C, W, H, KW, KH = 8, 8, 4, 4, 3, 3
    src = f"""
#include <metal_stdlib>
#include <metal_tensor>
#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>
using namespace metal;
using namespace mpp::tensor_ops;
kernel void cv_exact(device {ta}* a [[buffer(0)]], device {tw}* w [[buffer(1)]], device int32_t* d [[buffer(2)]]) {{
  auto A = tensor<device {ta}, dextents<int32_t, 4>, tensor_inline>(a, dextents<int32_t, 4>({C}, {W}, {H}, 1));
  auto Wt = tensor<device {tw}, dextents<int32_t, 4>, tensor_inline>(w, dextents<int32_t, 4>({C}, {KW}, {KH}, {O}));
  auto D = tensor<device int32_t, dextents<int32_t, 4>, tensor_inline>(d, dextents<int32_t, 4>({O}, {W}, {H}, 1));
  constexpr auto desc = convolution2d_descriptor(int4({O}, {W}, {H}, 1), int4({C}, {W}, {H}, 1), int2({KW}, {KH}));
  convolution2d<desc, execution_simdgroups<1>> op;
  auto cT = op.template get_destination_cooperative_tensor<decltype(A), decltype(Wt), int32_t>();
  for (uint16_t i = 0; i < cT.get_capacity(); ++i) if (cT.is_valid_element(i)) cT[i] = 0;
  op.run(A, Wt, cT);
  cT.store(D);
}}
"""
    rng = np.random.default_rng(19)
    A = rng.integers(-64, 64, (1, H, W, C), dtype=np.int8) if ta_n == "i8" else rng.integers(0, 128, (1, H, W, C), dtype=np.uint8)
    Wt = rng.integers(0, 128, (O, KH, KW, C), dtype=np.uint8)
    D = np.zeros((1, H, W, O), dtype=np.int32)

    g = gpu()
    r_gpu = g.run(src, "cv_exact", (1,), (32,), [A, Wt, D], kind="threadgroups", std="4.0")
    assert r_gpu.ok, r_gpu.error

    ll = compile_metal(text=src, std="metal4.0")
    d = Dispatch(
        kernel="cv_exact",
        dispatch_kind="threadgroups",
        grid=(1, 1, 1),
        threads_per_threadgroup=(32, 1, 1),
        source=src,
        compile_options={"languageVersion": "4.0"},
        buffers=[
            BufferBinding(0, A.nbytes, data=A.tobytes(), data_valid=True, buffer_id="b0"),
            BufferBinding(1, Wt.nbytes, data=Wt.tobytes(), data_valid=True, buffer_id="b1"),
            BufferBinding(2, D.nbytes, data=D.tobytes(), data_valid=True, buffer_id="b2"),
        ],
    )
    res = run_dispatch(ll, d)
    assert not res.unsupported, res.unsupported
    assert res.findings == [], res.findings
    acc = access_sets(d)
    assert acc.final["b2"][0].tobytes() == r_gpu.bufs[2].tobytes()


def test_exact_matmul2d_u8_u8_i32_downstream_oob_is_definite_and_fixed_is_clean():
    """Verify exact (non-APPROX) taint on newly exact `u8 x u8 -> i32` produces DEFINITE OOB on bug and 0 on fix."""
    src = """
#include <metal_stdlib>
#include <metal_tensor>
#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>
using namespace metal;
using namespace mpp::tensor_ops;

kernel void mm_idx_bug(device uint8_t* a [[buffer(0)]], device uint8_t* b [[buffer(1)]],
                       device int32_t* c [[buffer(2)]], device uint* out [[buffer(3)]],
                       uint tid [[thread_index_in_threadgroup]]) {
  auto A = tensor<device uint8_t, dextents<int32_t, 2>, tensor_inline>(a, dextents<int32_t, 2>(16, 16));
  auto B = tensor<device uint8_t, dextents<int32_t, 2>, tensor_inline>(b, dextents<int32_t, 2>(16, 16));
  auto C = tensor<device int32_t, dextents<int32_t, 2>, tensor_inline>(c, dextents<int32_t, 2>(16, 16));
  constexpr auto desc = matmul2d_descriptor(16, 16, 16, false, false, false);
  matmul2d<desc, execution_simdgroups<1>> op;
  auto cT = op.template get_destination_cooperative_tensor<decltype(A), decltype(B), int32_t>();
  for (uint16_t i = 0; i < cT.get_capacity(); ++i) if (cT.is_valid_element(i)) cT[i] = 0;
  op.run(A, B, cT);
  cT.store(C);
  threadgroup_barrier(mem_flags::mem_device);
  if (tid == 0) {
    out[c[0]] = 1u;  // c[0] == 16 -> OOB write on 4-element `out`
  }
}

kernel void mm_idx_ok(device uint8_t* a [[buffer(0)]], device uint8_t* b [[buffer(1)]],
                      device int32_t* c [[buffer(2)]], device uint* out [[buffer(3)]],
                      uint tid [[thread_index_in_threadgroup]]) {
  auto A = tensor<device uint8_t, dextents<int32_t, 2>, tensor_inline>(a, dextents<int32_t, 2>(16, 16));
  auto B = tensor<device uint8_t, dextents<int32_t, 2>, tensor_inline>(b, dextents<int32_t, 2>(16, 16));
  auto C = tensor<device int32_t, dextents<int32_t, 2>, tensor_inline>(c, dextents<int32_t, 2>(16, 16));
  constexpr auto desc = matmul2d_descriptor(16, 16, 16, false, false, false);
  matmul2d<desc, execution_simdgroups<1>> op;
  auto cT = op.template get_destination_cooperative_tensor<decltype(A), decltype(B), int32_t>();
  for (uint16_t i = 0; i < cT.get_capacity(); ++i) if (cT.is_valid_element(i)) cT[i] = 0;
  op.run(A, B, cT);
  cT.store(C);
  threadgroup_barrier(mem_flags::mem_device);
  if (tid == 0 && c[0] < 4) {
    out[c[0]] = 1u;
  }
}
"""
    ll = compile_metal(text=src, std="metal4.0")
    A = np.ones((16, 16), dtype=np.uint8)
    B = np.ones((16, 16), dtype=np.uint8)
    C = np.zeros((16, 16), dtype=np.int32)
    out = np.zeros(4, dtype=np.uint32)

    def _d(name: str) -> Dispatch:
        return Dispatch(
            kernel=name,
            dispatch_kind="threadgroups",
            grid=(1, 1, 1),
            threads_per_threadgroup=(32, 1, 1),
            source=src,
            compile_options={"languageVersion": "4.0"},
            buffers=[
                BufferBinding(0, A.nbytes, data=A.tobytes(), data_valid=True, buffer_id="b0"),
                BufferBinding(1, B.nbytes, data=B.tobytes(), data_valid=True, buffer_id="b1"),
                BufferBinding(2, C.nbytes, data=C.tobytes(), data_valid=True, buffer_id="b2"),
                BufferBinding(3, out.nbytes, data=out.tobytes(), data_valid=True, buffer_id="b3"),
            ],
        )

    r_bug = run_dispatch(ll, _d("mm_idx_bug"))
    assert not r_bug.unsupported
    assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in r_bug.findings), r_bug.findings

    r_ok = run_dispatch(ll, _d("mm_idx_ok"))
    assert not r_ok.unsupported
    assert r_ok.findings == [], r_ok.findings
