"""Metal 4 matmul2d (MetalPerformancePrimitives), interpreter against the GPU, bit for bit
(tests/sem_ref/tensorops.py, docs/apple-gpu.md 7). Each kernel runs one matmul2d over sliced
device tensors whose extents can be smaller than the operation (edge elements read as 0 and are
not stored), with a cooperative destination over 1-8 SIMD-groups, and dumps the destination's
element coordinates and values; the cooperative-input kernel fills left and right cooperative
tensors element by element through their coordinates."""
from __future__ import annotations

import zlib

import numpy as np
import pytest
from air_ref.parse import load_kernel
from conftest import require_gpu_result
from sem_ref import run_dispatch

from airlean.air.compile import compile_metal, std_supported
from airlean.dispatch import BufferBinding, Dispatch

pytestmark = [pytest.mark.gpu, pytest.mark.toolchain]

runner = pytest.importorskip("airlean.gpu.runner")

SRC = r"""
#include <metal_stdlib>
#include <metal_tensor>
#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>
using namespace metal;
using namespace mpp::tensor_ops;
using ext2 = dextents<int32_t, 2>;
#define DYN static_cast<int>(dynamic_extent)

// p: extents of A before the slice, B, C (innermost first), then A's slice offsets
template <typename TL, typename TR, typename TD, int M, int N, int K, bool TA, bool TB, int NSG,
          bool ACC>
void mm(device TL* a, device TR* b, device TD* c, device const int* p, device int* o,
        device TD* e, uint tid) {
  auto A = tensor<device TL, ext2, tensor_inline>(a, ext2(p[0], p[1])).slice(p[6], p[7]);
  auto B = tensor<device TR, ext2, tensor_inline>(b, ext2(p[2], p[3]));
  auto C = tensor<device TD, ext2, tensor_inline>(c, ext2(p[4], p[5]));
  constexpr auto desc = matmul2d_descriptor(M, N, K, TA, TB, false,
      ACC ? matmul2d_descriptor::mode::multiply_accumulate : matmul2d_descriptor::mode::multiply);
  matmul2d<desc, execution_simdgroups<NSG>> op;
  auto cT = op.template get_destination_cooperative_tensor<decltype(A), decltype(B), TD>();
  if (ACC) cT.load(C);
  op.run(A, B, cT);
  cT.store(C);
  uint n = cT.get_capacity();
  for (uint16_t i = 0; i < n; ++i) {
    auto x = cT.get_multidimensional_index(i);
    o[(tid * n + i) * 2] = x[0]; o[(tid * n + i) * 2 + 1] = x[1];
    e[tid * n + i] = cT[i];
  }
}

// cooperative left and right inputs (one SIMD-group), filled through their coordinates
template <typename TL, typename TR, typename TD, int M, int N, int K, bool TA, bool TB>
void coop(device TL* a, device TR* b, device TD* c, device const int* p, device int* o,
          device TD* e, uint tid) {
  auto A = tensor<device TL, ext2, tensor_inline>(a, TA ? ext2(M, K) : ext2(K, M));
  auto B = tensor<device TR, ext2, tensor_inline>(b, TB ? ext2(K, N) : ext2(N, K));
  auto C = tensor<device TD, ext2, tensor_inline>(c, ext2(N, M));
  constexpr auto desc = matmul2d_descriptor(M, N, K, TA, TB, false,
                                            matmul2d_descriptor::mode::multiply_accumulate);
  matmul2d<desc, execution_simdgroups<1>> op;
  auto lT = op.template get_left_input_cooperative_tensor<TL, TR, TD>();
  auto rT = op.template get_right_input_cooperative_tensor<TL, TR, TD>();
  auto cT = op.template get_destination_cooperative_tensor<decltype(lT), decltype(rT), TD>();
  for (uint16_t i = 0; i < lT.get_capacity(); ++i)
    if (lT.is_valid_element(i)) { auto x = lT.get_multidimensional_index(i); lT[i] = A[x[0], x[1]]; }
  for (uint16_t i = 0; i < rT.get_capacity(); ++i)
    if (rT.is_valid_element(i)) { auto x = rT.get_multidimensional_index(i); rT[i] = B[x[0], x[1]]; }
  cT.load(C);
  op.run(lT, rT, cT);
  cT.store(C);
  uint n = cT.get_capacity();
  for (uint16_t i = 0; i < n; ++i) {
    auto x = cT.get_multidimensional_index(i);
    o[(tid * n + i) * 2] = x[0]; o[(tid * n + i) * 2 + 1] = x[1];
    e[tid * n + i] = cT[i];
  }
}

#define ARGS(TL, TR, TD) (device TL* a [[buffer(0)]], device TR* b [[buffer(1)]], \
  device TD* c [[buffer(2)]], device const int* p [[buffer(3)]], device int* o [[buffer(4)]], \
  device TD* e [[buffer(5)]], uint tid [[thread_index_in_threadgroup]])
#define MM(NAME, TL, TR, TD, ...) kernel void NAME ARGS(TL, TR, TD) \
  { mm<TL, TR, TD, __VA_ARGS__>(a, b, c, p, o, e, tid); }
#define COOP(NAME, TL, TR, TD, ...) kernel void NAME ARGS(TL, TR, TD) \
  { coop<TL, TR, TD, __VA_ARGS__>(a, b, c, p, o, e, tid); }
MM(mm_f32_sg2, float, float, float, 32, 64, 16, false, false, 2, true)
MM(mm_f16_dyn_sg4, half, half, float, 64, 64, DYN, false, false, 4, true)
MM(mm_bf16_tb, bfloat, bfloat, bfloat, 16, 32, 32, false, true, 1, false)
MM(mm_f16_ta_sg2, half, half, half, 64, 32, 16, true, false, 2, true)
MM(mm_mixed, float, half, float, 16, 16, 16, false, false, 1, true)
MM(mm_f32_sg8, float, float, float, 64, 256, 16, false, false, 8, false)
MM(mm_i8_sg4, int8_t, int8_t, int, 64, 64, 32, false, false, 4, true)
COOP(coop_f16, half, half, float, 16, 32, 16, false, false)
COOP(coop_bf16_t, bfloat, bfloat, float, 16, 32, 16, true, true)
"""

NP = {"float": np.float32, "half": np.float16, "bfloat": np.uint16, "int8_t": np.int8,
      "int": np.int32}
# name: (left, right, destination types, M, N, K, transpose A, transpose B, SIMD-groups)
CASES = {
    "mm_f32_sg2": ("float", "float", "float", 32, 64, 16, False, False, 2),
    "mm_f16_dyn_sg4": ("half", "half", "float", 64, 64, 24, False, False, 4),
    "mm_bf16_tb": ("bfloat", "bfloat", "bfloat", 16, 32, 32, False, True, 1),
    "mm_f16_ta_sg2": ("half", "half", "half", 64, 32, 16, True, False, 2),
    "mm_mixed": ("float", "half", "float", 16, 16, 16, False, False, 1),
    "mm_f32_sg8": ("float", "float", "float", 64, 256, 16, False, False, 8),
    "mm_i8_sg4": ("int8_t", "int8_t", "int", 64, 64, 32, False, False, 4),
    "coop_f16": ("half", "half", "float", 16, 32, 16, False, False, 1),
    "coop_bf16_t": ("bfloat", "bfloat", "float", 16, 32, 16, True, True, 1),
}


@pytest.fixture(scope="module")
def ll():
    if not std_supported("metal4.0"):
        pytest.skip("Metal 4.0 toolchain required")
    return str(compile_metal(text=SRC, std="metal4.0"))


def _values(rng, t, n, special=False):
    if t in ("int8_t", "int"):
        return rng.integers(-128, 128, n).astype(NP[t])
    x = (rng.standard_normal(n) * 3).astype(np.float32)
    if special:
        x[rng.integers(0, n, n // 8)] = rng.choice(
            np.array([np.nan, np.inf, -np.inf, 1e-40, -1e-40, 1.5e-38, 3e38, 0.0, -0.0],
                     np.float32), n // 8)
    if t == "bfloat":
        return (x.view(np.uint32) >> 16).astype(np.uint16)
    with np.errstate(over="ignore"):
        return x.astype(NP[t])


def _buffers(name, edge, special, seed):
    tl, tr, td, m, n, k, ta, tb, nsg = CASES[name]
    rng = np.random.default_rng(seed)
    cut = (3, 5) if edge else (0, 0)          # the tensors are this much smaller than M, N, K
    ka, ma = k - cut[0], m - cut[1]
    a_ext = [ma + 1, ka + 2] if ta else [ka + 1, ma + 2]       # sliced by (1, 2) below
    b_ext = [k - cut[0], n - cut[1]] if tb else [n - cut[1], k - cut[0]]
    c_ext = [n - cut[0], m - cut[1]]
    if name.startswith("coop"):
        a_ext, b_ext, c_ext = ([m, k] if ta else [k, m]), ([k, n] if tb else [n, k]), [n, m]
    p = np.array(a_ext + b_ext + c_ext + [1, 2], np.int32)
    nt = 32 * nsg
    cap = m * n // nt
    return nt, [_values(rng, tl, a_ext[0] * a_ext[1], special),
                _values(rng, tr, b_ext[0] * b_ext[1], special),
                _values(rng, td, m * n, special), p, np.zeros(nt * cap * 2, np.int32),
                np.zeros(nt * cap, NP[td])]


def _run_both(ll, kernel, arrays, nt):
    bufs = [BufferBinding(index=i, length=a.nbytes, data=a.tobytes(), data_valid=True)
            for i, a in enumerate(arrays)]
    d = Dispatch(kernel=kernel, dispatch_kind="threads", grid=(nt, 1, 1),
                 threads_per_threadgroup=(nt, 1, 1), buffers=bufs)
    g = runner.run_on_gpu(d, code=ll, isolate=False)
    require_gpu_result(g)
    r = run_dispatch(load_kernel(ll, kernel), d)
    assert r.unsupported is None, r.unsupported
    assert [f for f in r.findings if f.tier != "SUSPECT"] == []
    return r, g


@pytest.mark.parametrize("name,edge", [(n, e) for n in CASES for e in (False, True)
                                       if not (e and n.startswith("coop"))])
def test_matmul2d_bit_exact(ll, name, edge):
    nt, arrays = _buffers(name, edge, special=False, seed=zlib.crc32(f"{name}{edge}".encode()) & 0xFFFF)
    r, g = _run_both(ll, name, arrays, nt)
    for i in (2, 4, 5):                  # C, coordinates, destination elements
        assert r.buffers_out[i] == g.buffers_out[i], f"buffer {i}"
    assert np.any(np.frombuffer(g.buffers_out[5], np.uint8))


def test_matmul2d_tiny_steps_flush_on_the_exact_value(ll):
    """Products near 2^-152 added to C = +-2^-126: a step whose exact value is below 2^-126
    gives a zero, also where it rounds to 2^-126 (tensorops.fma32z)."""
    nt, arrays = _buffers("mm_f32_sg2", False, special=False, seed=11)
    rng = np.random.default_rng(11)
    for i, e in ((0, -76), (1, -76), (2, -126)):
        x = arrays[i]
        x[:] = rng.choice([-1, 1], x.size) * (rng.uniform(1, 2, x.size) if e != -126 else 1) * 2.0 ** e
    r, g = _run_both(ll, "mm_f32_sg2", arrays, nt)
    assert r.buffers_out[5] == g.buffers_out[5]
    assert np.any(np.frombuffer(g.buffers_out[5], np.float32) == 0)


@pytest.mark.parametrize("name", ["mm_f32_sg2", "mm_mixed", "mm_bf16_tb"])
def test_matmul2d_specials_bit_exact(ll, name):
    """NaN, infinities, fp32 denormals (flushed) and overflow."""
    nt, arrays = _buffers(name, False, special=True, seed=7)
    r, g = _run_both(ll, name, arrays, nt)
    assert r.buffers_out[2] == g.buffers_out[2]
    assert r.buffers_out[5] == g.buffers_out[5]
