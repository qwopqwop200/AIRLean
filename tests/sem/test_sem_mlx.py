"""sem_ref on representative MLX kernels (compiled AIR from the MLX corpus), with
dispatches built like MLX's host code (binary.cpp, normalization.cpp)."""
from __future__ import annotations

import numpy as np
import pytest
from air_ref.parse import load_kernel
from sem_ref import run_dispatch

from airlean.dispatch import BufferBinding, BytesBinding, Dispatch
from airlean.paths import mlx_air_dir

LL = str(mlx_air_dir("head")) + "/"
pytestmark = pytest.mark.corpus(LL)

rng = np.random.default_rng(3)


def bb(i, arr):
    b = np.ascontiguousarray(arr).tobytes()
    return BufferBinding(i, len(b), data=b, data_valid=True)


def layer_norm_case(rows, axis, offset_rows=0):
    m = load_kernel(LL + "layer_norm.ll", "layer_normfloat32")
    x = rng.standard_normal((rows, axis)).astype(np.float32)
    w = rng.standard_normal(axis).astype(np.float32)
    b = rng.standard_normal(axis).astype(np.float32)
    # normalization.cpp: n_reads=8, threadgroup = 32 * ceil(ceil(axis/8)/32),
    # dispatch_threads(n_rows * tg), eps/axis/w_stride/b_stride via setBytes(4..7)
    tg = 32 * ((((axis + 7) // 8) + 31) // 32)
    d = Dispatch(kernel="layer_normfloat32", dispatch_kind="threads", grid=(rows * tg, 1, 1),
                 threads_per_threadgroup=(tg, 1, 1),
                 buffers=[bb(0, x), bb(1, w), bb(2, b), bb(3, np.zeros_like(x))],
                 bytes_args=[BytesBinding(4, np.float32(1e-5).tobytes()),
                             BytesBinding(5, np.uint32(axis).tobytes()),
                             BytesBinding(6, np.uint32(1).tobytes()),
                             BytesBinding(7, np.uint32(1).tobytes())])
    x64 = x.astype(np.float64)
    mu = x64.mean(1, keepdims=True)
    var = ((x64 - mu) ** 2).mean(1, keepdims=True)
    ref = ((x64 - mu) / np.sqrt(var + 1e-5) * w + b).reshape(-1)
    return m, d, ref


@pytest.mark.parametrize("rows,axis", [(3, 100), (2, 1000), (2, 4096), (4, 8), (1, 6656)])
def test_layer_norm(rows, axis):
    m, d, ref = layer_norm_case(rows, axis)
    r = run_dispatch(m, d)
    assert r.unsupported is None
    assert r.findings == [], [(f.kind, f.tier, f.message) for f in r.findings]
    out = np.frombuffer(r.buffers_out[3], np.float32)
    assert np.allclose(out, ref, rtol=1e-5, atol=2e-6)


def test_layer_norm_wrong_threadgroup_is_found():
    # host bug: threadgroup too small for the row (each thread reads only 8 elements and the
    # kernel assumes tg*8 >= axis) -> not a memory-safety bug, the output is just wrong; but a
    # too-large axis_size (host passes the wrong size) reads past the row -> OOB
    m, d, ref = layer_norm_case(2, 100)
    d.bytes_args[1] = BytesBinding(5, np.uint32(200).tobytes())
    r = run_dispatch(m, d)
    assert {f.kind for f in r.findings if f.tier == "definite"} == {"oob-read", "oob-write"}


@pytest.mark.parametrize("n,tg", [(1000, 256), (4096, 1024), (1, 32)])
def test_vv_add(n, tg):
    m = load_kernel(LL + "binary.ll", "vv_Addfloat32")
    a = rng.standard_normal(n).astype(np.float32)
    b = rng.standard_normal(n).astype(np.float32)
    # binary.cpp: contiguous 'vv' kernel, dispatch_threads(n) with tg = min(n, max) threads
    d = Dispatch(kernel="vv_Addfloat32", dispatch_kind="threads", grid=(n, 1, 1),
                 threads_per_threadgroup=(min(n, tg), 1, 1),
                 buffers=[bb(0, a), bb(1, b), bb(2, np.zeros(n, np.float32))],
                 bytes_args=[BytesBinding(3, np.uint32(n).tobytes())])
    r = run_dispatch(m, d)
    assert r.unsupported is None and r.findings == []
    assert np.array_equal(np.frombuffer(r.buffers_out[2], np.float32), a + b)


def test_vv_add_aliasing_in_place():
    # out aliases a (donated buffer): same MTLBuffer bound twice -> no race (each thread
    # reads and writes its own element)
    m = load_kernel(LL + "binary.ll", "vv_Addfloat32")
    n = 512
    a = rng.standard_normal(n).astype(np.float32)
    b = rng.standard_normal(n).astype(np.float32)
    ba = bb(0, a)
    ba.buffer_id = "A"
    bo = BufferBinding(2, 4 * n, buffer_id="A", data=a.tobytes(), data_valid=True)
    d = Dispatch(kernel="vv_Addfloat32", dispatch_kind="threads", grid=(n, 1, 1),
                 threads_per_threadgroup=(256, 1, 1), buffers=[ba, bb(1, b), bo],
                 bytes_args=[BytesBinding(3, np.uint32(n).tobytes())])
    r = run_dispatch(m, d)
    assert r.findings == []
    assert np.array_equal(np.frombuffer(r.buffers_out[2], np.float32), a + b)
    assert np.array_equal(np.frombuffer(r.buffers_out[0], np.float32), a + b)


def test_vv_add_overlapping_alias_race():
    # out = a shifted by one element: thread i writes a[i+1] which thread i+1 reads (a
    # different threadgroup at the boundary) -> race
    m = load_kernel(LL + "binary.ll", "vv_Addfloat32")
    n = 512
    a = rng.standard_normal(n + 1).astype(np.float32)
    b = rng.standard_normal(n).astype(np.float32)
    ba = BufferBinding(0, 4 * n, buffer_id="A", data=a[:n].tobytes(), data_valid=True)
    bo = BufferBinding(2, 4 * n, offset=4, buffer_id="A", data=a[1:].tobytes(), data_valid=True)
    d = Dispatch(kernel="vv_Addfloat32", dispatch_kind="threads", grid=(n, 1, 1),
                 threads_per_threadgroup=(256, 1, 1), buffers=[ba, bb(1, b), bo],
                 bytes_args=[BytesBinding(3, np.uint32(n).tobytes())])
    r = run_dispatch(m, d)
    assert {f.kind for f in r.findings if f.tier == "definite"} == {"race"}


GEMM = "steel_gemm_fused_nn_float32_float32_bm32_bn32_bk16_wm2_wn2"


def gemm_case(M, N, K, swz=0):
    import struct
    m = load_kernel(LL + "steel__gemm__kernels__steel_gemm_fused.ll", GEMM)
    bm, bn, bk = 32, 32, 16
    A = rng.standard_normal((M, K)).astype(np.float32)
    B = rng.standard_normal((K, N)).astype(np.float32)
    tn, tm = (N + bn - 1) // bn, (M + bm - 1) // bm
    # matmul.cpp steel_matmul_regular: GEMMParams via setBytes(4), grid (tn<<swz, tm>>swz, 1),
    # threads (32, wn, wm), function constants has_batch/use_out_source/do_axpby/align_*
    params = struct.pack("<8i3q3i", M, N, K, K, N, N, tn, tm, M * K, K * N, M * N, swz,
                         K // bk, 1) + bytes(4)
    tile = 1 << swz
    fc = {"10": {"type": "bool", "value": False}, "100": {"type": "bool", "value": False},
          "110": {"type": "bool", "value": False},
          "200": {"type": "bool", "value": M % bm == 0},
          "201": {"type": "bool", "value": N % bn == 0},
          "202": {"type": "bool", "value": K % bk == 0}}
    d = Dispatch(kernel=GEMM, dispatch_kind="threadgroups",
                 grid=(tn * tile, (tm + tile - 1) // tile, 1), threads_per_threadgroup=(32, 2, 2),
                 function_constants=fc, buffers=[bb(0, A), bb(1, B), bb(3, np.zeros((M, N), np.float32))],
                 bytes_args=[BytesBinding(4, params)])
    return m, d, A.astype(np.float64) @ B.astype(np.float64)


@pytest.mark.parametrize("M,N,K,swz", [(64, 64, 32, 0), (50, 40, 37, 0)])
def test_steel_gemm(M, N, K, swz):
    m, d, ref = gemm_case(M, N, K, swz)
    r = run_dispatch(m, d)
    assert r.unsupported is None
    # only SUSPECT findings allowed (pointer excursions of masked edge tiles)
    assert [f for f in r.findings if f.tier == "definite"] == []
    out = np.frombuffer(r.buffers_out[3], np.float32).reshape(M, N)
    assert np.allclose(out, ref, rtol=1e-4, atol=1e-4)
