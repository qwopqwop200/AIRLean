"""Differential tests: sem_ref buffers_out vs the real GPU (airlean.gpu.runner).

Integer results must match exactly; float results of arithmetic / conversions exactly;
math functions (an accuracy model in the interpreter) and SIMD reductions (unspecified order)
within 4 ulp (of the result, or of the output scale for cancellation-prone outputs).
"""
from __future__ import annotations

import numpy as np
import pytest
from conftest import require_gpu_result

from air_ref.parse import load_kernel
from sem_ref import run_dispatch
from test_sem_kernels import buf, dispatch, ll_path, u32

runner = pytest.importorskip("airlean.gpu.runner")

pytestmark = [pytest.mark.gpu, pytest.mark.toolchain]

from airlean.paths import mlx_air_dir
MLX_LL = str(mlx_air_dir("head")) + "/"


@pytest.fixture(scope="module")
def gpu():
    d = dispatch("div_zero_ok", (32,), (32,), buffers=[buf(0, np.arange(32, dtype=np.int32)),
                                                      buf(1, np.zeros(32, np.int32))])
    d.bytes_args = []
    from airlean.dispatch import BytesBinding
    d.bytes_args = [BytesBinding(2, np.int32(3).tobytes())]
    g = runner.run_on_gpu(d, code=ll_path(), isolate=False)
    require_gpu_result(g)
    return lambda d, code=None: runner.run_on_gpu(d, code=code or ll_path(), isolate=False)


def both(gpu, k, d, code=None, module_src="sem_cases.metal"):
    r = run_dispatch(load_kernel(ll_path(module_src), k), d, tg_sample="all") if code is None else None
    if r is not None:
        assert r.unsupported is None, r.unsupported
    g = gpu(d, code)
    assert g.status == "ok", g.error
    return r, g


def ulps(a, b):
    it = {2: np.int16, 4: np.int32}[a.itemsize]
    ai = a.view(it).astype(np.int64)
    bi = b.view(it).astype(np.int64)
    # map sign-magnitude to a monotone integer line
    ai = np.where(ai < 0, -(ai & (2 ** (8 * a.itemsize - 1) - 1)), ai)
    bi = np.where(bi < 0, -(bi & (2 ** (8 * a.itemsize - 1) - 1)), bi)
    d = np.abs(ai - bi)
    d[np.isnan(a) & np.isnan(b)] = 0
    return d


rng = np.random.default_rng(7)


def test_conversions_exact(gpu):
    n = 256
    special = np.array([np.nan, np.inf, -np.inf, 3e9, -3e9, 1e20, -1e20, 255.9, 256.5, -128.7,
                        -129.5, 127.9, 0.5, -0.5, -0.0, 65504, 65520, 1e-8, 1.1754942e-38,
                        3.0e-39, -2.9e-39, 1.00390625, 1.005859375], np.float32)
    x = np.concatenate([special, (rng.standard_normal(n - len(special)) * 300).astype(np.float32)])
    outs = {1: np.int32, 2: np.uint32, 3: np.int8, 4: np.uint8, 5: np.float16, 6: np.uint16,
            7: np.uint8, 8: np.float32}
    d = dispatch("conversions", (n,), (64,),
                 buffers=[buf(0, x)] + [buf(i, np.zeros(n, t)) for i, t in outs.items()])
    r, g = both(gpu, "conversions", d)
    assert r.findings == []
    for i, t in outs.items():
        a = np.frombuffer(r.buffers_out[i], t)
        b = np.frombuffer(g.buffers_out[i], t)
        same = (a == b) | (np.isnan(a) & np.isnan(b)) if np.issubdtype(t, np.floating) else a == b
        assert same.all(), (i, np.nonzero(~same)[0][:8], a[~same][:8], b[~same][:8])


def test_int_mix_exact(gpu):
    a = rng.integers(-5000, 5000, 256).astype(np.int32)
    d = dispatch("int_mix", (256,), (64,), buffers=[buf(0, a), buf(1, np.zeros(256, np.int32))])
    r, g = both(gpu, "int_mix", d)
    assert r.findings == []
    assert r.buffers_out[1] == g.buffers_out[1]


def test_float_ops(gpu):
    f = (rng.standard_normal(256) * 2).astype(np.float32)
    d = dispatch("float_ops", (256,), (64,), buffers=[buf(0, f), buf(1, np.zeros(256 * 12, np.float32))])
    r, g = both(gpu, "float_ops", d)
    assert r.findings == []
    a = np.frombuffer(r.buffers_out[1], np.float32).reshape(256, 12)
    b = np.frombuffer(g.buffers_out[1], np.float32).reshape(256, 12)
    # 0 fma, 1-2 division, 3 sqrt, 4 fmuladd, 5 dot: bit-exact
    assert (ulps(a[:, :6], b[:, :6]) == 0).all()
    # 7 exp, 8 log, 9 rsqrt, 10 sin, 11 pow: accuracy model
    assert ulps(a[:, 7:], b[:, 7:]).max() <= 4
    # 6 simd_prefix_inclusive_sum: unspecified association order
    assert np.allclose(a[:, 6], b[:, 6], rtol=1e-5, atol=1e-5)


def test_float_mix_half(gpu):
    f = (rng.standard_normal(256)).astype(np.float32)
    d = dispatch("float_mix", (256,), (64,), buffers=[buf(0, f), buf(1, np.zeros(256, np.float32)),
                                                       buf(2, np.zeros(256, np.float16)),
                                                       buf(3, np.zeros(256, np.int32))])
    r, g = both(gpu, "float_mix", d)
    assert r.buffers_out[2] == g.buffers_out[2]          # half arithmetic exact
    assert r.buffers_out[3] == g.buffers_out[3]          # conversions exact


@pytest.mark.parametrize("n,tg", [(1000, 256), (37, 96), (4096, 1024)])
def test_reduce_sum(gpu, n, tg):
    a = rng.standard_normal(n).astype(np.float32)
    ntg = (n + tg - 1) // tg
    d = dispatch("reduce_sum", (ntg,), (tg,), kind="threadgroups",
                 buffers=[buf(0, a), buf(1, np.zeros(ntg, np.float32))], bytes_args=[u32(2, n)])
    r, g = both(gpu, "reduce_sum", d)
    a1 = np.frombuffer(r.buffers_out[1], np.float32)
    b1 = np.frombuffer(g.buffers_out[1], np.float32)
    scale = np.abs(a).max() * tg
    assert np.abs(a1 - b1).max() <= 4 * np.spacing(np.float32(scale))


def test_softmax(gpu):
    x = (rng.standard_normal((3, 100)) * 3).astype(np.float32)
    d = dispatch("softmax_row", (3,), (64,), kind="threadgroups",
                 buffers=[buf(0, x), buf(1, np.zeros_like(x))], bytes_args=[u32(2, 100)])
    r, g = both(gpu, "softmax_row", d)
    assert ulps(np.frombuffer(r.buffers_out[1], np.float32),
                np.frombuffer(g.buffers_out[1], np.float32)).max() <= 4


@pytest.mark.parametrize("k", ["sgmm_frag", "sgmm_load", "sgmm_origin"])
def test_simdgroup_matrix_exact(gpu, k):
    A = rng.standard_normal((8, 16)).astype(np.float32)
    B = rng.standard_normal((10, 16)).astype(np.float32)
    d = dispatch(k, (32,), (32,), buffers=[buf(0, A), buf(1, B), buf(2, np.zeros(128, np.float32))])
    r, g = both(gpu, k, d)
    assert r.findings == []
    assert r.buffers_out[2] == g.buffers_out[2]



@pytest.mark.parametrize("ox,oy,epr", [(-2, -1, 8), (-2, -1, -8), (3, -2, -16), (5, 0, 4)])
def test_simdgroup_matrix_signed_origin_exact(gpu, ox, oy, epr):
    """Negative origins and strides, and an extent (elements_per_row 4) narrower than the
    block: the interpreter's copy equals the GPU's (docs/apple-gpu.md 4.17). With 4 elements
    per row the rows overlap: lanes store the same value to one address (a benign race)."""
    from test_sem_kernels import sgmm_neg_origin
    r, g = both(gpu, "sgmm_neg_origin", sgmm_neg_origin(ox, oy, epr))
    assert [f for f in r.findings if f.kind != "race" or "benign" not in f.message] == []
    assert r.buffers_out[1] == g.buffers_out[1]


def test_histogram_atomics(gpu):
    n = 300
    a = rng.integers(0, 1000, n).astype(np.uint32)
    d = dispatch("histogram", (n,), (64,), buffers=[buf(0, a), buf(1, np.zeros(16, np.uint32))],
                 bytes_args=[u32(2, n)])
    r, g = both(gpu, "histogram", d)
    assert r.buffers_out[1] == g.buffers_out[1]


@pytest.mark.corpus(MLX_LL + "layer_norm.ll")
@pytest.mark.parametrize("rows,axis", [(3, 100), (2, 1000)])
def test_mlx_layer_norm_vs_gpu(gpu, rows, axis):
    from test_sem_mlx import layer_norm_case
    m, d, ref = layer_norm_case(rows, axis)
    from sem_ref import run_dispatch
    r = run_dispatch(m, d)
    assert r.findings == [] and r.unsupported is None
    g = gpu(d, MLX_LL + "layer_norm.ll")
    assert g.status == "ok", g.error
    a = np.frombuffer(r.buffers_out[3], np.float32)
    b = np.frombuffer(g.buffers_out[3], np.float32)
    # simd_sum order and rsqrt accuracy differ; cancellation in w*x+b -> scale-relative ulps
    assert np.abs(a - b).max() <= 4 * np.spacing(np.float32(np.abs(ref).max()))


@pytest.mark.corpus(MLX_LL + "steel__gemm__kernels__steel_gemm_fused.ll")
def test_mlx_steel_gemm_bit_exact(gpu):
    from test_sem_mlx import gemm_case
    from sem_ref import run_dispatch
    m, d, ref = gemm_case(50, 40, 37)
    r = run_dispatch(m, d)
    g = gpu(d, MLX_LL + "steel__gemm__kernels__steel_gemm_fused.ll")
    assert g.status == "ok", g.error
    assert r.buffers_out[3] == g.buffers_out[3]
