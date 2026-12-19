"""Regression tests for fuzzer false positives found in triage (triage/*/NOTES.md) and for the
known-bug signature table (airlean/fuzz/triage.py KNOWN_BUGS). CPU only: each test feeds the
op's own check with a reference computed by the fuzzer and a hand-made "device" output that
reproduces what the GPU returned."""
import importlib.util
import json
import math
import os
import sys

import numpy as np
import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))

from airlean.fuzz import dtypes as D  # noqa: E402
from airlean.fuzz.core import Case, compute_refs  # noqa: E402
from airlean.fuzz import triage as T  # noqa: E402
from airlean.fuzz.ops import registry  # noqa: E402
from airlean.fuzz.runner import make_case  # noqa: E402
from airlean.fuzz.triage import (_remainder_formula_explains, candidate, known_bug,  # noqa: E402
                                   known_kernel_bug)

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
# the references of these torch ops are computed by torch on the CPU
needs_torch = pytest.mark.skipif(importlib.util.find_spec("torch") is None, reason="torch not installed")


def _check(lib, op, case, got):
    spec = registry()[(lib, op)]
    return spec.check([np.asarray(g) for g in got], compute_refs(spec, case), case)


# ----------------------------------------------------------------------------- 1. argmax/argmin FTZ

ARGMAX_COL = [-36608, -17.25, 9.18e-41, -4.156, -6144, -8.25e-05, 5.88e-39]   # triage case


def _argcase(op, col, dtype="bfloat16"):
    x = D.round_to(np.array(col, dtype=np.float64), dtype)
    return Case(op, "torch", dtype, {"x": x}, params={"axis": 0, "keepdims": False})


def test_argmax_flushed_subnormal_tie_is_not_a_finding():
    c = _argcase("argmax", ARGMAX_COL)
    # MPS flushes both subnormals to 0 and returns the first of them (index 2); CPU returns 6
    assert _check("torch", "argmax", c, [np.array(2)]) == []
    assert _check("torch", "argmax", c, [np.array(6)]) == []
    c2 = _argcase("argmin", [5.88e-39, 0, 1, 1, 3])
    assert _check("torch", "argmin", c2, [np.array(0)]) == []
    assert _check("torch", "argmin", c2, [np.array(1)]) == []


def test_argmax_real_errors_still_found():
    c = _argcase("argmax", ARGMAX_COL)
    ms = _check("torch", "argmax", c, [np.array(0)])          # not the maximum at all
    assert ms and ms[0].kind == "index"
    c2 = _argcase("argmax", [1.0, 3.0, 3.0, 2.0])
    ms = _check("torch", "argmax", c2, [np.array(2)])         # genuine tie, not the first occurrence
    assert ms and ms[0].kind == "tie"


# ----------------------------------------------------------------------------- 2. layer_norm / rms_norm, 0/0 rows

def _lncase(op, x, eps, w=None):
    ins = {"x": D.round_to(x, "float32")}
    p = {"eps": eps, "has_w": w is not None, "has_b": False}
    if w is not None:
        ins["w"] = D.round_to(w, "float32")
    return Case(op, "torch", "float32", ins, params=p)


def test_layer_norm_constant_row_eps0_is_loose():
    n = 4097
    x = np.stack([np.full(n, -299.6935), np.full(n, -300.1759)])
    w = np.linspace(0.5, 1.5, n)
    c = _lncase("layer_norm", x, 0.0, w)
    w32 = D.round_to(w, "float32").astype(np.float64)
    got = np.stack([np.full(n, np.nan), w32]).astype(np.float32)   # MPS 2.15: NaN row 0, +w row 1
    assert candidate(_check("torch", "layer_norm", c, [got])) is None
    got_inf = np.stack([np.full(n, np.inf), -np.full(n, np.inf)]).astype(np.float32)   # MPS 2.9.1
    assert candidate(_check("torch", "layer_norm", c, [got_inf])) is None


def test_layer_norm_well_posed_rows_stay_strict():
    n = 64
    x = np.full((1, n), 3.0)
    c = _lncase("layer_norm", x, 1e-5)                      # eps > 0: exact answer 0
    ms = _check("torch", "layer_norm", c, [np.full((1, n), np.nan, np.float32)])
    assert candidate(ms) is not None and candidate(ms).kind == "special"
    x2 = np.zeros((1, n))
    x2[0, 0] = np.inf                                       # inf row with eps = 0: NaN required
    c2 = _lncase("layer_norm", x2, 0.0)
    ms = _check("torch", "layer_norm", c2, [np.zeros((1, n), np.float32)])
    assert candidate(ms) is not None


def test_rms_norm_zero_row_eps0_is_loose():
    n = 33
    c = _lncase("rms_norm", np.zeros((2, n)), 0.0)
    got = np.full((2, n), np.nan, np.float32)
    got[1] = 0.0
    assert candidate(_check("torch", "rms_norm", c, [got])) is None
    # a constant non-zero row is well posed for rms_norm (and its MLX weight-view variant)
    w = Case("rms_norm_wview", "mlx", "float32", {"x": np.full((1, n), 3.0, np.float32)},
             params={"eps": 0.0, "has_w": False})
    assert candidate(_check("mlx", "rms_norm_wview", w, [np.ones((1, n), np.float32)])) is None
    assert candidate(_check("mlx", "rms_norm_wview", w, [np.full((1, n), np.nan, np.float32)])) is not None


# ----------------------------------------------------------------------------- 3. conv near overflow

def _conv_case():
    d = np.load(os.path.join(REPO, "tests/fixtures/inputs/conv2d-extremal-winograd-overflow.npz"))
    p = {"stride": [1, 1], "pad_lo": [1, 2], "pad_hi": [1, 2], "kdil": [1, 1], "idil": [1, 1], "groups": 1,
         "asym": False, "bias": True}
    return Case("conv2d", "torch", "float32", {"x": d["x"], "w": d["w"], "bias": d["b"]}, params=p)


def test_conv_extremal_products_make_whole_tensor_loose():
    c = _conv_case()
    spec = registry()[("torch", "conv2d")]
    variants = compute_refs(spec, c)
    ref = variants[0][1][0]
    got = np.where(np.abs(ref) < D.max_finite("float32"), ref, np.sign(ref) * np.inf).astype(np.float32)
    # MPS put NaN/inf at elements whose own sum|x*w| is only ~5e-4 * FLT_MAX (tile-mates)
    from airlean.fuzz.ops_linalg import _conv_cl
    A = _conv_cl(variants[0][0], c.params, c, absval=True)
    small = np.unravel_index(int(np.argmin(np.where(np.isfinite(ref), A, np.inf))), A.shape)
    got[small] = np.nan
    assert candidate(spec.check([got], variants, c)) is None


def test_conv_gen_bounds_products():
    for lib in ("torch", "mlx"):
        spec = registry()[(lib, "conv2d")]
        for seed in range(300):
            c = make_case(spec, seed, lib)
            if c.exact_ref:
                # intify replaces inputs with exact {-1, 0, 1} integers (no float overflow risk).
                continue
            x, w = c.logical("x").astype(np.float64), c.logical("w").astype(np.float64)
            K = int(np.prod(w.shape[1:]))
            lim = D.max_finite(c.dtype) * 2.0 ** -20
            # one rounding of w to the dtype is allowed on top of the bound
            assert np.max(np.abs(x)) * np.max(np.abs(w)) * K <= lim * (1 + 2 * D.u(c.dtype)), (lib, seed)


def test_conv_ordinary_errors_still_found():
    spec = registry()[("torch", "conv2d")]
    c = make_case(spec, 5, "torch")
    variants = compute_refs(spec, c)
    got = variants[0][1][0].astype(np.float32).copy()
    got.reshape(-1)[0] = np.nan
    assert candidate(spec.check([got], variants, c)) is not None


# ----------------------------------------------------------------------------- 4. stable sort: flushed or IEEE order; +-0 is one key

def _sortcase(x, dtype, descending=False, op="argsort"):
    return Case(op, "torch", dtype, {"x": D.round_to(np.asarray(x, np.float64), dtype)},
                params={"axis": -1, "descending": descending, "stable": True})


def test_stable_sort_accepts_cpu_and_flushed_order():
    x = np.array([1e-40, 0.0, -1e-40, 1.0, 5e-39, -0.0, 0.0, 2e-39])
    c = _sortcase(x, "float32")
    xs = D.round_to(x, "float32").astype(np.float64)
    ieee = np.argsort(xs + 0.0, kind="stable")          # CPU order (subnormals distinct)
    ftz = np.argsort(np.where(np.abs(xs) < D.min_normal("float32"), 0.0, xs), kind="stable")   # GPU flush
    assert not np.array_equal(ieee, ftz)
    assert _check("torch", "argsort", c, [ieee]) == []
    assert _check("torch", "argsort", c, [ftz]) == []
    # a mix that is neither (row 0 IEEE, row 1 flushed is fine per row; a broken row is not)
    bad = ieee.copy()
    bad[[0, 1]] = bad[[1, 0]]
    ms = _check("torch", "argsort", c, [bad])
    assert ms and ms[0].note == "stable sort order violated"
    # where the two accepted orders differ, the repro sample accepts either expected index
    assert any(isinstance(s[2], dict) and set(s[2]["any_of"]) == {int(ieee[s[0][0]]), int(ftz[s[0][0]])}
               for s in ms[0].sample)


def test_sort_violation_without_zeros_is_not_labelled():
    x = np.array([2.0, 1.0, 2.0, 1.0])
    c = _sortcase(x, "float32")
    m = candidate(_check("torch", "argsort", c, [np.array([3, 1, 0, 2])]))
    assert m is not None
    assert known_bug("torch", "argsort", c, m, "2.15.0") is None


# ----------------------------------------------------------------------------- 5. MLX logsumexp NaN + inf rows

def _lsecase(lib, rows):
    x = np.array(rows, np.float64)
    return Case("logsumexp", lib, "float32", {"x": x.astype(np.float32)}, params={"axis": 1, "keepdims": False})


def test_mlx_logsumexp_nan_with_inf_accepts_any_special():
    c = _lsecase("mlx", [[np.inf, np.nan], [np.nan, np.inf], [-np.inf, np.nan]])
    for got in ([np.inf, np.inf, -np.inf], [np.nan, np.nan, np.nan], [np.inf, np.nan, np.nan]):
        assert candidate(_check("mlx", "logsumexp", c, [np.array(got, np.float32)])) is None, got
    m = candidate(_check("mlx", "logsumexp", c, [np.array([np.inf, 1.0, np.nan], np.float32)]))
    assert m is not None and m.kind == "special" and m.where == [1]


def test_float16_logsumexp_whose_exp_sum_overflows_may_be_inf():
    # mx.logsumexp over several axes sums exp(x - max) in float16 (triage/mlx-logsumexp-f16-multiaxis):
    # 70000 terms near 1 overflow to inf, which the bounds' "any accumulator at least as wide as
    # the input" allows (CONFIRMED in an MLX main campaign: (16385, 17, 2, 1), axis None)
    for lib in ("mlx", "torch"):
        x = np.zeros((2, 35000), np.float16)
        c = Case("logsumexp", lib, "float16", {"x": x}, params={"axis": None, "keepdims": False})
        assert candidate(_check(lib, "logsumexp", c, [np.array(np.inf, np.float16)])) is None, lib
        # 30000 terms: (n - 1) u > 1, the proved bound gives nothing (KernelBounds.rescaled_bound)
        c = Case("logsumexp", lib, "float16", {"x": x[:, :15000]}, params={"axis": None, "keepdims": False})
        assert candidate(_check(lib, "logsumexp", c, [np.array(np.inf, np.float16)])) is None, lib
        c = Case("logsumexp", lib, "float16", {"x": x[:, :500]}, params={"axis": None, "keepdims": False})
        assert candidate(_check(lib, "logsumexp", c, [np.array(np.inf, np.float16)])) is not None, lib


def test_logsumexp_bound_of_a_long_bfloat16_row_does_not_raise():
    # 2.7 million terms: (1 + 8u)(1 + u) to the power of the 21000 rescalings overflows float64;
    # the bound is then inf (the row is loose), not an OverflowError (a CHECK BUG in a fuzz smoke)
    x = np.zeros((1, 2_700_000), np.float32)
    c = Case("logsumexp", "mlx", "bfloat16", {"x": x}, params={"axis": 1, "keepdims": False})
    assert candidate(_check("mlx", "logsumexp", c, [np.array([1.0], np.float32)])) is None


def test_scatter_add_with_tiny_terms_may_flush():
    # float32, m the smallest normal: in index order 1.75 m - m = 0.75 m is subnormal and a
    # flushing kernel makes it 0, then + 1.75 m - m again, 20 times: it returns 0 where the sum is
    # 15.75 m, beyond one flush (flush_slack) times MARGIN. Positions with a nonzero term below
    # FLUSH_SUM are loose, as tiny_terms makes them for sum; the other position stays strict.
    m = 2.0 ** -126
    v = np.array([-m] + [1.75 * m, -m] * 20 + [1.0], np.float32)
    i = np.array([0] * 41 + [1])
    c = Case("scatter_add", "torch", "float32", {"x": np.array([1.75 * m, 1.0], np.float32), "i": i,
                                                  "v": v}, params={"axis": 0})
    assert candidate(_check("torch", "scatter_add", c, [np.array([0.0, 2.0], np.float32)])) is None
    assert candidate(_check("torch", "scatter_add", c, [np.array([0.0, 2.5], np.float32)])) is not None


def test_mlx_logsumexp_nan_without_inf_stays_strict():
    c = _lsecase("mlx", [[np.nan, 1.0], [0.0, 0.0]])
    m = candidate(_check("mlx", "logsumexp", c, [np.array([np.inf, math.log(2)], np.float32)]))
    assert m is not None and m.kind == "special"


def test_torch_logsumexp_nan_with_inf_stays_strict():
    c = _lsecase("torch", [[np.inf, np.nan]])
    m = candidate(_check("torch", "logsumexp", c, [np.array([np.inf], np.float32)]))
    assert m is not None and m.kind == "special"


# ----------------------------------------------------------------------------- 6. known-bug signatures

def _scan_case(views, inclusive=False, shape=(2, 5000), dtype="int32", axis=1):
    base = np.arange(int(np.prod(shape)) * 2, dtype=np.int32).reshape(shape[0], shape[1] * 2) if views else \
        np.arange(int(np.prod(shape)), dtype=np.int32).reshape(shape)
    return Case("cumsum", "mlx", dtype, {"x": base}, views={"x": views} if views else {},
                params={"axis": axis, "keepdims": False, "reverse": False, "inclusive": inclusive})


def test_known_mlx_exclusive_scan_copy():
    sl = [("slice", [[None, None, None], [0, 9999, 2]])]
    c = _scan_case(sl)
    assert c.logical("x").shape == (2, 5000)
    assert known_bug("mlx", "cumsum", c, None, "0.32.5").id == "mlx#4966"
    assert known_bug("mlx", "cumsum", c, None, "0.32.4").id == "mlx#4966"
    assert known_bug("mlx", "cumsum", c, None, "0.33.0") is None          # fixed after 0.32.5
    assert known_bug("mlx", "cumsum", _scan_case(sl, inclusive=True), None, "0.32.5") is None
    assert known_bug("mlx", "cumsum", _scan_case(None), None, "0.32.5") is None   # contiguous
    # one contig pass (n <= 4 * 1024): no block boundary, no bug
    small = Case("cumsum", "mlx", "int32", {"x": np.zeros((2, 8000), np.int32)}, views={"x": sl},
                 params={"axis": 1, "keepdims": False, "reverse": False, "inclusive": False})
    small.views["x"] = [("slice", [[None, None, None], [0, 7999, 2]])]
    assert small.logical("x").shape == (2, 4000)
    assert known_bug("mlx", "cumsum", small, None, "0.32.5") is None
    # strided kernel: axis 0 of 34 rows taken with a step
    st = Case("cumsum", "mlx", "int32", {"x": np.zeros((68, 16), np.int32)},
              views={"x": [("slice", [[0, 67, 2], [None, None, None]])]},
              params={"axis": 0, "keepdims": False, "reverse": False, "inclusive": False})
    assert known_bug("mlx", "cumsum", st, None, "0.32.5").id == "mlx#4966"


def test_known_mlx_depthwise_conv1d_high_padding():
    p = {"stride": [1], "pad_lo": [0], "pad_hi": [2], "kdil": [1], "idil": [1], "groups": 4, "asym": True}
    c = Case("conv1d", "mlx", "float32", {"x": np.ones((2, 8, 4), np.float32), "w": np.ones((4, 3, 1), np.float32)},
             params=p)
    assert known_bug("mlx", "conv1d", c, None, "0.32.5").id == "mlx#4962"
    c.params = dict(p, pad_lo=[2])
    assert known_bug("mlx", "conv1d", c, None, "0.32.5") is None
    c.params = dict(p, groups=1)
    c.inputs["w"] = np.ones((4, 3, 4), np.float32)
    assert known_bug("mlx", "conv1d", c, None, "0.32.5") is None


def test_known_torch_remainder_formula():
    from airlean.fuzz.tolerance import Mismatch
    x, y = np.float32(1.2987e38), np.float32(88.7)
    q = np.floor(np.float32(x / y))
    old = float(np.float32(x - np.float32(y * q)))
    c = Case("remainder", "torch", "float32", {"x": np.array([x], np.float32), "y": np.array([y], np.float32)})
    m = Mismatch("value", where=[0], got=old, sample=[((0,), old, 0.576)])
    assert known_bug("torch", "remainder", c, m, "2.15.0").id == "pytorch#200266"
    assert known_bug("torch", "remainder", c, m, "2.16.0") is None
    m2 = Mismatch("value", where=[0], got=3.0, sample=[((0,), 3.0, 0.576)])
    assert known_bug("torch", "remainder", c, m2, "2.15.0") is None
    # infinite divisor: the formula gives NaN
    assert _remainder_formula_explains(np.float32(1.5), np.float32(np.inf), float("nan"), "float32")
    assert not _remainder_formula_explains(np.float32(1.5), np.float32(np.inf), 1.5, "float32")


def test_known_torch_scan_size1_dim():
    base = np.zeros((5, 1, 3), np.int32)                 # transposed: logical (3, 1, 5), dim 1 has stride 3
    c = Case("cummax", "torch", "int32", {"x": base}, views={"x": [("transpose", [2, 1, 0])]},
             params={"axis": 1, "keepdims": False})
    assert known_bug("torch", "cummax", c, None, "2.15.0").id == "pytorch#202600"
    c2 = Case("cummax", "torch", "int32", {"x": np.zeros((3, 1, 5), np.int32)}, params={"axis": 1, "keepdims": False})
    assert known_bug("torch", "cummax", c2, None, "2.15.0") is None


def test_known_kernel_level_n81():
    val = {"kind": "oob-read", "message": "GPU shader validation: invalid load at device offset 16",
           "address": "device offset 16; bound: buffer(0) 64B, buffer(1) 16B"}
    for k in ("nvfp4_qmm_t_float_gs_16_b_4_hgs_0_alN_1_batch_0_bm_32_bn_32",
              "nvfp4_qmm_n_float16_t_gs_16_b_4_hgs_0_alN_0_batch_0_bm_32_bn_32"):
        assert known_kernel_bug("mlx", "fp_quantized_matmul", dict(val, kernel=k))[0] == "N81"
        assert known_kernel_bug("mlx", "fp_quantized_matmul",
                                dict(val, kernel=k, address="buffer(0) 'w' (size 64) +64"))[0] == "N81"
        assert known_kernel_bug("mlx", "fp_quantized_matmul",
                                dict(val, kernel=k, address="buffer(3) 'y' (size 64) +64")) is None
    assert known_kernel_bug("mlx", "fp_quantized_matmul",
                            dict(val, kernel="nvfp4_qmm_t_float16_t_gs_16_b_4_hgs_0_alN_1_batch_0_bm_32_bn_32")) is None
    for k in ("nvfp4_gather_qmm_t_float_gs_16_b_4_hgs_0_alN_0_batch_0_bm_32_bn_32",
              "nvfp4_gather_qmm_n_bfloat16_t_gs_16_b_4_hgs_1_alN_0_batch_0_bm_32_bn_32",
              "nvfp4_gather_qmm_rhs_bfloat16_t_gs_16_b_4_hgs_0_t_0_align_N_n_align_K_t"):
        assert known_kernel_bug("mlx", "fp_gather_qmm", dict(val, kernel=k))[0] == "N81"
    assert known_kernel_bug("mlx", "fp_gather_qmm",
                            dict(val, kernel="nvfp4_gather_qmm_t_float16_t_gs_16_b_4_hgs_0_alN_0_batch_0_bm_32_bn_32")) is None


def _gqmm_case(op, T=8, E=2, kind="bcast"):
    x = np.zeros((T, 1, 32), np.float32)
    ri = np.sort(np.arange(T) % E).astype(np.uint32)
    if kind == "bcast":
        ri = ri.reshape(T, 1)
    p = {"sorted": kind != "general"}
    p.update({"kind": kind} if op == "gather_qmm" else {"bcast": kind == "bcast", "mode": "mxfp4"})
    return Case(op, "mlx", "float32", {"x": x, "wq": np.zeros((E, 16, 4), np.uint32),
                                       "li": np.arange(T, dtype=np.uint32), "ri": ri}, params=p)


def test_known_mlx_gather_qmm_sorted_broadcast_x():
    from airlean.fuzz.tolerance import Mismatch
    m = Mismatch("value", where=[1, 0, 0, 0])
    for op in ("gather_qmm", "fp_gather_qmm"):
        assert known_bug("mlx", op, _gqmm_case(op), m, "0.32.5").id == "N80"
        assert known_bug("mlx", op, _gqmm_case(op, kind="sorted"), m, "0.32.5") is None   # x not broadcast
        assert known_bug("mlx", op, _gqmm_case(op, kind="general"), m, "0.32.5") is None
        assert known_bug("mlx", op, _gqmm_case(op, T=4, E=8), m, "0.32.5") is None   # B / E < 4: not the sorted path
        assert known_bug("mlx", op, _gqmm_case(op, T=4, E=1), m, "0.32.5").id == "N80"   # B = 16
        # the layout relation of the metamorphic oracle stores x as a slice of a bigger array
        c = _gqmm_case(op)
        c.inputs["x"] = np.zeros((8, 3, 32), np.float32)
        c.views = {"x": [("slice", [[None, None, None], [1, 2, 2], [None, None, None]])],
                   "ri": [("transpose", [1, 0])]}
        c.inputs["ri"] = np.ascontiguousarray(c.inputs["ri"].T)
        assert c.logical("x").shape == (8, 1, 32) and c.logical("ri").shape == (8, 1)
        assert known_bug("mlx", op, c, m, "0.32.5").id == "N80"


def test_known_mlx_nvfp4_qmm_t_last_column_nan(monkeypatch):
    from airlean.fuzz.tolerance import Mismatch
    monkeypatch.setattr(T, "_mlx_qmv_batch_limit", lambda K, N: 33)     # a GPU whose qmv covers 32 rows

    def case(K=80, M=40, mode="nvfp4", dtype="float32", transpose=True):
        return Case("fp_quantized_matmul", "mlx", dtype, {"x": np.zeros((M, K), np.float32),
                                                         "wq": np.zeros((96, K // 8), np.uint32)},
                    params={"mode": mode, "transpose": transpose})

    nan = float("nan")
    last = Mismatch("special", where=[3, 95], got=nan, exp=1.0, sample=[((3, 95), nan, 1.0), ((7, 95), nan, 2.0)])
    assert known_bug("mlx", "fp_quantized_matmul", case(), last, "0.32.5").id == "N81"
    other = Mismatch("special", where=[3, 95], got=nan, exp=1.0, sample=[((3, 95), nan, 1.0), ((3, 4), nan, 2.0)])
    assert known_bug("mlx", "fp_quantized_matmul", case(), other, "0.32.5") is None   # NaN outside the last column
    assert known_bug("mlx", "fp_quantized_matmul", case(), Mismatch("special", where=[3, 95], got=float("inf")),
                     "0.32.5") is None
    for kw in (dict(K=64), dict(M=16), dict(mode="mxfp4"), dict(dtype="float16"), dict(dtype="bfloat16"),
               dict(transpose=False)):
        assert known_bug("mlx", "fp_quantized_matmul", case(**kw), last, "0.32.5") is None, kw
    # the shapes are the logical ones: wq stored with one more row (the row of the NaN scale), x
    # stored as every other row of a bigger array
    viewed = case()
    viewed.inputs.update(x=np.zeros((80, 80), np.float32), wq=np.zeros((97, 10), np.uint32))
    viewed.views = {"x": [("slice", [[None, None, 2], [None, None, None]])],
                    "wq": [("slice", [[None, 96, None], [None, None, None]])]}
    assert known_bug("mlx", "fp_quantized_matmul", viewed, last, "0.32.5").id == "N81"


def test_known_mlx_nvfp4_gather_qmm_t_last_column_nan(monkeypatch):
    from airlean.fuzz.tolerance import Mismatch

    # the same loader runs gather_qmm's qmm path: x with 13 or more rows per matrix (measured on
    # 0.32.5 and main b38ebf4: 12 rows stay on the vector path, finite)
    def case(K=16, M=16, transpose=True, dtype="float32"):
        return Case("fp_gather_qmm", "mlx", dtype, {"x": np.zeros((2, M, K), np.float32),
                                                        "wq": np.zeros((2, 128, K // 8), np.uint32)},
                    params={"mode": "nvfp4", "transpose": transpose, "sorted": False, "bcast": False})

    nan = float("nan")
    last = Mismatch("special", where=[0, 0, 127], got=nan, exp=0.0, sample=[((0, 0, 127), nan, 0.0)])
    monkeypatch.setattr(T, "_mlx_qmv_batch_limit", lambda K, N: 13)     # M4 Pro
    assert known_bug("mlx", "fp_gather_qmm", case(), last, "0.32.5").id == "N81"
    # gather_qmm runs QuantizedBlockLoader for bfloat16 too (quantized_matmul: Fp4HalfLoader)
    assert known_bug("mlx", "fp_gather_qmm", case(dtype="bfloat16"), last, "0.32.5").id == "N81"
    for kw in (dict(K=32), dict(M=12), dict(transpose=False), dict(dtype="float16")):
        assert known_bug("mlx", "fp_gather_qmm", case(**kw), last, "0.32.5") is None, kw
    # fp_quantized_matmul with 15 rows (1, 3, 5, K): qmm on M4 Pro, maybe qmv elsewhere
    q = Case("fp_quantized_matmul", "mlx", "float32", {"x": np.zeros((1, 3, 5, 80), np.float32),
                                                       "wq": np.zeros((128, 10), np.uint32)},
             params={"mode": "nvfp4", "transpose": True})
    assert known_bug("mlx", "fp_quantized_matmul", q, last, "0.32.5").id == "N81"
    monkeypatch.setattr(T, "_mlx_qmv_batch_limit", lambda K, N: 33)     # another GPU
    assert known_bug("mlx", "fp_quantized_matmul", q, last, "0.32.5") is None
    assert known_bug("mlx", "fp_gather_qmm", case(), last, "0.32.5") is None


def test_known_mlx_nvfp4_gather_qmm_rhs_last_column_nan(monkeypatch):
    """Sorted indices with one row per matrix, B >= 16 and B / E >= 4 take gather_qmm_rhs, whose
    loader is column-blind in every dtype (triage/mlx-fp-gather-qmm-loader-column-oob)."""
    from airlean.fuzz.tolerance import Mismatch

    def case(T=16, E=4, K=16, dtype="float16", sort=True):
        return Case("fp_gather_qmm", "mlx", dtype, {"x": np.zeros((T, 1, K), np.float32),
                                                        "wq": np.zeros((E, 128, K // 8), np.uint32),
                                                        "li": np.arange(T, dtype=np.uint32),
                                                        "ri": np.sort(np.arange(T) % E).astype(np.uint32)},
                    params={"mode": "nvfp4", "transpose": True, "sorted": sort, "bcast": False})

    nan = float("nan")
    last = Mismatch("special", where=[0, 0, 127], got=nan, exp=0.0, sample=[((5, 0, 127), nan, 0.0)])
    monkeypatch.setattr(T, "_mlx_qmv_batch_limit", lambda K, N: 13)
    for dt in ("float32", "float16", "bfloat16"):
        assert known_bug("mlx", "fp_gather_qmm", case(dtype=dt), last, "0.32.5").id == "N81", dt
    # K aligned, B < 16, B / E < 4, unsorted (one row: the vector path)
    for kw in (dict(K=32), dict(T=8, E=2), dict(E=8), dict(sort=False)):
        assert known_bug("mlx", "fp_gather_qmm", case(**kw), last, "0.32.5") is None, kw
    other = Mismatch("special", where=[0, 0, 127], got=nan, exp=0.0, sample=[((5, 0, 3), nan, 0.0)])
    assert known_bug("mlx", "fp_gather_qmm", case(), other, "0.32.5") is None


def test_mlx_qmv_batch_limit_without_mlx_is_the_bound_for_every_gpu(monkeypatch):
    monkeypatch.setitem(sys.modules, "mlx.core", None)
    assert T._mlx_qmv_batch_limit(80, 96) == 33


def test_summary_lists_known_separately(tmp_path):
    from airlean.fuzz.summary import write_summary
    recs = [{"id": "a", "tier": "confirmed", "lib": "mlx", "op": "cumsum", "dtype": "int32", "known": "mlx#4966",
             "upstream": "ml-explore/mlx#4966", "mismatch": {"kind": "exact"}},
            {"id": "b", "tier": "confirmed", "lib": "mlx", "op": "exp", "dtype": "float32", "mismatch": {"kind": "value"}}]
    with open(tmp_path / "findings_t.jsonl", "w") as f:
        for r in recs:
            f.write(json.dumps(r) + "\n")
    text = open(write_summary(str(tmp_path), "_t", "mlx")).read()
    assert "## CONFIRMED (1 new)" in text and "| known: mlx#4966 | a |" in text


# ----------------------------------------------------------------------------- boundary sweep, torch 2.15 (2026-12-13)

def _cx(op, a, b):
    return Case(op, "torch", "float32", {"a": np.array(a, np.float32), "b": np.array(b, np.float32)},
                params={"axis": -1})


@needs_torch
def test_complex_branch_cut_either_zero_sign_is_accepted():
    # MPS atan(-0 + 1.56j) returns the +0 side of the branch cut (+pi/2), C99 the -0 side (-pi/2)
    c = _cx("c_atan", [-0.0, 0.5], [1.5603783, 0.2])
    got = np.array([1.5707964 + 0.75964904j, np.arctan(0.5 + 0.2j)], np.complex64)
    assert candidate(_check("torch", "c_atan", c, [got])) is None
    got[1] = np.arctan(0.5 + 0.2j) * 1.01                       # a real error is still found
    assert candidate(_check("torch", "c_atan", c, [got])) is not None
    # atan(-0 - 1.532e-4j): the CPU's complex64 atan is off by 1.2e-4 relative, MPS by 2.7e-4
    c2 = _cx("c_atan", [-0.0], [-0.00015320242])
    assert candidate(_check("torch", "c_atan", c2, [np.array([-0.00015316047938540578j], np.complex64)])) is None
    assert candidate(_check("torch", "c_atan", c2, [np.array([-0.00014j], np.complex64)])) is not None
    # MPS 2.15 atan(+0 - 3.73j) = -pi/2 - 0.2749j: the -0 side for a +0 input
    c3 = _cx("c_atan", [0.0, 1.0], [-3.7293904, 0.0])
    got3 = np.array([-1.5707964 - 0.27485895j, np.arctan(1.0 + 0j)], np.complex64)
    assert candidate(_check("torch", "c_atan", c3, [got3])) is None
    got3[0] = -1.5707964 + 0.27485895j                          # neither side of the cut
    assert candidate(_check("torch", "c_atan", c3, [got3])) is not None
    # small z: Im atan z off by 6e-8 absolute (MPS 2.15; the CPU formula errs by up to 1.6e-7)
    c4 = _cx("c_atan", [0.00013613596], [-4.7092326e-06])
    assert candidate(_check("torch", "c_atan", c4, [np.array([0.00013613594637718052 - 4.768348844663706e-06j],
                                                             np.complex64)])) is None
    assert candidate(_check("torch", "c_atan", c4, [np.array([0.000136136 - 8e-06j], np.complex64)])) is not None


@needs_torch
def test_complex_acosh_negative_real_part_is_still_found():
    # MPS 2.15 acosh(-3 - 0j) = -1.763 + pi j: Re < 0 is no side of the branch cut
    c = _cx("c_acosh", [-3.0], [-0.0])
    ms = _check("torch", "c_acosh", c, [np.array([-1.7627481 + 3.1415927j], np.complex64)])
    assert candidate(ms) is not None
    assert known_bug("torch", "c_acosh", c, candidate(ms), "2.15.0").id == "pytorch#200902"
    assert known_bug("torch", "c_acosh", c, candidate(ms), "2.17.0") is None


@needs_torch
def test_gammainc_small_a_bound():
    # MPS 2.15: gammainc(0.001, 0.1) = 0.99822527 (float64 0.99817801; lgamma(0.001) off by 4.7e-5)
    c = Case("gammainc", "torch", "float32", {"x": np.array([0.001], np.float32), "y": np.array([0.1], np.float32)})
    assert candidate(_check("torch", "gammainc", c, [np.array([0.99822527], np.float32)])) is None
    assert candidate(_check("torch", "gammainc", c, [np.array([0.98], np.float32)])) is not None


def test_known_torch215_boundary_sweep_labels():
    from airlean.fuzz.tolerance import Mismatch
    m = Mismatch("value", ratio=100.0, where=[0], got=8067480.0, exp=4907552.0, sample=[((0,), 8067480.0, 4907552.0)])
    dg = Case("digamma", "torch", "float32", {"x": np.array([-2.0376756e-07], np.float32)})
    assert known_bug("torch", "digamma", dg, m, "2.15.0").id == "pytorch#200952-digamma"
    assert known_bug("torch", "digamma", Case("digamma", "torch", "float32", {"x": np.array([3.0], np.float32)}),
                     m, "2.15.0") is None
    e = Mismatch("exact", where=[0, 0], got=1.0, exp=float("nan"))
    ir = Case("index_reduce_", "torch", "float16", {"x": np.ones((2, 1), np.float16), "i": np.array([0]),
                                                    "v": np.array([[np.nan]], np.float16)}, params={"dim": 0})
    assert known_bug("torch", "index_reduce_", ir, e, "2.15.0").id == "pytorch#201148"
    s = Mismatch("value", ratio=50.0, where=[0], sample=[((0,), [1.5256422, 0.0], [1.5256422, -0.00025046])])
    assert known_bug("torch", "c_sqrt", _cx("c_sqrt", [2.327584], [-0.0007642302]), s, "2.15.0").id == "pytorch#200736"
    x = Mismatch("value", ratio=50.0, where=[0], sample=[((0,), [0.0, -0.00044253864], [-9.792e-08, -0.00044253866])])
    assert known_bug("torch", "c_expm1", _cx("c_expm1", [-0.0], [-0.00044253867]), x, "2.15.0").id == \
        "pytorch#200952-expm1"


def test_known_pool_neginf_window_label():
    from airlean.fuzz.tolerance import Mismatch
    x = np.zeros((1, 4, 33), np.float32)
    x[0, 1, 32] = -np.inf
    c = Case("max_pool1d", "torch", "float32", {"x": x}, params={"k": [1], "st": [1]})
    m = Mismatch("exact", ratio=np.inf, where=[0, 1, 32], got=0.0, exp=-np.inf, sample=[((0, 1, 32), 0.0, -np.inf)])
    assert known_bug("torch", "max_pool1d", c, m, "2.15.0").id == "pytorch#200789"
    assert known_bug("torch", "max_pool1d", c, m, "2.17.0") is None
    m2 = Mismatch("exact", ratio=np.inf, where=[0, 1, 32], got=1.0, exp=-np.inf, sample=[((0, 1, 32), 1.0, -np.inf)])
    assert known_bug("torch", "max_pool1d", c, m2, "2.15.0") is None


# ----------------------------------------------------------------------------- op-table review fixes

@needs_torch
def test_uint_count_nonzero_int64_fallback_is_not_wrapped():
    # the CPU has no uint16 count_nonzero over all elements: the int64 fallback's count is int64,
    # not a uint16 sum (70000 used to become 70000 mod 2^16 = 4464)
    c = Case("u_count_nonzero", "torch", "uint16", {"x": np.ones(70000, np.uint16)}, params={"dim": None, "kd": False})
    assert _check("torch", "u_count_nonzero", c, [np.int64(70000)]) == []
    assert _check("torch", "u_count_nonzero", c, [np.int64(4464)])


def test_mlx_int32_median_rounds_through_float32():
    # MLX averages the two middle int32 values in float32: f32(-2147483000) + f32(2147483001) = 0
    c = Case("median", "mlx", "int32", {"x": np.array([[-2147483000, 2147483001]], np.int32)},
             params={"axis": -1, "keepdims": False})
    assert _check("mlx", "median", c, [np.array([0.0], np.float32)]) == []
    assert _check("mlx", "median", c, [np.array([0.5], np.float32)]) == []
    assert _check("mlx", "median", c, [np.array([1024.0], np.float32)])


def test_addmm_beta_zero_ignores_c():
    a, b = np.ones((1, 3), np.float32), np.ones((3, 1), np.float32)
    for lib in ("torch", "mlx"):
        c = Case("addmm", lib, "float32", {"a": a, "b": b, "c": np.array([[np.nan]], np.float32)},
                 params={"alpha": 1.0, "beta": 0.0})
        assert _check(lib, "addmm", c, [np.array([[3.0]], np.float32)]) == [], lib
        assert _check(lib, "addmm", c, [np.array([[4.0]], np.float32)]), lib
    # torch documents that beta = 0 ignores c; MLX documents alpha * (a @ b) + beta * c, and its
    # GEMM kernels (64 x 64 here) compute 0 * NaN = NaN while its gemv kernels and the CPU skip c
    c = Case("addmm", "torch", "float32", {"a": a, "b": b, "c": np.array([[np.nan]], np.float32)},
             params={"alpha": 1.0, "beta": 0.0})
    assert _check("torch", "addmm", c, [np.array([[np.nan]], np.float32)])
    a, b = np.ones((2, 3), np.float32), np.ones((3, 2), np.float32)
    cm = np.array([[np.nan, 1.0], [-np.inf, 1.0]], np.float32)
    c = Case("addmm", "mlx", "float32", {"a": a, "b": b, "c": cm}, params={"alpha": 1.0, "beta": 0.0})
    assert _check("mlx", "addmm", c, [np.array([[np.nan, 3.0], [np.nan, 3.0]], np.float32)]) == []
    assert _check("mlx", "addmm", c, [np.array([[4.0, 3.0], [3.0, 3.0]], np.float32)])
    assert _check("mlx", "addmm", c, [np.array([[3.0, np.nan], [3.0, 3.0]], np.float32)])


def test_mlx_reverse_logcumsumexp_bound_covers_the_suffix():
    from airlean.fuzz.ops_reduce import lcse_bound
    x = np.array([0.0, 1000.0])
    fwd = Case("logcumsumexp", "mlx", "float32", {"x": x}, params={"axis": 0, "reverse": False, "inclusive": True})
    rev = Case("logcumsumexp", "mlx", "float32", {"x": x}, params={"axis": 0, "reverse": True, "inclusive": True})
    r = np.zeros(2)
    u = 2.0 ** -24
    assert lcse_bound({"x": x}, r, fwd, 0)[0] == 18 * u      # element 0 combines x[0] only
    assert lcse_bound({"x": x}, r, rev, 0)[0] == 18 * u + 2 * u * 1000   # x[0] and x[1]


def test_topk_duplicate_indices_are_found():
    c = Case("topk", "torch", "float32", {"x": np.array([5.0, 5.0, 1.0], np.float32)},
             params={"axis": 0, "k": 2, "largest": True})
    vals = np.array([5.0, 5.0], np.float32)
    assert _check("torch", "topk", c, [vals, np.array([1, 0])]) == []
    ms = _check("torch", "topk", c, [vals, np.array([0, 0])])
    assert ms and ms[0].kind == "index"


def test_scatter_add_loose_mask_is_the_overflow_threshold():
    # 100 float16 updates of 10 into one cell: |sum| = 1000, far below the float16 overflow
    # threshold, so the cell is checked (the loose test used (cnt + 2) times the sum)
    c = Case("index_add", "torch", "float16", {"x": np.zeros(4, np.float16), "i": np.zeros(100, np.int64),
                                                "v": np.full(100, 10.0, np.float16)}, dtypes={"i": "int64"}, params={"axis": 0})
    assert _check("torch", "index_add", c, [np.array([1000.0, 0, 0, 0], np.float16)]) == []
    assert _check("torch", "index_add", c, [np.array([-1000.0, 0, 0, 0], np.float16)])


def test_norm_inf_is_never_loose():
    x = np.array([[60000.0, -61000.0, 3.0]], np.float16)
    c = Case("norm", "torch", "float16", {"x": x}, params={"axis": -1, "keepdims": False, "ord": float("inf")})
    assert _check("torch", "norm", c, [np.array([61000.0], np.float16)]) == []
    assert _check("torch", "norm", c, [np.array([60000.0], np.float16)])


@needs_torch
def test_prelu_grad_dx_bound_is_per_element():
    # dx = w g for x < 0 is one product: a dx that ignores the slope must be found even when
    # dw (a sum over N * H * W terms) has a wide bound
    rng = np.random.default_rng(0)
    shape = (3, 2, 33, 33)
    x = D.round_to(-rng.uniform(0.5, 2, shape), "float16")
    g = D.round_to(rng.standard_normal(shape), "float16")
    w = np.array([0.25, 0.25], np.float16)
    c = Case("grad_prelu", "torch", "float16", {"x": x, "w": w, "g": g})
    spec = registry()[("torch", "grad_prelu")]
    dx, dw = compute_refs(spec, c)[0][1]
    assert _check("torch", "grad_prelu", c, [D.round_to(dx, "float16"), D.round_to(dw, "float16")]) == []
    assert _check("torch", "grad_prelu", c, [g, D.round_to(dw, "float16")])


def test_searchsorted_batched_rows_differ():
    # identical rows could not show a kernel that searches the wrong row
    spec = registry()[("torch", "searchsorted_batched")]
    for seed in range(5):
        c = make_case(spec, seed, "torch")
        s = c.inputs["s"]
        assert not np.array_equal(s[0], s[1]) or s.shape[-1] == 0
        refs = compute_refs(spec, c)[0][1]
        row0 = np.broadcast_to(refs[0][:1], refs[0].shape)
        if not np.array_equal(row0, refs[0]):
            assert _check("torch", "searchsorted_batched", c, [row0])


def test_index_add_integer_case_is_checked_exactly():
    # float_check with an ulp bound stopped the check with KeyError on integer dtypes
    x = np.arange(12, dtype=np.int16).reshape(3, 4)
    c = Case("index_add_", "torch", "int16", {"x": x, "i": np.array([2, 0]), "v": np.ones((2, 4), np.int16)},
             dtypes={"i": "int64"}, params={"dim": 0})
    ref = compute_refs(registry()[("torch", "index_add_")], c)[0][1][0]
    assert _check("torch", "index_add_", c, [ref]) == []
    assert _check("torch", "index_add_", c, [x])


def test_empty_tensor_reductions_over_a_nonempty_axis_are_checked():
    # x of shape (0, 5) reduced over axis 1 has an empty result (every library returns one);
    # only MLX's argmax / argmin refuse zero-size inputs as a whole
    x = np.zeros((0, 5), np.float32)
    for lib, op, out in (("torch", "max", np.float32), ("mlx", "min", np.float32), ("torch", "argmax", np.int64)):
        c = Case(op, lib, "float32", {"x": x}, params={"axis": 1, "keepdims": False})
        assert _check(lib, op, c, [np.zeros(0, out)]) == [], (lib, op)
    for lib, op, ax in (("mlx", "argmax", 1), ("torch", "max", 0), ("torch", "argmin", 0)):
        c = Case(op, lib, "float32", {"x": x}, params={"axis": ax, "keepdims": False})
        with pytest.raises(ValueError):
            compute_refs(registry()[(lib, op)], c)


def test_shape_checked_ops_get_accepted_shapes():
    pytest.importorskip("torch")
    # avg_pool3d needs each spatial size >= the kernel without the padding, lp_pool2d has no
    # padding, group_norm / instance_norm need more than one value per normalised group,
    # interpolate a non-empty output, scatter_reduce indices in range: the reference and the
    # GPU refuse (or do not define) such cases, so a generator that makes them wastes the case
    for lib, op, seeds in (("torch", "avg_pool3d", 80), ("torch", "lp_pool2d", 80), ("torch", "group_norm", 80),
                           ("torch", "instance_norm", 80), ("torch", "interpolate", 30),
                           ("torch", "scatter_reduce", (193, 200, 208, 229)), ("mlx", "scatter_reduce", (23, 112))):
        spec = registry()[(lib, op)]
        for seed in range(seeds) if isinstance(seeds, int) else seeds:
            compute_refs(spec, make_case(spec, seed, lib))


def test_scatter_reduce_int64_reference_exact():
    # the reduction must not start from a float identity (np.minimum(inf, int) is a float64):
    # int64 values above 2^53 kept exact, or a correct GPU value is reported
    big = (1 << 62) + 1
    x = np.array([big + 6, 3], np.int64)
    v = np.array([big + 2, big + 4], np.int64)
    i = np.array([0, 0], np.int64)
    for red, want in (("amin", big + 2), ("amax", big + 6)):
        c = Case("scatter_reduce", "torch", "int64", {"x": x, "i": i, "v": v}, dtypes={"i": "int64"},
                 params={"axis": 0, "reduce": red, "include_self": True})
        got = compute_refs(registry()[("torch", "scatter_reduce")], c)[0][1][0]
        assert int(got[0]) == want and int(got[1]) == 3
        c = Case("scatter_reduce", "mlx", "int64", {"x": x, "i": i, "v": v}, dtypes={"i": "int64"},
                 params={"axis": 0, "reduce": red, "include_self": True})
        assert int(compute_refs(registry()[("mlx", "scatter_reduce")], c)[0][1][0][0]) == want


def test_uint_references_without_a_cpu_kernel():
    pytest.importorskip("torch")
    # torch 2.9.1's CPU has no uint32 / uint64 gather / scatter / maximum / minimum: the
    # reference runs on int64 copies (values only move or add mod 2^64) or in NumPy, exact for
    # values above 2^63 too
    x = np.array([[1, (1 << 64) - 1], [1 << 63, 5]], np.uint64)
    i = np.array([[1, 0], [0, 0]], np.int64)
    c = Case("u_gather", "torch", "uint64", {"x": x, "i": i}, dtypes={"i": "int64"}, params={"dim": 0})
    want = np.array([[1 << 63, (1 << 64) - 1], [1, (1 << 64) - 1]], np.uint64)
    assert np.array_equal(compute_refs(registry()[("torch", "u_gather")], c)[0][1][0], want)
    c = Case("u_scatter_add", "torch", "uint64", {"x": x, "i": i, "s": x}, dtypes={"i": "int64"}, params={"dim": 0})
    want = np.array([[1 + (1 << 63), 2 * ((1 << 64) - 1) + 5], [(1 << 63) + 1, 5]], dtype=object)
    got = compute_refs(registry()[("torch", "u_scatter_add")], c)[0][1][0]
    assert np.array_equal(got, (want % (1 << 64)).astype(np.uint64))
    y = np.array([[0, 1 << 63], [(1 << 63) + 1, 4]], np.uint64)
    c = Case("u_maximum", "torch", "uint64", {"x": x, "y": y}, params={"s": None})
    assert np.array_equal(compute_refs(registry()[("torch", "u_maximum")], c)[0][1][0], np.maximum(x, y))
    c = Case("u_minimum", "torch", "uint64", {"x": x, "y": y}, params={"s": None})
    assert np.array_equal(compute_refs(registry()[("torch", "u_minimum")], c)[0][1][0], np.minimum(x, y))


@pytest.mark.skipif(importlib.util.find_spec("mlx") is None, reason="mlx not installed")
def test_fp_pack_quantizes_an_odd_word_count():
    # MLX's CPU nvfp4 quantize raises unless rows * K % 32 == 0
    # (triage/mlx-nvfp4-cpu-quantize-odd-word-count); those are the K % 32 == 16 tails of N81
    from airlean.fuzz import gen as G
    from airlean.fuzz.ops_mlx_extra import _fp_pack
    w, wq, sc = _fp_pack(G.Ctx(np.random.default_rng(0), "mlx"), (3, 48), "float32", "nvfp4")
    assert w.shape == (3, 48) and wq.shape == (3, 6) and sc.shape == (3, 3)
    _, wq2, sc2 = _fp_pack(G.Ctx(np.random.default_rng(0), "mlx"), (2, 1, 48), "float32", "nvfp4")
    assert wq2.shape == (2, 1, 6) and sc2.shape == (2, 1, 3)
@needs_torch
def test_cpu_backend_alternative_is_never_from_an_earlier_case():
    # torch 2.17 nightly fp16 cross_entropy, label_smoothing 0.1, reduction 'sum': the unscaled
    # smoothing sum (72000) overflows in float16 on MPS and on the CPU, so inf is the library's
    # answer and the CPU backend in the input dtype accepts it. A 'none' case of the same op
    # left its CPU output cached in the check, and the next case compared against that one
    # (SUSPECT "not deterministic 1/3" in a campaign)
    x = np.full((300, 5), -30.0, np.float16)
    x[:, 0] = 30.0
    t = np.zeros(300, np.int64)
    p = {"red": "none", "has_w": False, "has_pw": False, "ign": -100, "prob": False, "ls": 0.1}
    c0 = Case("cross_entropy", "torch", "float16", {"x": x, "t": t}, dtypes={"t": "int64"}, params=p)
    c1 = Case("cross_entropy", "torch", "float16", {"x": x, "t": t}, dtypes={"t": "int64"}, params=dict(p, red="sum"))
    ref0 = compute_refs(registry()[("torch", "cross_entropy")], c0)[0][1][0]
    assert _check("torch", "cross_entropy", c0, [ref0.astype(np.float16)]) == []
    assert _check("torch", "cross_entropy", c1, [np.array(np.inf, np.float16)]) == []


@pytest.mark.skipif(importlib.util.find_spec("mlx") is None, reason="mlx not installed")
def test_nvfp4_weights_with_an_odd_group_count_are_generated():
    # MLX's CPU nvfp4 quantize packs 32 values at a time and raises for an odd number of
    # 16-value groups, e.g. (33, 80) (ml-explore/mlx#4385, closed unmerged): 3% of the
    # fp_quantized_matmul / fp_gather_qmm cases were lost as generator errors
    from airlean.fuzz import gen as G
    from airlean.fuzz.ops_mlx_extra import _fp_pack, fp_decode
    for shape in ((33, 80), (1, 16), (3, 33, 16)):
        w, wq, sc = _fp_pack(G.Ctx(np.random.default_rng(0), "mlx"), shape, "float32", "nvfp4")
        assert wq.shape == shape[:-1] + (shape[-1] // 8,) and sc.shape == shape[:-1] + (shape[-1] // 16,)
        assert np.isfinite(fp_decode(wq, sc, "nvfp4")).all()
    for op, seed in (("fp_quantized_matmul", 36), ("fp_gather_qmm", 72)):
        make_case(registry()[("mlx", op)], seed, "mlx")


@needs_torch
def test_bfloat16_result_of_an_integer_primary_op_is_rounded_to_bfloat16():
    # torch.where(m, x_int64, y_bf16) is bfloat16. x = -1742893010435332018 is -193.49999 bf16
    # ulps (2^53): MPS returns -193 (correct), the CPU -194 (rounds through float32 to -193.5,
    # then to even). The reference was rounded to float32 (-193.5) because the case's primary
    # dtype is int64, so the right answer was an exact mismatch (torch nightly campaign)
    u = 2.0 ** 53
    x = np.array([-1742893010435332018, 5], np.int64)
    c = Case("where_promote", "torch", "int64", {"x": x, "m": np.array([True, False]),
                                                 "y": np.array([1.0, 3.0], np.float32)},
             dtypes={"m": "bool", "y": "bfloat16"})
    assert _check("torch", "where_promote", c, [np.array([-193 * u, 3.0], np.float32)]) == []
    assert _check("torch", "where_promote", c, [np.array([-192 * u, 3.0], np.float32)])
    # CONFIRMED in the campaign: y = 7223773882167527414 is 200.500002 ulps (2^55), MPS 201
    c = Case("where_promote", "torch", "bfloat16", {"x": np.array([1.0], np.float32), "m": np.array([False]),
                                                    "y": np.array([7223773882167527414], np.int64)},
             dtypes={"m": "bool", "y": "int64"})
    assert _check("torch", "where_promote", c, [np.array([201 * 2.0 ** 55], np.float32)]) == []


def test_layer_norm_eps0_row_whose_squares_underflow_may_be_inf():
    # SUSPECT of the 2026-12-14 torch smoke: bfloat16, eps = 0, a row of values near 1e-27 (the
    # squares underflow, the computed variance is 0, the result +-inf). No proved bound there
    # (g >= 1, ops_nn._ln_parts), so the row is loose; an ordinary row stays strict.
    x = D.round_to(np.array([[8.77e-28, -1.26e-35, -3.36e-27, -2.59e-27, 4.64e-32],
                             [1.0, 2.0, 3.0, 4.0, 5.5]]), "bfloat16")
    c = Case("layer_norm", "torch", "bfloat16", {"x": x, "b": np.zeros(5)},
             params={"eps": 0.0, "has_w": False, "has_b": True})
    ref = compute_refs(registry()[("torch", "layer_norm")], c)[0][1][0]
    g = D.round_to(ref, "bfloat16").astype(np.float64)
    g[0] = [np.inf, np.inf, -np.inf, -np.inf, np.inf]
    assert candidate(_check("torch", "layer_norm", c, [g])) is None
    g[1, 0] = np.inf
    assert candidate(_check("torch", "layer_norm", c, [g])) is not None
