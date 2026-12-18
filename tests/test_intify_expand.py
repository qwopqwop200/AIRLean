"""Tests for expanded `intify` exact designs (conv, float scatter/index-add, power-of-2 mean; #58 / C13)."""
from __future__ import annotations

import numpy as np
import pytest

from airlean.fuzz import dtypes as D
from airlean.fuzz import metamorphic as M
from airlean.fuzz import ops, runner
from airlean.fuzz.opbase import Case

_NEW_INTIFY_OPS = {
    ("mlx", "conv1d"),
    ("mlx", "conv2d"),
    ("mlx", "conv_general3d"),
    ("mlx", "conv_transpose1d"),
    ("mlx", "conv_transpose2d"),
    ("mlx", "conv_transpose3d"),
    ("torch", "conv1d"),
    ("torch", "conv2d"),
    ("torch", "conv_transpose1d"),
    ("torch", "conv_transpose2d"),
    ("torch", "conv_transpose3d"),
    ("mlx", "at_add"),
    ("torch", "scatter_add"),
    ("torch", "index_add"),
    ("torch", "index_add_"),
    ("torch", "index_put_acc"),
    ("mlx", "mean"),
    ("torch", "mean"),
    ("torch", "avg_pool1d"),
    ("torch", "avg_pool2d"),
    ("torch", "avg_pool3d"),
}


def test_new_intify_ops_are_annotated():
    reg = ops.registry()
    M.annotate(reg)
    got = {(lib, name) for (lib, name), sp in reg.items()
           if any(r.cls == "intify" for r in sp.metamorphic)}
    assert _NEW_INTIFY_OPS <= got
    assert len(_NEW_INTIFY_OPS) == 21


def test_intify_conv_and_scatter_add_bound_partial_sums():
    reg = ops.registry()
    rng = np.random.default_rng(7)

    # conv2d in bfloat16 (2^8 = 256)
    spec = reg[("torch", "conv2d")]
    c = Case("conv2d", "torch", "bfloat16",
             {"x": np.zeros((1, 8, 8, 8), dtype=np.float32),
              "w": np.zeros((4, 8, 3, 3), dtype=np.float32)},
             params={"stride": [1, 1], "pad_lo": [1, 1], "pad_hi": [1, 1],
                     "kdil": [1, 1], "idil": [1, 1], "groups": 1, "has_b": False})
    ci, ok = M.intify(spec, c, rng)
    assert ok
    mx_ = float(np.max(np.abs(spec.ref({"x": np.abs(ci.inputs["x"]), "w": np.abs(ci.inputs["w"])},
                                       ci.params, ci)[0])))
    assert mx_ < 2 ** D._P["bfloat16"]

    # scatter_add in float16 (2^11 = 2048)
    spec_sa = reg[("torch", "scatter_add")]
    idx = np.array([[0, 0, 1, 1, 2, 2, 0, 1]], dtype=np.int64)
    c_sa = Case("scatter_add", "torch", "float16",
                {"x": np.zeros((1, 4), dtype=np.float16),
                 "i": idx,
                 "v": np.zeros((1, 8), dtype=np.float16)},
                dtypes={"i": "int64"}, params={"axis": 1})
    ci_sa, ok_sa = M.intify(spec_sa, c_sa, rng)
    assert ok_sa
    xa = {"x": np.abs(ci_sa.inputs["x"].astype(np.float64)), "i": idx,
          "v": np.abs(ci_sa.inputs["v"].astype(np.float64))}
    assert float(np.max(np.abs(spec_sa.ref(xa, ci_sa.params, ci_sa)[0]))) < 2 ** D._P["float16"]


def test_intify_mean_and_avg_pool_require_power_of_two_and_bound_sum():
    reg = ops.registry()
    rng = np.random.default_rng(11)
    spec_m = reg[("torch", "mean")]

    # Power-of-2 axis size (16) in bfloat16 -> exact, with undivided sum < 2^8
    c_pow2 = Case("mean", "torch", "bfloat16", {"x": np.zeros((4, 16), dtype=np.float32)},
                  params={"axis": 1, "keepdims": False})
    ci, ok = M.intify(spec_m, c_pow2, rng)
    assert ok
    undiv = float(np.max(np.sum(np.abs(ci.inputs["x"].astype(np.float64)), axis=1)))
    assert undiv < 2 ** D._P["bfloat16"]

    # Non-power-of-2 axis size (7) -> never exact
    c_non = Case("mean", "torch", "float16", {"x": np.zeros((4, 7), dtype=np.float16)},
                 params={"axis": 1, "keepdims": False})
    assert M.intify(spec_m, c_non, rng)[1] is False

    # avg_pool2d: power-of-2 window with pad=0 -> exact; non-pow2 or ceil or pad+cip=False -> False
    pytest.importorskip("torch")
    spec_ap = reg[("torch", "avg_pool2d")]
    base_x = {"x": np.zeros((1, 2, 8, 8), dtype=np.float16)}
    c_ap_ok = Case("avg_pool2d", "torch", "float16", base_x,
                   params={"k": [2, 2], "st": [2, 2], "pad": [0, 0], "dil": [1, 1],
                           "ceil": False, "cip": True, "div": None})
    assert M.intify(spec_ap, c_ap_ok, rng)[1] is True

    c_ap_bad_k = Case("avg_pool2d", "torch", "float16", base_x,
                      params={"k": [3, 3], "st": [1, 1], "pad": [0, 0], "dil": [1, 1],
                              "ceil": False, "cip": True, "div": None})
    assert M.intify(spec_ap, c_ap_bad_k, rng)[1] is False

    c_ap_bad_cip = Case("avg_pool2d", "torch", "float16", base_x,
                        params={"k": [2, 2], "st": [2, 2], "pad": [1, 1], "dil": [1, 1],
                                "ceil": False, "cip": False, "div": None})
    assert M.intify(spec_ap, c_ap_bad_cip, rng)[1] is False


@pytest.mark.gpu
def test_live_gpu_intify_exact_designs_bitwise_match():
    """Live GPU check on M4 Pro: intify exact designs match reference bitwise in float16/bfloat16."""
    pytest.importorskip("torch")
    pytest.importorskip("mlx")
    reg = ops.registry()
    rng = np.random.default_rng(19)
    cases = [
        ("torch", "conv2d", Case("conv2d", "torch", "bfloat16",
                                 {"x": np.zeros((1, 8, 8, 8), dtype=np.float32),
                                  "w": np.zeros((4, 8, 3, 3), dtype=np.float32)},
                                 params={"stride": [1, 1], "pad_lo": [1, 1], "pad_hi": [1, 1],
                                         "kdil": [1, 1], "idil": [1, 1], "groups": 1, "has_b": False})),
        ("mlx", "conv2d", Case("conv2d", "mlx", "float16",
                               {"x": np.zeros((1, 8, 8, 8), dtype=np.float16),
                                "w": np.zeros((4, 3, 3, 8), dtype=np.float16)},
                               params={"stride": [1, 1], "pad_lo": [1, 1], "pad_hi": [1, 1],
                                       "kdil": [1, 1], "idil": [1, 1], "groups": 1, "asym": False, "flip": False})),
        ("torch", "scatter_add", Case("scatter_add", "torch", "float16",
                                      {"x": np.zeros((2, 8), dtype=np.float16),
                                       "i": np.array([[0, 0, 1, 2, 0, 1, 3, 3], [7, 7, 6, 5, 7, 6, 4, 4]], dtype=np.int64),
                                       "v": np.zeros((2, 8), dtype=np.float16)},
                                      dtypes={"i": "int64"}, params={"axis": 1})),
        ("mlx", "mean", Case("mean", "mlx", "bfloat16",
                             {"x": np.zeros((4, 32), dtype=np.float32)},
                             params={"axis": 1, "keepdims": False})),
        ("torch", "mean", Case("mean", "torch", "bfloat16",
                               {"x": np.zeros((4, 32), dtype=np.float32)},
                               params={"axis": 1, "keepdims": False})),
        ("torch", "avg_pool2d", Case("avg_pool2d", "torch", "float16",
                                     {"x": np.zeros((1, 4, 8, 8), dtype=np.float16)},
                                     params={"k": [2, 2], "st": [2, 2], "pad": [0, 0], "dil": [1, 1],
                                             "ceil": False, "cip": True, "div": None})),
    ]
    for lib, op, c in cases:
        spec = reg[(lib, op)]
        ci, ok = M.intify(spec, c, rng)
        assert ok, f"intify failed for {lib}.{op}"
        ci.exact_ref = True
        res = runner.evaluate(spec, ci)
        assert res.error is None and res.ref_error is None
        assert res.mismatches == [], f"{lib}.{op} had mismatches: {res.mismatches}"
