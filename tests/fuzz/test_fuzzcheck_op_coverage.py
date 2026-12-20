"""Tests for expanded Lean `fuzzcheck` op coverage (>=70% MLX, >=55% PyTorch)."""
from __future__ import annotations

import numpy as np
import pytest

from airlean.fuzz import dtypes as D
from airlean.fuzz import leanfuzz as LF
from airlean.fuzz import leanfuzz_ext
from airlean.fuzz.core import compute_refs
from airlean.fuzz.ops import registry
from airlean.fuzz.runner import make_case
from airlean.fuzz.tolerance import Mismatch

pytestmark = pytest.mark.lean


def _rounded(r, d):
    r = np.asarray(r)
    if r.dtype == object:
        return D.int_wrap(r, d)
    if r.dtype.kind in "iub":
        return r
    if r.dtype.kind == "c":
        with np.errstate(invalid="ignore"):
            return D.round_to(r.real, d) + 1j * D.round_to(r.imag, d)
    return D.round_to(np.asarray(r, np.float64), d)


def test_fuzzcheck_op_coverage_targets():
    reg = registry()
    cov_keys = set(LF.EXTRACT) | set(LF.ELEM)
    mlx_ops = [n for (lib, n) in reg if lib == "mlx"]
    torch_ops = [n for (lib, n) in reg if lib == "torch"]
    mlx_cov = [n for n in mlx_ops if n in cov_keys]
    torch_cov = [n for n in torch_ops if n in cov_keys]
    assert len(mlx_cov) / len(mlx_ops) >= 0.70, f"MLX coverage {len(mlx_cov)}/{len(mlx_ops)} < 70%"
    assert len(torch_cov) / len(torch_ops) >= 0.55, f"PyTorch coverage {len(torch_cov)}/{len(torch_ops)} < 55%"


SAMPLE_EXT_OPS = [
    # Exact unary
    ("mlx", "ceil"), ("mlx", "floor"), ("mlx", "round"), ("mlx", "sign"),
    ("torch", "trunc"), ("torch", "frac"), ("torch", "isfinite"), ("torch", "signbit"),
    # Unary & activations & inverse trig/hyperbolic
    ("mlx", "relu"), ("mlx", "sigmoid"), ("mlx", "tanh"), ("mlx", "silu"), ("mlx", "gelu_tanh"),
    ("mlx", "sin"), ("mlx", "cos"), ("mlx", "sinh"), ("mlx", "cosh"),
    ("mlx", "arctan"), ("mlx", "arcsin"), ("mlx", "arccos"),
    ("mlx", "arcsinh"), ("mlx", "arccosh"), ("mlx", "arctanh"),
    ("mlx", "log1p"), ("mlx", "log2"), ("mlx", "log10"), ("mlx", "selu"), ("mlx", "mish"),
    ("torch", "hardsigmoid"), ("torch", "hardswish"), ("torch", "softplus"), ("torch", "selu"),
    ("torch", "exp2"), ("torch", "tanhshrink"), ("torch", "softsign"), ("torch", "threshold"),
    ("torch", "rrelu_eval"), ("torch", "prelu"), ("torch", "rad2deg"), ("torch", "logit"),
    ("torch", "entr"), ("torch", "sinc"),
    # Binary & ternary & special binary
    ("mlx", "floor_divide"), ("mlx", "arctan2"), ("mlx", "power"),
    ("torch", "fmod"), ("torch", "hypot"), ("torch", "lerp"),
    ("torch", "addcmul"), ("torch", "addcdiv"), ("torch", "copysign"),
    ("torch", "fmax"), ("torch", "fmin"), ("torch", "heaviside"), ("torch", "isclose"),
    ("torch", "ldexp"), ("torch", "true_divide_int"), ("torch", "xlogy"), ("torch", "xlog1py"),
    ("torch", "glu"),
    # Promote
    ("mlx", "promote_add"), ("mlx", "promote_mul"), ("mlx", "promote_where"),
    ("torch", "promote_sub"), ("torch", "promote_maximum"), ("torch", "promote_where"),
    # Reductions & compiled & shape/cast/pool/conv_t/embedding
    ("mlx", "prod"), ("mlx", "cumprod"), ("mlx", "var"), ("mlx", "std"), ("mlx", "norm"),
    ("mlx", "cg_fma_where"), ("mlx", "cg_poly"), ("mlx", "cg_square_div"),
    ("mlx", "kron"), ("mlx", "outer"), ("mlx", "slice_update"), ("mlx", "astype"),
    ("mlx", "conv_general3d"), ("mlx", "conv_transpose2d"),
    ("torch", "avg_pool2d"), ("torch", "adaptive_avg_pool2d"), ("torch", "adaptive_max_pool2d"),
    ("torch", "conv_transpose2d"), ("torch", "embedding"),
    # Complex (MLX + PyTorch)
    ("mlx", "c_abs"), ("mlx", "c_multiply"), ("mlx", "c_divide"),
    ("mlx", "c_sum"), ("mlx", "c_cumsum"), ("mlx", "c_matmul"),
    ("mlx", "cu_exp"), ("mlx", "cu_sin"), ("mlx", "cu_cos"), ("mlx", "cu_tanh"),
    ("mlx", "cu_log"), ("mlx", "cu_rsqrt"),
    ("torch", "complex_abs"), ("torch", "polar"), ("torch", "c_abs"), ("torch", "c_angle"),
    ("torch", "c_mul"), ("torch", "c_conj_mul"), ("torch", "c_div"), ("torch", "c_exp"),
    ("torch", "c_log"), ("torch", "c_sin"), ("torch", "c_cos"), ("torch", "c_tanh"),
    ("torch", "c_sigmoid"), ("torch", "c_sqrt"), ("torch", "c_sum"), ("torch", "c_matmul"),
]


@pytest.mark.parametrize("lib,op", SAMPLE_EXT_OPS)
def test_extended_ops_correct_outputs_never_confirmed(lib, op):
    reg = registry()
    spec = reg[(lib, op)]
    rng = np.random.default_rng(7)
    lines = []
    seeds = 0
    for seed in range(30):
        try:
            c = make_case(spec, seed, lib)
        except ModuleNotFoundError as e:
            pytest.skip(f"{e.name} not installed")
        if c.nelem() > 1 << 16:
            continue
        try:
            variants = compute_refs(spec, c)
        except ModuleNotFoundError as e:
            pytest.skip(f"{e.name} not installed")
        except Exception:  # noqa: BLE001
            continue
        refs = variants[0][1]
        outs = [_rounded(r, c.dtype) for r in refs]
        if not outs or outs[0].size == 0:
            continue
        o = outs[0]
        w = [int(t) for t in np.unravel_index(int(rng.integers(o.size)), o.shape)]
        lines += LF.requests(spec, c, outs, refs, Mismatch("value", where=w, out=0))
        seeds += 1
        if seeds >= 4:
            break
    assert lines, f"no request built for {lib}.{op}"
    ans = LF.run(lines)
    assert not [a["why"] for a in ans if a["verdict"] == "confirmed"], (lib, op, ans)
    assert not [a["why"] for a in ans if "reference" in a["why"]], (lib, op, ans)
    assert any(a["verdict"] == "within" for a in ans), (lib, op, ans)


def test_extended_ops_confirm_planted_bugs_and_accept_exact():
    hx = LF.hx
    buggy = [
        # round(2.5) = 2 (half-to-even), GPU returns 3
        f"id=0 op=mlx.round dt=float32 gpu={hx(3.0)} ref={hx(2.0)} x={hx(2.5)}",
        # sigmoid(0.0) = 0.5, GPU returns 0.9
        f"id=1 op=mlx.sigmoid dt=float32 gpu={hx(0.9)} ref={hx(0.5)} x={hx(0.0)}",
        # arcsin(0.5) = pi/6 ≈ 0.5236, GPU returns 1.0
        f"id=2 op=mlx.arcsin dt=float32 gpu={hx(1.0)} ref={hx(np.arcsin(0.5))} x={hx(0.5)}",
        # arctan(1.0) = pi/4 ≈ 0.7854, GPU returns 0.1
        f"id=3 op=torch.arctan dt=float32 gpu={hx(0.1)} ref={hx(np.arctan(1.0))} x={hx(1.0)}",
        # hypot(3.0, 4.0) = 5.0, GPU returns 7.0
        f"id=4 op=torch.hypot dt=float32 gpu={hx(7.0)} ref={hx(5.0)} x={hx(3.0)} y={hx(4.0)}",
        # promote_add int32: 5 + 7 = 12, GPU returns 99
        "id=5 op=torch.promote_add dt=int32 gpu=99 ref=12 x=5 y=7",
        # norm L2([3, 4]) = 5, GPU returns 6
        f"id=6 op=mlx.norm dt=float32 gpu={hx(6.0)} ref={hx(5.0)} x={hx(3.0)},{hx(4.0)} ord=2",
        # avg_pool2d mean([1, 2, 3, 4]) = 2.5, GPU returns 9.0
        f"id=7 op=torch.avg_pool2d dt=float32 gpu={hx(9.0)} ref={hx(2.5)} x={hx(1.0)},{hx(2.0)},{hx(3.0)},{hx(4.0)} denom={hx(4.0)}",
        # cu_exp(0 + 0i) = 1 + 0i (part=0), GPU returns 2.0
        f"id=8 op=mlx.cu_exp dt=float32 gpu={hx(2.0)} ref={hx(1.0)} re={hx(0.0)} im={hx(0.0)} part=0",
        # c_mul (1+2i)*(3+4i) = -5 + 10i, GPU returns 0 + 0i
        f"id=9 op=torch.c_mul dt=float32 gpu={hx(0.0)} gpu_im={hx(0.0)} ref={hx(-5.0)} ref_im={hx(10.0)} a={hx(1.0)} b={hx(2.0)} c={hx(3.0)} e={hx(4.0)}",
    ]
    fixed = [
        f"id=0 op=mlx.round dt=float32 gpu={hx(2.0)} ref={hx(2.0)} x={hx(2.5)}",
        f"id=1 op=mlx.sigmoid dt=float32 gpu={hx(0.5)} ref={hx(0.5)} x={hx(0.0)}",
        f"id=2 op=mlx.arcsin dt=float32 gpu={hx(np.arcsin(0.5))} ref={hx(np.arcsin(0.5))} x={hx(0.5)}",
        f"id=3 op=torch.arctan dt=float32 gpu={hx(np.arctan(1.0))} ref={hx(np.arctan(1.0))} x={hx(1.0)}",
        f"id=4 op=torch.hypot dt=float32 gpu={hx(5.0)} ref={hx(5.0)} x={hx(3.0)} y={hx(4.0)}",
        "id=5 op=torch.promote_add dt=int32 gpu=12 ref=12 x=5 y=7",
        f"id=6 op=mlx.norm dt=float32 gpu={hx(5.0)} ref={hx(5.0)} x={hx(3.0)},{hx(4.0)} ord=2",
        f"id=7 op=torch.avg_pool2d dt=float32 gpu={hx(2.5)} ref={hx(2.5)} x={hx(1.0)},{hx(2.0)},{hx(3.0)},{hx(4.0)} denom={hx(4.0)}",
        f"id=8 op=mlx.cu_exp dt=float32 gpu={hx(1.0)} ref={hx(1.0)} re={hx(0.0)} im={hx(0.0)} part=0",
        f"id=9 op=torch.c_mul dt=float32 gpu={hx(-5.0)} gpu_im={hx(10.0)} ref={hx(-5.0)} ref_im={hx(10.0)} a={hx(1.0)} b={hx(2.0)} c={hx(3.0)} e={hx(4.0)}",
    ]
    assert [a["verdict"] for a in LF.run(buggy)] == ["confirmed"] * len(buggy)
    assert [a["verdict"] for a in LF.run(fixed)] == ["within"] * len(fixed)
    assert len(leanfuzz_ext.EXT_EXTRACT) >= 120
