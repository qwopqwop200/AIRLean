"""Tests for #97 (I4): expanded PyTorch MPS & MLX autograd/quant/spectral catalogs,
MLX-vs-PyTorch-vs-Lean 3-way cross-framework differential oracle, and ggml_audit Lean bridge."""
from __future__ import annotations

import numpy as np
import pytest

from airlean import cli
from airlean.fuzz import cross_framework as CF
from airlean.fuzz import ops as O
from airlean.fuzz.core import Case, compute_refs
from airlean.fuzz.runner import make_case
from airlean.targets.ggml_audit import lean_bridge as GLB

pytestmark = pytest.mark.lean


def test_expanded_autograd_quant_spectral_catalogs_registered():
    reg = O.registry()
    # Spectral additions (MLX + PyTorch)
    for op in ("rfft2", "irfft2"):
        assert ("mlx", op) in reg
        assert ("torch", op) in reg
    for op in ("hfft", "ihfft"):
        assert ("torch", op) in reg
    # MLX standalone affine dequantize + autograd VJP additions
    for op in ("dequantize", "softmax_vjp", "log_softmax_vjp", "matmul_vjp"):
        assert ("mlx", op) in reg
    # PyTorch MPS autograd additions
    for op in ("grad_softmax", "grad_log_softmax", "grad_layer_norm", "grad_sdpa", "grad_matmul"):
        assert ("torch", op) in reg

    # Generators and numpy references execute cleanly on every newly added MLX/spectral op
    for lib, op in [
        ("mlx", "rfft2"), ("mlx", "irfft2"), ("torch", "rfft2"), ("torch", "irfft2"),
        ("torch", "hfft"), ("torch", "ihfft"), ("mlx", "dequantize"),
        ("mlx", "softmax_vjp"), ("mlx", "log_softmax_vjp"), ("mlx", "matmul_vjp"),
    ]:
        spec = reg[(lib, op)]
        c = make_case(spec, 0, lib)
        refs = compute_refs(spec, c)[0][1]
        assert refs and all(isinstance(r, np.ndarray) for r in refs)


def test_cross_framework_shared_ops_and_cli_flag():
    shared = CF.shared_ops()
    assert len(shared) >= 60
    for op in ("add", "multiply", "sin", "sigmoid", "softmax", "matmul", "var", "promote_add"):
        assert op in shared
    parser = cli.build_parser()
    args = parser.parse_args(["dev", "fuzz", "--oracle", "cross-framework", "--ops", "add,sin"])
    assert args.oracle == "cross-framework"


def test_cross_framework_3way_adjudication_confirm_and_zero_fp():
    reg = O.registry()
    spec_mlx = reg[("mlx", "add")]
    spec_torch = reg[("torch", "add")]
    x = np.array([1.0, 2.0, 3.0, 4.0], dtype=np.float32)
    y = np.array([10.0, 20.0, 30.0, 40.0], dtype=np.float32)
    case = Case("add", "mlx", "float32", {"x": x, "y": y}, seed=7)
    ref = [x.astype(np.float64) + y.astype(np.float64)]
    exact = [np.array([11.0, 22.0, 33.0, 44.0], dtype=np.float32)]

    # 1. Frameworks agree -> no finding
    assert CF.adjudicate_3way(spec_mlx, spec_torch, case, exact, exact, ref) == []

    # 2. Tiny benign rounding difference within Lean's proved bound -> dropped (0 FP)
    mlx_1ulp = [np.array([11.0, np.nextafter(22.0, 23.0, dtype=np.float32), 33.0, 44.0], dtype=np.float32)]
    assert CF.adjudicate_3way(spec_mlx, spec_torch, case, mlx_1ulp, exact, ref) == []

    # 3. MLX GPU returns wrong value (99.0), PyTorch GPU and MLX CPU return exact -> CONFIRMED blaming MLX
    mlx_bad = [np.array([11.0, 99.0, 33.0, 44.0], dtype=np.float32)]
    fs = CF.adjudicate_3way(
        spec_mlx, spec_torch, case, mlx_bad, exact, ref,
        mlx_cpu=exact, torch_cpu=exact, reps=3, fresh="REPRODUCED",
    )
    assert len(fs) == 1
    assert fs[0]["lib"] == "mlx"
    assert fs[0]["tier"] == "confirmed"
    assert fs[0]["details"]["mlx_verdict"] == "confirmed"
    assert fs[0]["details"]["torch_verdict"] == "within"
    assert "verified: verdictcheck fuzz" in fs[0]["details"]["lean"]

    # 4. PyTorch GPU returns wrong value (99.0), MLX GPU and PyTorch CPU return exact -> CONFIRMED blaming PyTorch
    fs_t = CF.adjudicate_3way(
        spec_mlx, spec_torch, case, exact, mlx_bad, ref,
        mlx_cpu=exact, torch_cpu=exact, reps=3, fresh="REPRODUCED",
    )
    assert len(fs_t) == 1
    assert fs_t[0]["lib"] == "torch"
    assert fs_t[0]["tier"] == "confirmed"

    # 5. Without passing CPU or reps < 3 -> stays SUSPECT (never CONFIRMED)
    fs_sus = CF.adjudicate_3way(
        spec_mlx, spec_torch, case, mlx_bad, exact, ref,
        mlx_cpu=mlx_bad, torch_cpu=exact, reps=2, fresh="CLEAN",
    )
    assert len(fs_sus) == 1
    assert fs_sus[0]["tier"] == "suspect"


def test_ggml_audit_lean_bridge_fuzzcheck_and_verdictcheck():
    # Element-level Lean fuzzcheck verification for ggml ops
    fc_bad = GLB.judge_element_with_fuzzcheck(
        "ADD", "f32", 99.0, inputs={"x": 3.0, "y": 4.0}, ref_val=7.0, cpu_val=7.0
    )
    assert fc_bad["verdict"] == "confirmed"
    assert fc_bad["cpu"] == "within"

    fc_ok = GLB.judge_element_with_fuzzcheck(
        "MUL_MAT", "f32", 11.0, inputs={"a": [1.0, 2.0], "b": [3.0, 4.0]}, ref_val=11.0, cpu_val=11.0
    )
    assert fc_ok["verdict"] == "within"

    fc_soft = GLB.judge_element_with_fuzzcheck(
        "SOFT_MAX", "f32", 0.99, inputs={"x": [0.0, 0.0], "j": 0}, ref_val=0.5, cpu_val=0.5
    )
    assert fc_soft["verdict"] == "confirmed"

    # Finding-level confirmation via verdictcheck ggml-exact + fuzzcheck
    exact_obs = {
        "exact_op": True, "exact_fill": True, "cpu_consistent": True,
        "exact_diff": 4, "reps": 3, "fresh": "REPRODUCED",
    }
    res_conf = GLB.confirm_ggml_finding(
        {"op": "ADD", "kind": "wrong"},
        exact_obs=exact_obs,
        element_sample={"op": "ADD", "dtype": "f32", "gpu": 99.0, "inputs": {"x": 3.0, "y": 4.0}, "ref": 7.0, "cpu": 7.0},
    )
    assert res_conf["tier"] == "CONFIRMED"
    assert res_conf["confirmed"] is True
    assert res_conf["details"]["fuzzcheck"]["verdict"] == "confirmed"

    # If fuzzcheck proves element is within bound, CONFIRMED is refuted -> SUSPECT (0 FP)
    res_refuted = GLB.confirm_ggml_finding(
        {"op": "ADD", "kind": "wrong"},
        exact_obs=exact_obs,
        element_sample={"op": "ADD", "dtype": "f32", "gpu": 7.0, "inputs": {"x": 3.0, "y": 4.0}, "ref": 7.0, "cpu": 7.0},
    )
    assert res_refuted["tier"] == "SUSPECT"
    assert res_refuted["confirmed"] is False
    assert "refuted by fuzzcheck" in res_refuted["lean"]
