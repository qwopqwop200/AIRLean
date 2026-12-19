"""Dtype promotion table and mixed-dtype fuzz generator tests (C6). GPU-free (CPU backend)."""
from __future__ import annotations

import importlib.util

import pytest

from airlean.fuzz import core, runner
from airlean.fuzz import dtypes as D


def _tname(dt) -> str:
    return str(dt).replace("torch.", "")


def _mname(dt) -> str:
    s = str(dt)
    return "bool" if s == "mlx.core.bool_" else s.replace("mlx.core.", "")


def test_torch_tensor_promotion_table_matches_result_type():
    torch = pytest.importorskip("torch")
    for a in D.TORCH_DTYPES:
        ta = torch.zeros(1, dtype=getattr(torch, a))
        for b in D.TORCH_DTYPES:
            tb = torch.zeros(1, dtype=getattr(torch, b))
            want = _tname(torch.result_type(ta, tb))
            assert D.promote("torch", a, b) == want, f"torch ({a}, {b})"


def test_torch_weak_scalar_promotion_table_matches_result_type():
    torch = pytest.importorskip("torch")
    for a in D.TORCH_DTYPES:
        ta = torch.zeros(1, dtype=getattr(torch, a))
        for s in (True, 1, 1.5):
            want = _tname(torch.result_type(ta, s))
            assert D.promote_scalar("torch", a, s) == want, f"torch ({a}, {type(s).__name__})"


def test_mlx_tensor_promotion_table_matches_result_type():
    mx = pytest.importorskip("mlx.core")
    for a in D.MLX_DTYPES:
        ma = mx.zeros((1,), dtype=getattr(mx, "bool_" if a == "bool" else a))
        for b in D.MLX_DTYPES:
            mb = mx.zeros((1,), dtype=getattr(mx, "bool_" if b == "bool" else b))
            want = _mname(mx.result_type(ma, mb))
            assert D.promote("mlx", a, b) == want, f"mlx ({a}, {b})"


def test_mlx_weak_scalar_promotion_table_matches_add():
    mx = pytest.importorskip("mlx.core")
    for a in D.MLX_DTYPES:
        ma = mx.zeros((1,), dtype=getattr(mx, "bool_" if a == "bool" else a))
        for s in (True, 1, 1.5):
            with mx.stream(mx.cpu):
                want = _mname((ma + s).dtype)
            assert D.promote_scalar("mlx", a, s) == want, f"mlx ({a}, {type(s).__name__})"


def test_promote_ops_cpu_roundtrip():
    for lib, mod in (("torch", "torch"), ("mlx", "mlx")):
        specs = runner.select(lib, ["promote_add", "promote_sub", "promote_mul",
                                    "promote_maximum", "promote_minimum", "promote_where"])
        assert len(specs) == 6
        have_lib = importlib.util.find_spec(mod) is not None
        saw_scalar = saw_mixed = False
        for spec in specs:
            for seed in range(15):
                c = runner.make_case(spec, seed, lib, "diff")
                if c.params.get("mode") == "scalar":
                    saw_scalar = True
                if len(set(c.dtypes.values())) >= 2:
                    saw_mixed = True
                if have_lib:
                    r = core.evaluate(spec, c, dev="cpu", sentinel=False)
                    assert r.error is None, f"{lib}.{spec.name} seed={seed}: {r.error} ({c.describe()})"
                    assert not r.mismatches, f"{lib}.{spec.name} seed={seed}: {r.mismatches} ({c.describe()})"
        assert saw_scalar and saw_mixed
