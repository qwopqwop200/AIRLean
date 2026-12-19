"""View & rank grammar unit tests (C8): composed views, 0-d and 5..8-d ranks, and zero-size
dimensions across ops. GPU-free."""
from __future__ import annotations

import numpy as np
import pytest

from airlean.fuzz import backends, runner
from airlean.fuzz import gen as G


@pytest.mark.parametrize("lib", ["mlx", "torch"])
def test_compose_views_reconstructs_exact_shape(lib):
    rng = np.random.default_rng(42)
    ctx = G.Ctx(rng, lib, extended=True)
    shapes = [(4, 6), (2, 1, 5), (2, 3, 1, 4, 2), (2, 1, 2, 1, 2, 3), (3, 0, 4)]
    saw_multi = False
    for sh in shapes:
        for depth in (2, 3):
            base, ops = G.compose_views(ctx, sh, depth=depth)
            if len(ops) >= 2:
                saw_multi = True
            if lib == "torch":
                assert all(op[0] != "flip" for op in ops)
            arr = np.zeros(base, dtype=np.float32)
            assert backends.np_view(arr, ops).shape == sh
    assert saw_multi


def test_extended_ctx_produces_zero_d_high_rank_and_zero_size():
    rng = np.random.default_rng(7)
    ctx = G.Ctx(rng, "torch", extended=True)
    shapes = [ctx.shape(cap=1 << 16) for _ in range(400)]
    ndims = {len(s) for s in shapes}
    assert 0 in ndims
    assert {5, 6, 7, 8} <= ndims
    assert any(0 in s for s in shapes)
    assert all((int(np.prod(s)) if s else 1) <= (1 << 16) for s in shapes)


def test_default_ctx_unchanged_rank_range():
    rng = np.random.default_rng(7)
    ctx = G.Ctx(rng, "torch")
    shapes = [ctx.shape(cap=1 << 16) for _ in range(200)]
    assert all(1 <= len(s) <= 4 for s in shapes)


def test_zero_size_case_handles_composed_views():
    from airlean.fuzz.core import Case
    c = Case(
        op="add", lib="torch", dtype="float32",
        inputs={"x": np.zeros((6, 4), dtype=np.float32), "y": np.zeros((4, 6), dtype=np.float32)},
        views={"x": [("transpose", [1, 0])]},
    )
    z = G.zero_size_case(c, np.random.default_rng(0))
    assert z is not None
    assert z.tag == "zero"
    assert 0 in z.logical("x").shape
    assert z.logical("x").shape == z.logical("y").shape

    scalar = Case(op="neg", lib="torch", dtype="float32", inputs={"x": np.array(1.0, np.float32)})
    assert G.zero_size_case(scalar, np.random.default_rng(0)) is None


def test_views_oracle_generates_valid_cases_and_composed_views():
    specs = runner.select("torch", ["negative", "add", "sum"])
    assert len(specs) == 3
    saw_0d = saw_hi = saw_zero = saw_composed = False
    for spec in specs:
        for seed in range(40):
            c = runner.make_case(spec, seed, "torch", "views")
            for n in c.inputs:
                log = c.logical(n)
                if log.ndim == 0:
                    saw_0d = True
                if log.ndim >= 5:
                    saw_hi = True
                if 0 in log.shape:
                    saw_zero = True
                if len(c.views.get(n) or ()) >= 2:
                    saw_composed = True
    assert saw_0d and saw_hi and saw_zero and saw_composed


def test_torch_cpu_backend_executes_composed_high_rank_and_zero_size():
    pytest.importorskip("torch")
    B = backends.get("torch")
    rng = np.random.default_rng(123)
    ctx = G.Ctx(rng, "torch", extended=True)
    for sh in [(), (2, 1, 2, 1, 2, 3), (3, 0, 4)]:
        base, ops = G.layout_for(ctx, sh)
        arr = np.arange(int(np.prod(base)), dtype=np.float32).reshape(base)
        t = B.view(B.array(arr, "float32", "cpu"), ops, "cpu")
        np.testing.assert_array_equal(B.to_numpy(t), backends.np_view(arr, ops))
