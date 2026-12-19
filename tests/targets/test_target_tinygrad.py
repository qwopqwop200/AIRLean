"""Tests for `airlean.targets.tinygrad` and `B-tinygrad18701` benchmark wiring."""
from __future__ import annotations

import numpy as np

from airlean.dev import bench
from airlean.targets import driver, tinygrad


def test_tinygrad_registered_and_cases_cover_b_tinygrad18701():
    assert driver.MODULES["tinygrad"] == "airlean.targets.tinygrad"
    cs = dict(tinygrad.cases())
    assert "dtype=bfloat16/kind=un/op=floor" in cs
    assert "dtype=float32/kind=assign/op=assign_shift" in cs
    assert len(cs) >= 40


def test_tinygrad_bench_case_has_target_path():
    by_id = {c.id: c for c in bench.registry()}
    c = by_id["B-tinygrad18701"]
    assert c.path == "target"
    assert c.venv == "tinygrad"
    assert c.params["target"] == "tinygrad"
    assert c.params["mode"] == "functional"
    assert c.params["only"] == "dtype=bfloat16/kind=un/op=floor"


def test_tinygrad_reference_helpers_and_list(capsys):
    x = np.array([1.5, -2.5, 3.7], dtype=np.float32)
    assert np.allclose(tinygrad._ref_unary("floor", x), [1.0, -3.0, 3.0])
    assert np.allclose(tinygrad._ref_binary("floordiv", x, np.array([2.0, 2.0, 2.0], np.float32)), [0.0, -2.0, 1.0])
    assert tinygrad.main(["--only", "dtype=bfloat16/kind=un/op=floor", "--list"]) == 0
    assert "dtype=bfloat16/kind=un/op=floor" in capsys.readouterr().out
