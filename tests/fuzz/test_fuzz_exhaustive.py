"""Exhaustive half / bfloat16 sweep unit tests. GPU-free (CPU backend)."""
from __future__ import annotations

import numpy as np
import pytest

from airlean import cli
from airlean.fuzz import core, exhaustive, runner


def test_all_fp16_covers_all_65536_bit_patterns():
    f16 = exhaustive.all_fp16("float16")
    assert f16.shape == (65536,) and f16.dtype == np.float16
    assert len(np.unique(f16.view(np.uint16))) == 65536

    bf16 = exhaustive.all_fp16("bfloat16")
    assert bf16.shape == (65536,) and bf16.dtype == np.float32
    u32 = bf16.view(np.uint32)
    assert np.all((u32 & 0xFFFF) == 0)
    assert len(np.unique(u32 >> 16)) == 65536


@pytest.mark.parametrize("dt", ["float16", "bfloat16"])
def test_special_grid_covers_cartesian_special_pairs(dt):
    x, y = exhaustive.special_grid_fp16(dt)
    assert x.ndim == 2 and x.shape == y.shape and x.shape[0] == x.shape[1] >= 40
    with np.errstate(invalid="ignore"):
        row = x[:, 0].astype(np.float64)
    assert np.isnan(row).any()
    assert np.isposinf(row).any() and np.isneginf(row).any()
    assert np.any((row == 0.0) & ~np.signbit(row))
    assert np.any((row == 0.0) & np.signbit(row))
    # Every (row[i], row[j]) pair appears at (i, j)
    np.testing.assert_array_equal(x.T, y)


def test_exhaustive_cases_for_unary_and_binary_cpu_roundtrip():
    import importlib.util
    for lib, mod in (("torch", "torch"), ("mlx", "mlx")):
        specs = runner.select(lib, ["abs", "negative", "add", "maximum"])
        pairs = exhaustive.cases_for(specs)
        # 4 ops * 2 dtypes = 8 exhaustive cases
        assert len(pairs) == 8
        have_lib = importlib.util.find_spec(mod) is not None
        for spec, case in pairs:
            if spec.family in exhaustive.UNARY_FAMILIES:
                assert case.inputs["x"].shape == (65536,)
            else:
                assert case.inputs["x"].ndim == 2 and case.inputs["x"].shape == case.inputs["y"].shape
            if have_lib:
                r = core.evaluate(spec, case, dev="cpu", sentinel=False)
                assert r.error is None, f"{lib}.{spec.name} ({case.dtype}): {r.error}"
                assert not r.mismatches, f"{lib}.{spec.name} ({case.dtype}): {r.mismatches}"


def test_cli_accepts_exhaustive_oracle():
    a = cli.build_parser().parse_args(["dev", "fuzz", "--lib", "mlx", "--oracle", "exhaustive"])
    assert a.oracle == "exhaustive"
