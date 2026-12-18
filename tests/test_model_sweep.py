"""Tests for random-weight model hyperparameter sweeps (B6)."""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

from airlean import analyze, record
from airlean.targets.model_sweep import (
    SweepSpec,
    generate_sweep,
    recorded_shapes,
)
from airlean.targets.models import TARGETS


def test_generate_sweep_deterministic_and_covers_boundaries():
    a = generate_sweep(8, seed=42)
    b = generate_sweep(8, seed=42)
    c = generate_sweep(8, seed=99)
    assert a == b
    assert [s.dims for s in a] != [s.dims for s in c]

    families = {s.family for s in a}
    assert families == {"transformer", "conv", "quant_transformer", "conv_mlp"}
    assert any(s.runtime == "torch" for s in a)
    assert any(s.runtime == "mlx" for s in a)

    for s in a:
        assert isinstance(s, SweepSpec)
        assert s.hits_mod32(), f"{s.name} did not hit mod 32 remainder: {s.dims}"
        assert s.hits_mod4(), f"{s.name} did not hit mod 4 remainder: {s.dims}"
        compile(s.program, s.name, "exec")
        tgt = s.as_target()
        assert tgt.runtime == s.runtime
        assert tgt.program == s.program
        assert s.name not in TARGETS

    qspecs = [s for s in a if s.family == "quant_transformer"]
    assert qspecs
    for qs in qspecs:
        assert qs.group_size in (32, 64)
        assert qs.bits in (4, 8)
        assert qs.dims["hidden"] % qs.group_size == 0
        assert qs.hits_quant_boundary()


def test_generate_sweep_runtime_filter_and_validation():
    mlx_only = generate_sweep(4, seed=1, runtimes=("mlx",))
    assert len(mlx_only) == 4
    assert all(s.runtime == "mlx" for s in mlx_only)

    torch_only = generate_sweep(3, seed=2, runtimes=("torch",))
    assert len(torch_only) == 3
    assert all(s.runtime == "torch" for s in torch_only)

    assert generate_sweep(0, seed=0) == []
    with pytest.raises(ValueError, match="unsupported sweep runtime"):
        generate_sweep(2, runtimes=("cuda",))


@pytest.mark.gpu
def test_sweep_models_record_novel_shapes_and_analyse_cleanly(tmp_path: Path):
    pytest.importorskip("torch")
    pytest.importorskip("mlx")
    specs = generate_sweep(4, seed=7)
    assert len(specs) == 4

    all_shapes: set[tuple[str, tuple[int, ...], tuple[int, ...]]] = set()
    for spec in specs:
        rec_path = tmp_path / f"{spec.name}.jsonl"
        ds = record.record([sys.executable, "-c", spec.program], rec_path)
        assert ds, f"no dispatches recorded for {spec.name}"

        shapes = recorded_shapes(rec_path)
        assert shapes, f"no shapes extracted for {spec.name}"
        all_shapes.update(shapes)

        # Verify grid/threadgroup dimensions actually include non-32-aligned or odd tile shapes.
        grids = [g for _, g, _ in shapes]
        assert any(dim % 32 != 0 for g in grids for dim in g if dim > 1), (
            f"{spec.name} recorded only mod-32-aligned grids: {grids[:10]}"
        )

        # Stage A + Stage B analysis must complete cleanly with zero unexpected findings
        # (findings matching already-published bugs in bugdb/ are expected on affected versions,
        # e.g. mlx#4772 on MLX 0.32.4 when LayerNorm hits an odd channel width).
        opts = analyze.Options(sem_time_limit=3.0, workers=2)
        res = analyze.run_pipeline(ds, rec_path, opts)
        unexpected = [
            f for f in res.findings
            if f.tier in ("confirmed", "definite") and not f.details.get("known_bugs")
        ]
        assert not unexpected, f"unexpected findings on {spec.name}: {unexpected}"

    # Combined sweep covers dozens of distinct (kernel, grid, threadgroup) shapes across both runtimes.
    assert len(all_shapes) >= 20
