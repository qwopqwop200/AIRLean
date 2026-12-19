"""Tests for fused optimizer checker (`class round`) and airsmith custom-kernel bridge."""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
import pytest

from airlean import analyze
from airlean.dispatch import CONFIRMED, DEFINITE
from airlean.fuzz import airsmith_bridge as AB
from airlean.fuzz import fused_optim as FO
from airlean.record import reader as recording


def test_fused_optimizer_round_buggy_vs_fixed_pair():
    """Buggy vs fixed pair for class `round`: a mutated fused step (e.g. omitted weight decay or
    dropped bias correction) exceeds the `round` bound, while a tiny rounding diff passes."""
    rng = np.random.default_rng(0)
    p = rng.standard_normal(128).astype(np.float32)
    g = rng.standard_normal(128).astype(np.float32)
    lr, wd = 0.05, 0.1

    # Non-fused SGD step with weight decay
    ref = (p - lr * (g + wd * p)).astype(np.float32)
    # Fixed fused step: within a few ULPs of ref
    fixed = (ref + np.float32(1e-7)).astype(np.float32)
    res_fixed = FO.compare_steps([fixed], [ref], dtype="float32", lr=lr, steps=1)
    assert res_fixed.ok is True
    assert res_fixed.cls == "round"
    assert res_fixed.tier == "pass"

    # Buggy fused step: forgot weight_decay term -> exceeds round bound
    buggy = (p - lr * g).astype(np.float32)
    res_buggy = FO.compare_steps([buggy], [ref], dtype="float32", lr=lr, steps=1)
    assert res_buggy.ok is False
    assert res_buggy.cls == "round"
    assert res_buggy.tier == "suspect"
    assert res_buggy.max_ratio > 1.0


@pytest.mark.gpu
def test_live_fused_vs_nonfused_adam_adamw_sgd_on_mps():
    """Live PyTorch MPS fused=True vs fused=False for Adam, AdamW, and SGD stays within `round`."""
    pytest.importorskip("torch")
    for kind in ("adam", "adamw", "sgd"):
        for dt in ("float32", "float16", "bfloat16"):
            res = FO.run_torch_optimizer(kind, dtype=dt, steps=3, seed=5)
            assert res.ok, f"{kind} {dt} exceeded round bound: {res}"


@pytest.mark.gpu
def test_live_airsmith_through_compile_shader_and_mlx_metal_kernel(tmp_path):
    """`airsmith` programs compile, run, and agree across `torch.mps.compile_shader` and
    `mx.fast.metal_kernel`, and record cleanly for Stage B analysis."""
    pytest.importorskip("torch")
    pytest.importorskip("mlx")
    tests_dir = str(Path(__file__).resolve().parents[1])
    if tests_dir not in sys.path:
        sys.path.insert(0, tests_dir)
    import airsmith

    from airlean.record.recorder import record

    for seed in (1, 7, 13):
        p = airsmith.generate(seed, statements=8)
        ins = airsmith.inputs(p)
        cmp = AB.compare_custom_apis(p.src, ins, p.n, p.tg, p.vars, name=f"airsmith_s{seed}")
        assert cmp["ok"], f"seed={seed} compile_shader vs metal_kernel differed: {cmp['diffs']}"

    # Record both custom kernel APIs running an airsmith program and confirm Stage B analyses them cleanly.
    rec = tmp_path / "airsmith_apis.jsonl"
    code = f"""
import sys
sys.path.insert(0, {tests_dir!r})
import airsmith
from airlean.fuzz import airsmith_bridge as AB
p = airsmith.generate(7, statements=6)
ins = airsmith.inputs(p)
AB.run_via_compile_shader(p.src, ins, p.n, p.tg, p.vars)
AB.run_via_mlx_metal_kernel(p.src, ins, p.n, p.tg, p.vars, name="airsmith_rec")
"""
    record(code, str(rec), snapshot=True, python=sys.executable, timeout=120, check=True)
    ds = recording.read_dispatches(rec)
    custom = [d for d in ds if d.kernel == "k" or "airsmith_rec" in d.kernel]
    assert len(custom) >= 2, f"expected dispatches from both custom kernel APIs, got {[d.kernel for d in ds]}"
    res = analyze.run_pipeline(
        ds, str(rec),
        analyze.Options(gpu=False, sem=True, workers=1, only={d.key() for d in custom}, sem_time_limit=60),
    )
    assert res.stats.get("sem:analyzed", 0) >= 2
    bugs = [f for f in res.findings if f.tier in (CONFIRMED, DEFINITE)]
    assert not bugs, f"unexpected bugs on UB-free airsmith program: {bugs}"
