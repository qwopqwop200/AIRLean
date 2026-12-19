"""Tests for fused-graph elementwise DAG generator."""
from __future__ import annotations

import sys

import numpy as np
import pytest

from airlean import analyze
from airlean.dispatch import CONFIRMED, DEFINITE
from airlean.fuzz import fused_dag as FD
from airlean.record import reader as recording
from airlean.targets import inductor, mlx_jit


def test_generated_dags_use_only_correctly_rounded_ops():
    for seed in range(20):
        dag = FD.generate_dag(seed, exact_int=False)
        assert dag.nodes and dag.outputs
        assert set(dag.ops_used()) <= set(FD.ALL_OPS)
        ins = FD.make_inputs(dag, dtype="float32")
        outs = FD.eval_numpy(dag, ins)
        assert len(outs) == len(dag.outputs)
        for o in outs:
            assert o.shape == dag.shape
            assert np.all(np.isfinite(o))

        dag_int = FD.generate_dag(seed, exact_int=True)
        assert set(dag_int.ops_used()) <= set(FD.EXACT_INT_OPS)
        ins_i = FD.make_inputs(dag_int, dtype="float32")
        outs_i = FD.eval_numpy(dag_int, ins_i)
        for o in outs_i:
            assert np.all(o == np.round(o))


def test_mlx_jit_and_inductor_register_dag_cases():
    mlx_dags = [cid for cid, spec in mlx_jit.cases() if spec["kind"] == "dag"]
    ind_dags = [cid for cid, spec in inductor.cases() if spec["kind"] == "dag"]
    assert len(mlx_dags) >= 12
    assert len(ind_dags) >= 12


@pytest.mark.gpu
def test_live_fused_dags_reach_stage_a_and_b_for_mlx_and_inductor(tmp_path):
    """Generated fused Metal kernels from both `mx.compile` and Inductor-Metal reach Stage A
    (GPU replay) and Stage B (Lean AIR semantics) with 0 false-positive findings."""
    pytest.importorskip("mlx")
    pytest.importorskip("torch")
    from airlean.record.recorder import record
    from airlean.targets.driver import uniquify_kernel_names

    for lib in ("mlx", "torch"):
        rec = tmp_path / f"dag_{lib}.jsonl"
        argv = [sys.executable, "-m", "airlean.fuzz.fused_dag",
                "--lib", lib, "--count", "2", "--seed", "7", "--dtype", "float32", "--exact-int"]
        record(argv, str(rec), snapshot=True, timeout=180, check=True)
        ds = recording.read_dispatches(rec)
        compiled = [d for d in ds if d.source]
        assert compiled, f"{lib}: expected runtime-compiled fused Metal kernels in {len(ds)} dispatches"
        uniquify_kernel_names(compiled)
        only = {d.key() for d in compiled}
        res = analyze.run_pipeline(
            ds, str(rec),
            analyze.Options(gpu=True, sem=True, workers=1, gpu_workers=1, only=only, sem_time_limit=60),
        )
        assert res.stats.get("sem:analyzed", 0) > 0, f"{lib}: generated kernels did not reach Stage B: {res.stats}"
        assert (res.stats.get("gpu:ok", 0) + res.stats.get("gpu:validation", 0)) > 0, (
            f"{lib}: generated kernels did not reach Stage A: {res.stats}"
        )
        bugs = [f for f in res.findings if f.tier in (CONFIRMED, DEFINITE)]
        assert not bugs, f"{lib}: unexpected findings on clean fused DAGs: {bugs}"
