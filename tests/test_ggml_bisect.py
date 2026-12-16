"""Tests for ggml CPU (-ngl 0) vs Metal layer and per-op bisection (#62 / B13)."""
from __future__ import annotations

from pathlib import Path

import numpy as np
import pytest

from airlean.paths import OUT, ggml_src
from airlean.targets import ggml_bisect as GB


def test_bisect_first_diverging_monotone_and_isolated():
    calls = []

    def mon(k):
        calls.append(k)
        return k >= 37

    assert GB.bisect_first_diverging(100, mon) == 37
    # Binary search uses O(log N) probes, not linear 100
    assert len(calls) <= 10

    assert GB.bisect_first_diverging(50, lambda k: False) is None
    assert GB.bisect_first_diverging(50, lambda k: True) == 0
    # Isolated mid-graph divergence that later cancels at n-1 is still found
    assert GB.bisect_first_diverging(20, lambda k: k == 7) == 7


def test_compare_arrays_and_align_nodes():
    a = np.array([1.0, 2.0, -3.0], dtype=np.float32)
    b = a + np.float32(1e-4)
    div, met = GB.compare_arrays(a, b, atol=1e-2, rtol=1e-2)
    assert div is False and met["n_bad"] == 0

    c = a.copy()
    c[1] += 2.0
    div2, met2 = GB.compare_arrays(a, c, atol=1e-2, rtol=1e-2)
    assert div2 is True and met2["n_bad"] == 1

    cpu = [
        {"idx": 0, "name": "inp", "op": "GET_ROWS", "ne": [64, 5, 1, 1]},
        {"idx": 1, "name": "cpu_copy", "op": "CPY", "ne": [64, 5, 1, 1]},
        {"idx": 2, "name": "norm-0", "op": "RMS_NORM", "ne": [64, 5, 1, 1]},
        {"idx": 3, "name": "Qcur-0", "op": "ROPE", "ne": [8, 8, 5, 1]},
    ]
    gpu = [
        {"idx": 0, "name": "inp", "op": "GET_ROWS", "ne": [64, 5, 1, 1]},
        {"idx": 1, "name": "norm-0", "op": "RMS_NORM", "ne": [64, 5, 1, 1]},
        {"idx": 2, "name": "gpu_aux", "op": "CONT", "ne": [64, 5, 1, 1]},
        {"idx": 3, "name": "Qcur-0", "op": "ROPE", "ne": [8, 8, 5, 1]},
    ]
    aligned = GB.align_nodes(cpu, gpu)
    assert [(x["name"], y["name"]) for x, y in aligned] == [
        ("inp", "inp"), ("norm-0", "norm-0"), ("Qcur-0", "Qcur-0"),
    ]


@pytest.mark.gpu
def test_live_ggml_bisect_clean_and_mutated_op_stage_d(tmp_path):
    """Live ggml CPU vs Metal bisection on stories260K.gguf:
    - clean build reports status='clean';
    - mutated ROPE op pinpoints ROPE as first diverging op and hands off its Metal dispatch to Stage D;
    - mutated RMS_NORM op pinpoints RMS_NORM as first diverging op."""
    src = ggml_src()
    build = src / "build"
    model = OUT / "targets" / "llamacpp" / "models" / "stories260K.gguf"
    if not (src.is_dir() and build.is_dir() and model.is_file()):
        pytest.skip("local llama.cpp build or stories260K.gguf not present")

    clean = GB.bisect_model(src, build, model, run_stage_d=False, workdir=tmp_path / "clean")
    assert clean["status"] == "clean", clean

    mut_rope = GB.bisect_model(src, build, model, corrupt_op="ROPE", run_stage_d=True,
                               workdir=tmp_path / "mut_rope")
    assert mut_rope["status"] == "diverged"
    assert mut_rope["first_diverging_layer"] == 1
    assert mut_rope["first_diverging_op"]["op"] == "ROPE"
    sd = mut_rope["stage_d"]
    assert sd["bracketed"] >= 1
    assert any("rope" in x["kernel"].lower() for x in sd["stage_d"])
    assert sd["stage_d"][0]["status"] == "compared"

    mut_norm = GB.bisect_model(src, build, model, corrupt_op="RMS_NORM", run_stage_d=False,
                               workdir=tmp_path / "mut_norm")
    assert mut_norm["status"] == "diverged"
    assert mut_norm["first_diverging_op"]["op"] == "RMS_NORM"
