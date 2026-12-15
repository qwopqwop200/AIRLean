"""Stage A (airlean.gpucheck): the parallel validation phase with warm worker processes
gives the same results as the serial, fresh-process-per-replay path."""
from __future__ import annotations

import re

import pytest

pytestmark = pytest.mark.gpu

# MLX workloads with known bugs (airlean.workloads.mlx_known), recorded in one program: 18
# launches, 6 with validation reports (FFT, scan, conv), 2 duplicates; serial + parallel ~8 s
NAMES = ["fft_partial_threadgroup", "cumsum_sliced_axis", "shift_by_width",
         "conv1d_large_filter_input_grad"]


def _key(r):
    # the validation layer reports the first invalid access it sees; which thread that is
    # varies from run to run (also between two serial runs), so offsets are not compared
    return (r.dispatch.seq, r.status, r.inputs_exact,
            sorted((f.kind, f.tier, re.sub(r"\d+", "#", f.message)) for f in r.findings))


def test_parallel_validation_matches_serial(tmp_path):
    pytest.importorskip("mlx.core")
    from airlean.gpucheck import check_dispatches
    from airlean.record.recorder import record
    from airlean.workloads.mlx_known import PRELUDE, WORKLOADS
    code = dict((n, c) for n, _, c in WORKLOADS)
    ds = record(PRELUDE + "".join(code[n] for n in NAMES), tmp_path / "mlx.jsonl")
    serial = check_dispatches(ds, repeats=2, plain_isolate=False, workers=1)
    par = check_dispatches(ds, repeats=2, plain_isolate=False, workers=4)
    assert [_key(r) for r in par] == [_key(r) for r in serial]
    # the known MLX FFT out-of-bounds access is found either way
    assert any(f.details.get("source") == "gpu-validation" for r in par for f in r.findings)
