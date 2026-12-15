"""Replay the recorded dispatches of head_replay_snippet.py (MLX 0.32.5) on the GPU with exact inputs,
once with the shipped 0.32.5 metallib and once with MLX main's AIR (out/air/mlx-head; commit in
out/air/mlx-head/COMMIT), and compare each scan's output buffer with the numpy reference.
Kernel signatures of contig_scan / strided_scan are identical in 0.32.5 and main (scan.cpp is
byte-identical), so the host-side launches are valid for both.

Run from the repo root:  .venv/bin/python triage/mlx-scan-exclusive-inplace/head_replay.py
"""
import sys
import tempfile
from pathlib import Path

import numpy as np

from airlean.gpucheck import check_dispatches
from airlean.pipeline import AirIndex
from airlean.record.recorder import record

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from head_replay_snippet import CASES, make  # noqa: E402


def expected(op, dt, shape, axis, rev, i):
    """numpy reference of the exclusive scan of make(dt, shape, i)[:, ::2]."""
    x = make(dt, shape, i, op)[:, ::2]
    if rev:
        x = np.flip(x, axis)
    n = x.shape[axis]
    init = {"cumsum": 0, "cumprod": 1, "cummax": np.iinfo(dt).min}[op]
    f = {"cumsum": np.cumsum, "cumprod": np.cumprod, "cummax": np.maximum.accumulate}[op]
    with np.errstate(over="ignore"):
        inc = f(x, axis=axis).astype(dt)
    ex = np.concatenate([np.full_like(np.take(inc, [0], axis), init), np.take(inc, range(n - 1), axis)], axis)
    return np.flip(ex, axis) if rev else ex


with tempfile.TemporaryDirectory() as td:
    ds = record(["out/venvs/mlx0325/bin/python", str(HERE / "head_replay_snippet.py")],
                Path(td) / "rec.jsonl", snapshot=True, check=False)
    ds = [d for d in ds if d.library_path and "mlx.metallib" in str(d.library_path)]
    head = AirIndex([Path("out/air/mlx-head/ll")])
    commit = Path("out/air/mlx-head/COMMIT").read_text().strip()
    scans = [d for d in sorted(ds, key=lambda d: d.seq) if "scan" in d.kernel]
    assert len(scans) == len(CASES), [d.kernel for d in scans]
    for tag, cf in (("shipped 0.32.5", None),
                    (f"main {commit}", lambda d: (str(head.find(d.kernel)) if head.find(d.kernel) else None))):
        res = {r.dispatch.seq: r for r in check_dispatches(ds, validate=False, dedupe=False,
                                                         code_for=cf, keep_outputs=True)}
        for i, (d, case) in enumerate(zip(scans, CASES)):
            op, dt, shape, axis, rev = case
            shape = (shape[0], shape[1] // 2)
            r = res[d.seq]
            got = np.frombuffer(r.outputs[1], dtype=dt)[:np.prod(shape)].reshape(shape)
            exp = expected(op, dt, case[2], axis, rev, i)
            nbad = int((got != exp).sum())
            print(f"{tag:22s} {d.kernel:45s} status={r.status} exact_inputs={r.inputs_exact} "
                  f"wrong={nbad}/{exp.size}")
