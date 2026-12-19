"""Device-wide synchronisation patterns on the GPU (docs/apple-gpu.md 2, change C1).

Runs the kernels of tests/kernels/sem_sync.metal that synchronise threadgroups through atomics
(decoupled look-back scan, split-K semaphore, "last block" reductions), each with a correct
ordering (release/acquire, device-scope fences) and with relaxed atomics only, many times on
many threadgroups, and counts wrong results. A correct variant must never be wrong; a wrong
result of a relaxed variant shows that the race the interpreter reports is observable.
"""
from __future__ import annotations

from pathlib import Path

import numpy as np

from eval.research.harness import gpu

SRC = (Path(__file__).resolve().parents[2] / "tests/kernels/sem_sync.metal").read_text()
rng = np.random.default_rng(99)


def _scan(kernel, ntg, reps):
    g = gpu()
    wrong_runs = wrong_elems = 0
    status = "ok"
    for _ in range(reps):
        x = rng.integers(0, 100, ntg * 32).astype(np.int32)
        r = g.run(SRC, kernel, (ntg,), (32,),
                  [x, np.zeros(ntg, np.int32), np.zeros(ntg * 32, np.int32),
                   np.zeros(ntg, np.int32), np.zeros(ntg, np.int32)],
                  kind="threadgroups", std="4.1", timeout=30)
        if not r.ok:
            status = f"{r.status}: {r.error[:200]}"
            break
        bad = int((r.bufs[2] != np.cumsum(x)).sum())
        wrong_elems += bad
        wrong_runs += bad > 0
    return {"status": status, "runs": reps, "threadgroups": ntg, "wrong_runs": wrong_runs,
            "wrong_elements": wrong_elems}


def _splitk(kernel, ntg, reps):
    g = gpu()
    wrong_runs = wrong_elems = 0
    status = "ok"
    for _ in range(reps):
        p = rng.integers(0, 1000, ntg * 32).astype(np.int32)
        r = g.run(SRC, kernel, (ntg,), (32,),
                  [p, np.zeros(1, np.int32), np.zeros(32, np.int32)],
                  kind="threadgroups", std="4.1", timeout=30)
        if not r.ok:
            status = f"{r.status}: {r.error[:200]}"
            break
        bad = int((r.bufs[2] != p.reshape(ntg, 32).sum(0)).sum())
        wrong_elems += bad
        wrong_runs += bad > 0
    return {"status": status, "runs": reps, "threadgroups": ntg, "wrong_runs": wrong_runs,
            "wrong_elements": wrong_elems}


def _last_block(kernel, ntg, reps, wide):
    g = gpu()
    wrong = 0
    status = "ok"
    for _ in range(reps):
        r = g.run(SRC, kernel, (ntg,), (32,),
                  [np.zeros(ntg * 32, np.int32), np.zeros(1, np.int32), np.zeros(32, np.int32)],
                  kind="threadgroups", std="4.1", timeout=30)
        if not r.ok:
            status = f"{r.status}: {r.error[:200]}"
            break
        want = ntg * (ntg + 1) // 2
        o = r.bufs[2] if wide else r.bufs[2][:1]
        wrong += int((o != want).any())
    return {"status": status, "runs": reps, "threadgroups": ntg, "wrong_runs": wrong}


def run_all(reps=200):
    out = {}
    for k in ("dlb_scan_relacq", "dlb_scan_fence", "dlb_scan_relaxed"):
        out[k] = _scan(k, 512, reps)
    for k in ("splitk_relacq", "splitk_fence", "splitk_relaxed", "splitk_tgfence"):
        out[k] = _splitk(k, 256, reps)
    for k in ("last_block_sum", "last_block_sum_acqrel", "last_block_sum_relaxed"):
        out[k] = _last_block(k, 1024, reps, False)
    out["last_block_wide"] = _last_block("last_block_wide", 1024, reps, True)
    return out


if __name__ == "__main__":
    import json
    print(json.dumps(run_all(), indent=1))
