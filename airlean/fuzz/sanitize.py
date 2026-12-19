"""Run fuzzer-generated edge cases under the recorder and analyse them with both stages
(`airlean dev fuzzsan`).

The value-comparing fuzzer misses undefined behaviour that does not change the output (an
out-of-bounds read whose value is masked, a race that happens to resolve correctly). This runs
the same bug-prone inputs (tile/threadgroup boundary sizes, partial tiles, non-contiguous views,
special values) under the dispatch recorder, then hands the launches to the GPU-validation and
AIR-interpreter stages.

Recordings: out/recordings/fuzzsan/<lib>-<version>/<op>.jsonl
Findings:   out/results/fuzzsan/<lib>-<version>/<op>.findings.jsonl
An unknown --ops name is a usage error (exit 2); an op whose recording failed is a tool failure
(exit 4).
"""
from __future__ import annotations

import subprocess
import sys
import time
from pathlib import Path

from airlean.errors import RunStatus, ToolError, check_names
from airlean.paths import REPO, recordings, results

CHILD = r'''
import sys, json, ctypes, numpy as np
sys.path.insert(0, {repo!r})
from airlean.fuzz import ops, gen, core
spec = ops.get({lib!r}, {op!r})
mark = ctypes.CDLL(None).mtlrec_mark
rng = np.random.default_rng({seed})
done = []
for i in range({n}):
    ctx = gen.Ctx(rng, {lib!r})
    try:
        case = spec.gen(ctx)
    except Exception:
        continue
    if case.nbytes() > (256 << 20):
        continue
    label = f"case{{i}}"
    if {lib!r} == "mlx":
        import mlx.core as mx; mx.synchronize()
    else:
        import torch; torch.mps.synchronize()
    mark(label.encode())
    try:
        core.run_device(spec, case, "gpu")
        ok = True
    except Exception as e:
        ok = False
    done.append((label, case.describe(), ok))
print("CASES " + json.dumps(done))
'''


def run(lib: str, *, python: str | None = None, ops: str = "", cases: int = 12, seed: int = 0,
        gpu: bool = True, workers: int = 8, symb: bool = False,
        triage: bool = False) -> tuple[list, RunStatus]:
    """Returns the CONFIRMED/DEFINITE findings over all ops and the status."""
    from airlean.analyze import Options, run_pipeline, write_findings
    from airlean.fuzz import ops as fops
    from airlean.fuzz.triage import known_kernel_bug
    from airlean.record.recorder import marks, record

    names = [n for (l, n) in fops.registry() if l == lib]
    wanted = [o for o in ops.split(",") if o]
    check_names(f"op for {lib}", wanted, set(names))
    if wanted:
        names = [n for n in names if n in wanted]
    py = python or sys.executable
    p = subprocess.run([py, "-c", f"import {'mlx.core as m' if lib == 'mlx' else 'torch as m'};"
                        f"print(m.__version__)"], capture_output=True, text=True)
    ver = p.stdout.strip()
    if p.returncode or not ver:
        raise ToolError(f"{py} cannot import {lib}: {p.stderr.strip()[-300:]}")
    rec_dir = recordings("fuzzsan", f"{lib}-{ver}")
    res_dir = results("fuzzsan", f"{lib}-{ver}")
    rec_dir.mkdir(parents=True, exist_ok=True)
    res_dir.mkdir(parents=True, exist_ok=True)
    total, status = [], RunStatus()
    for op in names:
        t0 = time.time()
        rec = rec_dir / f"{op}.jsonl"
        code = CHILD.format(repo=str(REPO), lib=lib, op=op, seed=seed, n=cases)
        try:
            ds = record([py, "-c", code], rec, snapshot=True, snapshot_max=32 << 20,
                        dedupe_n=2, check=False, timeout=900)
        except Exception as e:  # noqa: BLE001
            print(f"{op}: record failed: {str(e)[-200:]}", flush=True)
            status.tool_failures.append(f"{op} could not be recorded")
            continue
        if not ds:
            print(f"{op}: no dispatches recorded", flush=True)
            continue
        mk = sorted(marks(rec).items(), key=lambda kv: kv[1])
        for d in ds:   # attach the case label to each dispatch (origin) using the markers
            lab = None
            for label, key in mk:
                if key[:2] == d.key()[:2] and d.seq >= key[2]:
                    lab = label
            d.origin = f"fuzzsan:{lib}-{ver}:{op}:{lab} " + d.origin
        res = run_pipeline(ds, rec, Options(gpu=gpu, repeats=2, sem_time_limit=60, workers=workers,
                                            symb=symb, triage=triage))
        write_findings(Path(res_dir / f"{op}.findings.jsonl"), res)
        status.tool_failures += [f"{op}: {x}" for x in res.status.tool_failures]
        status.untrusted += [f"{op}: {x}" for x in res.status.untrusted]
        bugs = res.bugs()
        total += bugs
        print(f"{op}: {len(ds)} dispatches, {len({d.kernel for d in ds})} kernels, "
              f"{len(bugs)} bug findings, {time.time() - t0:.0f}s  {dict(res.stats)}", flush=True)
        for f in bugs:
            kn = known_kernel_bug(lib, op, f)
            kn = f" known: {kn[0]}" if kn else ""
            print(f"   [{f.tier}{kn}] {f.kind} {f.kernel} line={f.line}: {f.message[:150]}  "
                  f"<{f.dispatch_origin[:80]}>", flush=True)
    print(f"TOTAL bug findings: {len(total)}")
    return total, status
