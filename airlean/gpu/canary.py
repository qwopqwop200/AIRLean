"""Per-run canaries: every `check` / `analyze` run with the GPU
on checks that its checks still fire.

  * Validation canary: an out-of-bounds kernel replayed through stage A's validation worker
    must give a CONFIRMED oob-write, and its in-bounds twin nothing. What it guards against is
    the Metal validation layer silently not running (environment variables, an OS update): stage
    A would then report every launch as clean.
  * Ordering canary: a racy pair (writer then reader of one untracked buffer in a concurrent
    encoder, no barrier) on a synthetic ordering trace must give a DEFINITE dispatch-race from
    the ordering checker's normal path (airlean.hazard, interpreter access sets), and its twin
    with a buffer barrier between the two nothing. It checks the checker, so it needs no GPU.

A missed canary or a firing twin is a tool failure (exit 4), never a clean run.
AIRLEAN_CANARY_BREAK=validation starts the canary's validation worker without the validation
layer, to test that path.
"""
from __future__ import annotations

import json
import os
import tempfile
from pathlib import Path

from airlean.dispatch import CONFIRMED, DEFINITE, BufferBinding, Dispatch

SRC = (Path(__file__).with_name("canary.metal")).read_text()
BREAK_ENV = "AIRLEAN_CANARY_BREAK"
N = 32                      # threads of each canary launch; buffers hold N uints
PID = 1


def _launch(kernel: str, seq: int = 0, bufs=("A",)) -> Dispatch:
    return Dispatch(kernel=kernel, library_kind="source", source=SRC, origin=f"rec:pid={PID}",
                    seq=seq, command_buffer=1, dispatch_kind="threads", grid=(N, 1, 1),
                    threads_per_threadgroup=(N, 1, 1),
                    buffers=[BufferBinding(index=i, length=4 * N, data=bytes(4 * N), data_valid=True,
                                           buffer_id=b, alloc_length=4 * N)
                             for i, b in enumerate(bufs)])


def validation_failures(timeout_s: float = 60) -> list:
    """Run the in-bounds twin and OOB write, OOB read, and threadgroup OOB canaries under GPU
    validation; one message per missed check."""
    from airlean.gpu.check import ValidationWorker, validation_findings
    w = ValidationWorker(validation=os.environ.get(BREAK_ENV) != "validation")
    out = []
    # Run the in-bounds twin first so a late layer report cannot land in its replay.
    cases = (
        ("canary_inb", ("A",), None, "", ""),
        ("canary_oob", ("A",), "oob-write", "device", "an out-of-bounds write"),
        ("canary_oob_read", ("A", "B"), "oob-read", "device", "an out-of-bounds read"),
        ("canary_tg_oob", ("A",), "oob-write", "threadgroup", "a threadgroup out-of-bounds write"),
        ("canary_tg_oob_read", ("A",), "oob-read", "threadgroup", "a threadgroup out-of-bounds read"),
    )
    try:
        for kernel, bufs, want_kind, want_space, label in cases:
            d = _launch(kernel, bufs=bufs)
            val = w.run(d, timeout_s=timeout_s)
            fs = validation_findings(d, val, exact=True)
            if want_kind is not None:
                hit = any(
                    f.kind == want_kind and f.tier == CONFIRMED
                    and (not want_space or want_space in (f.address or ""))
                    for f in fs
                )
                if not hit:
                    why = f"replay status {val.status}" + (f": {val.error[:200]}" if val.error else "")
                    out.append(f"the GPU validation canary ({label}) was not CONFIRMED "
                               f"({why}); the Metal validation layer may not be running, so stage A "
                               f"cannot be trusted")
            elif fs or val.status != "ok":
                out.append(f"the in-bounds twin of the GPU validation canary gave replay status "
                           f"{val.status} and {len(fs)} finding(s)")
    finally:
        w.close()
    return out


def _trace(barrier: bool) -> tuple:
    """Events and dispatches of canary_writer(X) then canary_reader(X -> Y) in one concurrent
    encoder of untracked buffers (format: docs/usage.md)."""
    ev = []

    def e(**kw):
        ev.append(dict(kw, n=len(ev), pid=PID))
    for uid, b in ((1, "X"), (2, "Y")):
        e(ev="buffer", buf=b, uid=uid, len=4 * N, storage=0, heap=False, hazard="untracked")
    e(ev="cb", cb=1, q=100, unretained=1)
    e(ev="enc", enc=10, cb=1, kind="compute", concurrent=True)
    ds = [_launch("canary_writer", 0, ("X",)), _launch("canary_reader", 1, ("X", "Y"))]
    pso = {"max_threads": 1024, "exec_width": 32, "static_tg": 0}
    e(ev="dispatch", seq=0, enc=10, cb=1, bufs=[["X", 1]], pso=pso)
    if barrier:
        e(ev="barrier", enc=10, cb=1, scope=1)          # MTLBarrierScopeBuffers
    e(ev="dispatch", seq=1, enc=10, cb=1, bufs=[["X", 1], ["Y", 2]], pso=pso)
    e(ev="end", enc=10, cb=1)
    e(ev="commit", cb=1)
    e(ev="complete", cb=1, status=4)
    return ev, ds


def ordering_checks() -> list:
    """Run the racy pair and its barrier twin through the ordering checker, in this process;
    one message per missed check."""
    from airlean import hazard
    out = []
    with tempfile.TemporaryDirectory(prefix="airlean-canary-") as td:
        for barrier in (False, True):
            ev, ds = _trace(barrier)
            rec = Path(td) / f"canary{int(barrier)}.jsonl"
            rec.write_text("".join(d.to_json() + "\n" for d in ds))
            hazard.events_path(rec).write_text("".join(json.dumps(x) + "\n" for x in ev))
            fs = [f for f in hazard.check_recording(rec, ds, sem=True, gpu=False)
                  if f.kind == "dispatch-race"]
            if not barrier and not any(f.tier == DEFINITE for f in fs):
                got = ", ".join(f.tier for f in fs) or "nothing"
                out.append(f"the ordering canary (two launches racing in a concurrent encoder) was "
                           f"not DEFINITE (got {got}); the inter-dispatch checker cannot be trusted")
            elif barrier and fs:
                out.append(f"the barrier twin of the ordering canary gave {len(fs)} dispatch-race "
                           f"finding(s)")
    return out


def ordering_failures(timeout_s: float = 300) -> list:
    """ordering_checks() in a child process: it overlaps the analysis and keeps the
    interpreter out of the analysing process's threads."""
    import subprocess
    import sys

    from airlean.gpu.runner import worker_env
    r = subprocess.run([sys.executable, "-m", "airlean.gpu.canary"], capture_output=True, text=True,
                       env=worker_env(), timeout=timeout_s)
    if r.returncode != 0:
        raise RuntimeError(f"exit {r.returncode}: {r.stderr.strip()[-300:]}")
    return json.loads(r.stdout.splitlines()[-1])


def _guarded(fn, what: str) -> list:
    try:
        return fn()
    except Exception as e:  # noqa: BLE001 - a canary that cannot run is a missed canary
        return [f"the {what} canary could not run: {type(e).__name__}: {e}"[:400]]


def stageb_failures(timeout_s: float = 60.0) -> list[str]:
    """Run `canary_oob` and its in-bounds twin `canary_inb` through the Lean Stage B evaluator
    (`leaneval`): `canary_oob` must produce a DEFINITE `oob-write` and `canary_inb` no findings."""
    if os.environ.get(BREAK_ENV) == "stageb":
        return ["the Stage B evaluator canary (an out-of-bounds write) was not DEFINITE (broken via env)"]
    from airlean.air.compile import compile_metal
    from airlean.engine.runopts import SemOptions
    from airlean.lean import stageb as leanstageb

    ll = compile_metal(text=SRC)
    opt = SemOptions(time_limit=timeout_s, fills=(), tg_extra_time=0.0, tg_threads=1)
    out: list[str] = []
    res_oob = leanstageb.run_dispatch(str(ll), _launch("canary_oob"), options=opt)
    hit = any(f.kind == "oob-write" and f.tier == DEFINITE for f in res_oob.findings)
    if not hit:
        why = res_oob.unsupported or ", ".join(f"{f.kind}:{f.tier}" for f in res_oob.findings) or "nothing"
        out.append(f"the Stage B evaluator canary (an out-of-bounds write) was not DEFINITE (got {why})")
    res_inb = leanstageb.run_dispatch(str(ll), _launch("canary_inb"), options=opt)
    if res_inb.findings or res_inb.unsupported:
        out.append(
            f"the in-bounds twin of the Stage B evaluator canary gave {len(res_inb.findings)} finding(s)"
            + (f" ({res_inb.unsupported})" if res_inb.unsupported else "")
        )
    return out


def start(ordering: bool = True, *, stageb: bool = False) -> list:
    """Start the canaries in background threads (they wait on child processes, so they overlap
    the analysis); returns their futures, for failures(). ordering=False: only the validation
    canary (the run does not use the ordering checker's DEFINITE path)."""
    import concurrent.futures as cf
    ex = cf.ThreadPoolExecutor(3 if stageb else 2, thread_name_prefix="airlean-canary")
    started = [ex.submit(_guarded, validation_failures, "GPU validation")]
    if ordering:
        started.append(ex.submit(_guarded, ordering_failures, "ordering"))
    if stageb:
        started.append(ex.submit(_guarded, stageb_failures, "Stage B evaluator"))
    ex.shutdown(wait=False)
    return started


def failures(started: list) -> list:
    """Wait for the canaries start() started; their failure messages."""
    return [m for f in started for m in f.result()]


if __name__ == "__main__":
    print(json.dumps(ordering_checks()))
