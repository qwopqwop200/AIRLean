"""`airlean dev hunt`: AIRLean on new library releases.

  builds.py    `hunt fetch`: one immutable venv per (library, version, commit) under out/venvs/hunt/,
               a private uv cache and a disk budget with least-recently-used eviction
  store.py     the observation database (out/results/hunt/hunt.sqlite) and cross-version fingerprints
  verify.py    `hunt verify` (each open BUGS.md repro on each build) and `hunt bisect` (over nightlies)
  diff.py      `hunt diff OLD NEW`: the fuzz corpus (and bench cases) replayed on two builds
  report.py    `hunt report`: a private static HTML page from the database
  schedule.py  `hunt run`: fetch the newest builds, verify, diff, report, under the GPU lock

Nothing here makes a finding. A repro result or a changed verdict is a label or a lead for a
person to check; BUGS.md stays hand-written.

This file holds what every GPU job of the package shares: the GPU lock and the idle wait.
"""
from __future__ import annotations

import contextlib
import fcntl
import os
import time
from pathlib import Path

from airlean.paths import VENVS

LOCK_ENV = "AIRLEAN_GPU_LOCK"          # the lock file; default out/venvs/hunt/gpu.lock
IDLE_ENV = "AIRLEAN_IDLE_LOAD"         # "idle": 1-minute load below this (default: a quarter of the cores)
HELD_ENV = "AIRLEAN_GPU_LOCK_HELD"     # set by a parent process that holds the lock for its children
_held = 0                              # nesting depth of gpu_lock in this process


def lock_path() -> Path:
    return Path(os.environ.get(LOCK_ENV) or VENVS / "hunt" / "gpu.lock")


@contextlib.contextmanager
def gpu_lock():
    """Hold the GPU lock (flock, the same lock as `lockf FILE command`): one GPU job at a time
    across processes. Nested use in one process, or in a child of a process that holds it and set
    $AIRLEAN_GPU_LOCK_HELD (scripts/scheduled.py), does not lock twice."""
    global _held
    if _held or os.environ.get(HELD_ENV):
        _held += 1
        try:
            yield
        finally:
            _held -= 1
        return
    p = lock_path()
    p.parent.mkdir(parents=True, exist_ok=True)
    with open(p, "a") as f:
        try:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print(f"hunt: waiting for the GPU lock {p}", flush=True)
            fcntl.flock(f, fcntl.LOCK_EX)
        _held = 1
        try:
            yield
        finally:
            _held = 0
            fcntl.flock(f, fcntl.LOCK_UN)


def idle_load() -> float:
    v = os.environ.get(IDLE_ENV)
    return float(v) if v else (os.cpu_count() or 4) / 4


def wait_idle(timeout: float = 3600.0, poll: float = 30.0) -> float | None:
    """Wait until the 1-minute load is below idle_load(); the load then, or None after `timeout`."""
    from airlean.engine import loadwait
    end = time.time() + timeout
    while True:
        load = loadwait.load1()
        if load < idle_load():
            return load
        if time.time() >= end:
            return None
        time.sleep(poll)
