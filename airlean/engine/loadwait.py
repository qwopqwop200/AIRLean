"""The one load limit of AIRLean's long runs (docs/usage.md, "Environment variables").

The bench, the GPU gate, the ledger, the false-positive sweep, airsmith, the coverage scan, the
fuzz children (large-stride probes, boundary rows) and the llama.cpp builds of bench_hist wait
before each unit of work while the 1-minute load average is above $AIRLEAN_MAX_LOAD. Unset, empty
or 0: no waiting. Their `--max-load L` sets the variable, so the child processes they start wait
on the same limit."""
from __future__ import annotations

import math
import os
import time

ENV = "AIRLEAN_MAX_LOAD"
HELP = (f"wait (before each case or run) while the 1-minute load average is above this; sets ${ENV} "
        f"for the child processes (default: ${ENV}; unset or 0 = no waiting)")


def limit() -> float:
    """$AIRLEAN_MAX_LOAD; 0 when unset, empty, or invalid."""
    raw = (os.environ.get(ENV) or "").strip()
    if not raw:
        return 0.0
    try:
        val = float(raw)
    except ValueError:
        return 0.0
    if not math.isfinite(val) or val <= 0.0:
        return 0.0
    return val


def set_limit(value: float | None) -> None:
    """A command's --max-load: the limit of this process and its children (None: keep $ENV)."""
    if value is not None:
        os.environ[ENV] = f"{value:g}"


def load1() -> float:
    try:
        return os.getloadavg()[0]
    except OSError:
        return 0.0


def wait(poll: float = 30.0, deadline: float = math.inf) -> None:
    """Sleep while the 1-minute load is above limit(), until `deadline` (a time.time() value)."""
    while (m := limit()) and load1() > m and time.time() < deadline:
        time.sleep(poll)
