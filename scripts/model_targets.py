#!/usr/bin/env python3
"""Model-level targets (airlean/targets/models.py) under `airlean check`, one row per target.

    python scripts/model_targets.py [NAME ...] [--models DIR] [--workers N] [--sem-time-limit S]

Each target's model file is downloaded or made first (into --models; default a temporary folder,
deleted at the end), then the target's program is recorded and analysed by
`airlean check --json` with a temporary recording. The row printed per target:

  launches        launches recorded
  analysed_share  share of them the interpreter analysed (the launch itself, or an identical
                  launch whose data it did not check)
  exact_share     share whose every threadgroup was analysed on exact inputs (check's N of M)
  represented     launches identical to an analysed one (kernel, shape, arguments) whose data
                  were not checked: in a decode loop most launches repeat
  generated_inputs  launches analysed whole on inexact (generated) inputs
  exit            check's exit code
  notes           why check found the run untrustworthy or failed (exit 3 or 4)
  findings        CONFIRMED/DEFINITE findings as "tier kind kernel"

No-false-positive check: every target is a control. A CONFIRMED/DEFINITE finding fails the
run (exit 1) unless its target lists it in Target.known: adjudicated as a real bug (BUGS.md).
Exit 4 when a run failed, including a `check` run that was not trustworthy or failed (exit 3 or
4, or notes next to a finding, which wins check's exit code): such a target is not clean. Else 0.
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO))

from airlean.paths import OUT, VENVS, ggml_src  # noqa: E402
from airlean.targets.model_sweep import generate_sweep  # noqa: E402
from airlean.targets.models import TARGETS, Target, command, fetch  # noqa: E402


def row(doc: dict) -> dict:
    """The summary of one findings document (docs/schema/findings-v1.json)."""
    c = doc["coverage"]
    n = c["launches"]
    analysed = n - sum(c["not_analysed"].values())
    bugs = [f for f in doc["findings"] if f["tier"] in ("confirmed", "definite")]
    return {"launches": n, "analysed_share": round(analysed / n, 3) if n else 0.0,
            "exact_share": round(c["full"] / n, 3) if n else 0.0, "represented": c["represented"],
            "generated_inputs": c["generated_inputs"], "exit": doc["exit_code"], "notes": doc["notes"],
            "not_analysed": c["not_analysed"],
            "findings": sorted({f"{f['tier']} {f['kind']} {f['kernel']}" for f in bugs})}


def source(runtime: str) -> Path:
    """The checkout of a llama or whisper target's program."""
    if runtime == "whisper":
        return Path(os.environ.get("AIRLEAN_WHISPER_SRC") or OUT / "build" / "whisper.cpp-v1.9.6")
    return ggml_src()


def check(name: str, t: Target, models: Path, work: Path, a, *, sweep: bool = False) -> dict:
    if t.source:
        fetch(t, models, ggml_src(), VENVS)
    js = work / f"{name}.json"
    cmd = [sys.executable, "-c", t.program] if sweep else command(t, models, source(t.runtime), VENVS)
    argv = [sys.executable, "-m", "airlean.cli", "check", "-q", "--out", str(work / f"{name}.jsonl"),
            "--json", str(js), "--workers", str(a.workers), "--sem-time-limit", str(a.sem_time_limit),
            "--", *cmd]
    p = subprocess.run(argv, cwd=work, capture_output=True, text=True, errors="replace",
                       env=dict(os.environ, PYTHONPATH=str(REPO)))
    if not js.exists():
        raise RuntimeError(f"airlean check exit {p.returncode}: {p.stderr[-600:]}")
    return row(json.loads(js.read_text()))


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("names", nargs="*", help=f"targets (default all): {', '.join(TARGETS)}")
    ap.add_argument("--models", help="folder of the GGUF files (kept; default: a temporary one)")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--sem-time-limit", type=float, default=60)
    ap.add_argument("--sweep", type=int, default=0,
                    help="also run N random-weight tile-remainder sweep models (airlean.targets.model_sweep)")
    ap.add_argument("--sweep-seed", type=int, default=0, help="RNG seed for --sweep")
    ap.add_argument("--sweep-only", action="store_true", help="run only --sweep models, not the fixed targets")
    a = ap.parse_args(argv)
    bad = [n for n in a.names if n not in TARGETS]
    if bad:
        ap.error(f"unknown target(s) {', '.join(bad)}; valid: {', '.join(TARGETS)}")
    work = Path(tempfile.mkdtemp(prefix="airlean-models-"))
    models = Path(a.models) if a.models else work / "models"
    plan: list[tuple[str, Target, bool]] = []
    if not a.sweep_only:
        for name in a.names or list(TARGETS):
            plan.append((name, TARGETS[name], False))
    if a.sweep > 0:
        for spec in generate_sweep(a.sweep, seed=a.sweep_seed):
            plan.append((spec.name, spec.as_target(), True))
    unexpected, failed = 0, []
    try:
        for name, t, is_sweep in plan:
            t0 = time.time()
            try:
                r = check(name, t, models, work, a, sweep=is_sweep)
            except Exception as e:  # noqa: BLE001 - reported; the other targets go on
                failed.append(name)
                print(f"{name}: FAILED: {type(e).__name__}: {str(e)[-600:]}", flush=True)
                continue
            new = [f for f in r["findings"] if f not in t.known]
            unexpected += len(new)
            print(f"{name}: {json.dumps(r)} ({time.time() - t0:.0f} s)"
                  + (f"\n  UNEXPECTED (adjudicate): {new}" if new else ""), flush=True)
            if r["exit"] not in (0, 1) or r["notes"]:   # untrusted run or tool failure: not clean
                failed.append(name)
                print(f"{name}: FAILED: check exit {r['exit']}: {'; '.join(r['notes'])}", flush=True)
    finally:
        shutil.rmtree(work, ignore_errors=True)     # recordings, and models unless --models
    return 1 if unexpected else 4 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
