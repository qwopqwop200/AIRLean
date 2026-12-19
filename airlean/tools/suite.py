"""Record a library's own test suite under the recorder, and analyse the recordings
(`airlean dev suite record|analyze`).

A library's tests are a cheap source of many realistic launch configurations.
  record:  out/recordings/suite/<lib>[-<tag>]/<test>.jsonl   (one process per test file)
  analyze: out/results/suite/<lib>[-<tag>]/<test>.findings.jsonl
Both return a RunStatus: a test file that could not be recorded is a tool failure (exit 4).
"""
from __future__ import annotations

import json
import os
import sys
import time
from collections import Counter
from pathlib import Path

from airlean.errors import RunStatus, ToolError, UsageError, check_names
from airlean.paths import corpus, recordings, results


def default_tests_dir(lib: str) -> Path:
    if lib == "mlx":
        return corpus("mlx", "python", "tests")
    if lib == "torch":
        return corpus("torch-tests")
    raise UsageError(f"unknown library {lib!r} (mlx or torch)")


def record_suite(lib: str, tests: list, *, python: str | None = None, tests_dir: str | None = None,
                 tag: str = "", k: str | None = None, snapshot_max: int = 8 << 20,
                 timeout: float = 3600) -> tuple[list, RunStatus]:
    """(recordings written, status)."""
    from airlean.record.recorder import record
    py = python or sys.executable
    tdir = Path(tests_dir) if tests_dir else default_tests_dir(lib)
    if not tdir.is_dir():
        if tests_dir:
            raise UsageError(f"--tests-dir {tdir}: not a directory")
        raise ToolError(f"test directory {tdir} not found; pass --tests-dir or fetch the library "
                        f"sources (see docs/usage.md)")
    tests = [t[:-3] if t.endswith(".py") else t for t in tests]
    check_names(f"test file in {tdir}", tests, {p.stem for p in tdir.glob("*.py")},
                match=lambda t: (tdir / f"{t}.py").is_file())
    out = recordings("suite", lib + (f"-{tag}" if tag else ""))
    out.mkdir(parents=True, exist_ok=True)
    paths, status = [], RunStatus()
    for t in tests:
        t0 = time.time()
        p = out / f"{t}.jsonl"
        # -c /dev/null: the library's tests must not pick up AIRLean's own pytest config
        # (pyproject addopts --strict-markers rejects their markers)
        argv = [py, "-m", "pytest", "-q", "-p", "no:cacheprovider", "-c", os.devnull,
                "--rootdir", str(tdir), str(tdir / f"{t}.py")]
        if k:
            argv += ["-k", k]
        try:
            ds = record(argv, p, snapshot=True, snapshot_max=snapshot_max, dedupe_n=2,
                        timeout=timeout, cwd=str(tdir), check=False)
            print(f"{t}: {len(ds)} dispatches, {len({d.kernel for d in ds})} kernels, "
                  f"{time.time() - t0:.0f}s -> {p}", flush=True)
            paths.append(p)
        except Exception as e:  # noqa: BLE001
            print(f"{t}: FAILED {e}", flush=True)
            status.tool_failures.append(f"{t} could not be recorded")
    return paths, status


def findings_path(recording: Path) -> Path:
    """out/results/suite/<group>/<name>.findings.jsonl for a recording under
    out/recordings/suite/<group>/ (or anywhere else: results/suite/<parent dir name>/)."""
    stem = recording.name[:-len(".jsonl")] if recording.name.endswith(".jsonl") else recording.name
    return results("suite", recording.parent.name, stem + ".findings.jsonl")


def analyze_suite(files: list, *, gpu: bool = True, sem: bool = True, repeats: int = 3,
                  sem_time_limit: float = 60, workers: int = 8, symb: bool = False,
                  triage: bool = False, hazard: bool = True) -> tuple[list, RunStatus]:
    """(CONFIRMED/DEFINITE findings of all files, status)."""
    from airlean.analyze import Options, run_pipeline
    from airlean.dispatch import CONFIRMED, DEFINITE, load_jsonl
    bugs, status = [], RunStatus()
    for f in files:
        f = Path(f)
        t0 = time.time()
        ds = load_jsonl(str(f))

        def prog(i, n, r):
            if r.findings or getattr(r, "elapsed", 0) > 20 or i % 200 == 0:
                tiers = sorted({x.tier for x in r.findings})
                print(f"   sem {i + 1}/{n} {r.dispatch.kernel[:50]} {getattr(r, 'elapsed', 0):.0f}s "
                      f"{tiers} {(r.unsupported or r.error or '')[:60]}", flush=True)
        res = run_pipeline(ds, f, Options(gpu=gpu, sem=sem, hazard=hazard, repeats=repeats,
                                          sem_time_limit=sem_time_limit, progress=prog,
                                          workers=workers, symb=symb, triage=triage))
        out = findings_path(f)
        out.parent.mkdir(parents=True, exist_ok=True)
        with open(out, "w") as fh:
            for x in res.findings:
                fh.write(json.dumps(x.to_dict()) + "\n")
        sev = [x for x in res.findings if x.tier in (CONFIRMED, DEFINITE)]
        bugs += sev
        status.tool_failures += [f"{f.name}: {x}" for x in res.status.tool_failures]
        status.untrusted += [f"{f.name}: {x}" for x in res.status.untrusted]
        print(f"== {f.name}: {len(ds)} dispatches, {time.time() - t0:.0f}s, {dict(res.stats)} -> {out}")
        for x in sev:
            print(f"   [{x.tier}] {x.kind} {x.kernel} line={x.line} :: {x.message[:160]}")
        sus = Counter((x.kind, x.kernel) for x in res.findings if x.tier not in (CONFIRMED, DEFINITE))
        if sus:
            print(f"   suspect: {dict(list(sus.items())[:10])}")
        sys.stdout.flush()
    return bugs, status
