#!/usr/bin/env python3
"""Scheduled local verification and regression runs on macOS.

    .venv/bin/python scripts/scheduled.py [--dry-run] [--only JOB ...] [--force] [--hours H]
                                          [--max-load L] [--min-free-gb G]

launchd starts it once a day (scripts/launchd/airlean.scheduled.plist, scripts/README.md). Each
start runs the jobs that are due, in this order:

  apple      once per macOS build and Metal compiler: `doctor --probes`, airsmith on fixed seeds,
             the gate's diffexec cases, and the boundary engine through PyTorch MPS (the Apple
             sentinel and the back-end differential)
  nightly    once a day: the suite without the GPU tests (slow and corpus included), full leandiff
             collection and Lean comparison, airsmith for 10 minutes on new seeds, and the GPU gate
             one case at a time
  gpu-suite  once per ISO week: each GPU test file, with self-coverage of airlean/, then the report
  canary     once per ISO week: `airlean dev hunt run` on the newest MLX release and PyTorch nightly, then the
             examples' out-of-bounds program and its fixed twin checked on the newest builds

A job is a list of chunks, each one command. A chunk starts only while the 1-minute load is at or
below --max-load (it waits), within the --hours window, and with --min-free-gb free; otherwise it
is skipped and stays due, and the next start resumes the job where it stopped. A GPU chunk holds
the local hunt GPU lock (airlean.hunt.gpu_lock, $AIRLEAN_GPU_LOCK). Every chunk runs with its own
TMPDIR, deleted when it ends, and recordings go there, so nothing accumulates under out/recordings.

Nothing leaves the machine: the result is a Markdown report under out/results/scheduled/reports/
(the last 60 are kept) and a macOS notification when a chunk failed. --dry-run prints what would
run and changes nothing. `selfcov OUT -- PYTEST-ARGS` and `selfcov-report` are the gpu-suite's
own steps.
"""
from __future__ import annotations

import argparse
import collections
import contextlib
import datetime
import fcntl
import json
import os
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import types
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
KEEP = 60                       # reports and airsmith result folders kept
PY = sys.executable
AIRLEAN = str(Path(PY).with_name("airlean"))


def home() -> Path:
    from airlean.paths import results
    return results("scheduled")


@dataclass
class Chunk:
    name: str                               # unique within its job; the state records it
    argv: list | Callable[[], list | str]   # a callable is resolved when the chunk starts;
                                            # a str result says why the chunk cannot run
    gpu: bool = False
    timeout: float = 3600.0                 # wall timeout once the local GPU lock is acquired
    ok: tuple = (0,)                        # exit statuses that mean success
    show: int = 0                           # output lines kept in the report on success


@dataclass
class Job:
    name: str
    cadence: str                            # "toolchain", "daily" or "weekly"
    about: str
    chunks: list


def cycle(cadence: str, now: datetime.datetime, toolchain: str) -> str:
    """The period a job runs once in; a new one makes the job due again."""
    if cadence == "toolchain":
        return toolchain
    if cadence == "daily":
        return now.date().isoformat()
    y, w, _ = now.isocalendar()
    return f"{y}-W{w:02d}"


def pending(job: Job, state: dict, key: str) -> list:
    """The chunks of `job` still to run in cycle `key`."""
    s = state.get(job.name, {})
    ran = set(s.get("ran", ())) if s.get("cycle") == key else set()
    return [c for c in job.chunks if c.name not in ran]


# --------------------------------------------------------------------------- the jobs

def _script(name: str, *a: str) -> list:
    return [PY, str(REPO / "scripts" / name), *a]


def _airlean(*a: str) -> list:
    return [AIRLEAN, *a]


def gate_chunks(max_load: str, paths=None) -> list:
    """One chunk per GPU gate case (scripts/gpu_gate.py), so no chunk holds the GPU lock for long."""
    if str(REPO / "scripts") not in sys.path:
        sys.path.insert(0, str(REPO / "scripts"))
    import gpu_gate
    return [Chunk(f"gate {c.id}", _script("gpu_gate.py", c.id, "--max-load", max_load), gpu=True)
            for c in gpu_gate.gate_cases() if paths is None or c.path in paths]


def gpu_test_files() -> list:
    return sorted(p for p in (REPO / "tests").rglob("test_*.py") if "mark.gpu" in p.read_text())


def on_newest(lib: str, *argv: str) -> Callable:
    """`argv` with "{python}" replaced, when the chunk starts, by the newest hunt build of `lib`."""
    def resolve():
        from airlean.hunt import builds
        bs = builds.builds(lib)
        if not bs:
            return f"no {lib} build fetched (airlean dev hunt fetch {lib} latest)"
        py = str(builds.venv(bs[-1]) / "bin" / "python")
        return [py if a == "{python}" else a for a in argv]
    return resolve


def jobs(max_load: float, today: datetime.date, toolchain: str) -> list:
    L, out = f"{max_load:g}", home()
    smith = out / "airsmith"
    return [
        Job("apple", "toolchain", "on each macOS or Metal compiler update: Apple sentinel, hardware facts drift, back-end differential", [
            Chunk("doctor --probes", _airlean("doctor", "--probes"), gpu=True, timeout=900),
            Chunk("hardware facts drift", [PY, str(REPO / "eval" / "research" / "run_probes.py"), "--compare", "--fast"],
                  gpu=True, timeout=1800, show=10),
            Chunk("airsmith seeds from 0", _script("airsmith_run.py", "fuzz", "--minutes", "30", "--seed", "0",
                                                   "--max-load", L, "--out",
                                                   str(smith / ("toolchain-" + re.sub(r"[^\w.-]+", "_", toolchain)))),
                  gpu=True, show=1),
            *gate_chunks(L, ("diffexec",)),
            Chunk("boundary torch", on_newest("torch", AIRLEAN, "dev", "fuzz", "--lib", "torch", "--oracle", "boundary",
                                              "--budget-minutes", "30", "--python", "{python}"),
                  gpu=True, show=3),
        ]),
        Job("nightly", "daily", "every day: the generator and the gates", [
            Chunk("suite without GPU tests", [PY, "-m", "pytest", "-q", "-p", "no:cacheprovider", "-m", "not gpu"],
                  timeout=7200, show=1),
            Chunk("airparse vs llvmlite", _script("parse_crosscheck.py", "--parser", "lean",
                                                  str(REPO / "tests" / "data" / "leandiff.tar.gz")),
                  timeout=1800, show=5),
            Chunk("lean adversarial soak", _script("lean_soak.py", "--iterations", "200",
                                                   "--seed", str(today.toordinal())),
                  timeout=1800, show=5),
            Chunk("lean mutants", _script("lean_mutants.py"), timeout=3600, show=5),
            Chunk("leandiff collect + compare", _script("scheduled.py", "leandiff"), timeout=3600, show=3),
            Chunk("airsmith", _script("airsmith_run.py", "fuzz", "--minutes", "10", "--seed", str(today.toordinal() * 1000),
                                      "--max-load", L, "--out", str(smith / today.isoformat())),
                  gpu=True, timeout=1800, show=1),
            *gate_chunks(L),
        ]),
        Job("gpu-suite", "weekly", "every week: the GPU tests with self-coverage", [
            *[Chunk(f"gpu {p.stem}", [PY, __file__, "selfcov", str(out / "selfcov" / f"{p.stem}.json"), "--",
                                      "-q", "-p", "no:cacheprovider", "-m", "gpu", str(p)], gpu=True, show=1)
              for p in gpu_test_files()],
            Chunk("self-coverage", [PY, __file__, "selfcov-report"], show=20),
        ]),
        Job("canary", "weekly", "every week: the newest MLX release and PyTorch nightly", [
            Chunk("hunt mlx", _airlean("dev", "hunt", "run", "--libs", "mlx", "--hours", "1"), gpu=True, timeout=4 * 3600,
                  show=3),
            Chunk("hunt torch", _airlean("dev", "hunt", "run", "--libs", "torch", "--nightly", "--hours", "1"), gpu=True,
                  timeout=4 * 3600, show=3),
            *[Chunk(f"check {ex}", on_newest(lib, AIRLEAN, "check", "-q", "--out", "{tmp}/rec.jsonl", "--", "{python}",
                                             str(REPO / "examples" / f"{ex}.py")),
                    gpu=True, timeout=1800, ok=(0,) if ex.endswith("fixed") else (1,), show=3)
              for lib in ("mlx", "torch") for ex in (f"{lib}_oob", f"{lib}_oob_fixed")],
        ]),
    ]


# --------------------------------------------------------------------------- running a chunk

def resolve(c: Chunk) -> list | str:
    return c.argv() if callable(c.argv) else list(c.argv)


def run_chunk(c: Chunk, scratch: Path) -> dict:
    """Run one chunk with its own TMPDIR (deleted afterwards); its status, time and output tail."""
    t0 = time.time()
    argv = resolve(c)
    if isinstance(argv, str):
        return {"status": "not run", "seconds": 0, "argv": [], "tail": [argv]}
    tmp = Path(tempfile.mkdtemp(prefix="chunk-", dir=scratch))
    argv = [a.replace("{tmp}", str(tmp)) for a in argv]
    env = {**os.environ, "PYTHONPATH": str(REPO), "TMPDIR": str(tmp)}
    log = tmp / "output.log"
    lock = contextlib.nullcontext()
    if c.gpu:
        from airlean.hunt import HELD_ENV, gpu_lock
        lock, env[HELD_ENV] = gpu_lock(), "1"      # `airlean dev hunt` in the chunk must not wait for it
    try:
        with lock, open(log, "wb") as fh:
            try:
                p = subprocess.Popen(argv, cwd=REPO, env=env, stdin=subprocess.DEVNULL, stdout=fh,
                                     stderr=subprocess.STDOUT, start_new_session=True)
            except OSError as e:
                return {"status": "not run", "seconds": 0, "argv": argv, "tail": [str(e)]}
            try:
                rc = p.wait(c.timeout)
            except subprocess.TimeoutExpired:
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(p.pid, signal.SIGKILL)
                p.wait()
                rc = None
        status = "timed out" if rc is None else "ok" if rc in c.ok else f"failed (exit {rc})"
        keep = c.show if status == "ok" else max(c.show, 40)
        with open(log, errors="replace") as fh:
            tail = [x.rstrip("\n") for x in collections.deque(fh, maxlen=keep)] if keep else []
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    return {"status": status, "seconds": round(time.time() - t0), "argv": argv, "tail": tail}


def on_ac_power() -> bool:
    """True unless macOS explicitly reports running on battery power."""
    if sys.platform != "darwin":
        return True
    try:
        out = subprocess.run(["pmset", "-g", "batt"], capture_output=True, text=True, timeout=5).stdout
    except (OSError, subprocess.SubprocessError):
        return True
    return "Battery Power" not in out


def blocked(max_load: float, min_free_gb: float, deadline: float, poll: float = 30.0,
            require_ac: bool = False) -> str | None:
    """Wait while the 1-minute load is above `max_load`; why the chunk cannot start, or None."""
    from airlean.paths import OUT
    while True:
        if time.time() >= deadline:
            return "past the time window"
        if require_ac and not on_ac_power():
            return "on battery power"
        if shutil.disk_usage(OUT if OUT.exists() else REPO).free < min_free_gb * 2 ** 30:
            return f"less than {min_free_gb:g} GB free"
        if os.getloadavg()[0] <= max_load:
            return None
        time.sleep(poll)


# --------------------------------------------------------------------------- self-coverage

def selfcov(out: str, args: list) -> int:
    """pytest `args` in this process; the lines of airlean/ it ran go to `out` (stdlib
    sys.monitoring). Fails on any skipped test not listed in tests/skip_baseline.json["gpu"]."""
    mon = sys.monitoring
    tool, root, hits = mon.COVERAGE_ID, str(REPO / "airlean") + os.sep, {}
    skipped: dict[str, str] = {}

    class _SkipCollector:
        def pytest_collectreport(self, report):
            if report.skipped:
                skipped[report.nodeid] = str(report.longrepr)

        def pytest_runtest_logreport(self, report):
            if report.skipped and not hasattr(report, "wasxfail"):
                reason = (report.longrepr[2] if isinstance(report.longrepr, tuple) and len(report.longrepr) >= 3
                          else str(report.longrepr))
                skipped[report.nodeid] = str(reason)

    def line(code, n):
        if code.co_filename.startswith(root):
            hits.setdefault(code.co_filename, set()).add(n)
        return mon.DISABLE

    mon.use_tool_id(tool, "airlean-selfcov")
    mon.register_callback(tool, mon.events.LINE, line)
    mon.set_events(tool, mon.events.LINE)
    try:
        import pytest
        rc = pytest.main(args, plugins=[_SkipCollector()])
    finally:
        mon.set_events(tool, 0)
        mon.free_tool_id(tool)
        Path(out).parent.mkdir(parents=True, exist_ok=True)
        Path(out).write_text(json.dumps({str(Path(f).relative_to(REPO)): sorted(v) for f, v in hits.items()}))
    if rc == 0 and skipped:
        if str(REPO / "scripts") not in sys.path:
            sys.path.insert(0, str(REPO / "scripts"))
        import check_skips
        baseline = Path(os.environ.get("AIRLEAN_SKIP_BASELINE", str(REPO / "tests" / "skip_baseline.json")))
        bad = check_skips.unexpected_skips(skipped, check_skips.load_allowed(baseline, "gpu"))
        if bad:
            print(f"gpu-suite: {len(bad)} unexpected skipped test(s):", file=sys.stderr)
            for nodeid, reason in bad:
                print(f"  SKIPPED {nodeid}: {reason}", file=sys.stderr)
            return 1
    return rc


def executable_lines(path: Path) -> set:
    try:
        todo = [compile(path.read_text(), str(path), "exec")]
    except SyntaxError:
        return set()
    out = set()
    while todo:
        co = todo.pop()
        out.update(n for _, _, n in co.co_lines() if n)
        todo += [k for k in co.co_consts if isinstance(k, types.CodeType)]
    return out


def selfcov_report(folder: Path, worst: int = 15) -> list:
    """Lines of the report: covered / executable lines of airlean/ over every selfcov file."""
    hits: dict = {}
    for f in sorted(folder.glob("*.json")):
        for k, v in json.loads(f.read_text()).items():
            hits.setdefault(k, set()).update(v)
    rows = []
    for p in sorted((REPO / "airlean").rglob("*.py")):
        rel, ex = str(p.relative_to(REPO)), executable_lines(p)
        if ex:
            rows.append((rel, len(ex & hits.get(rel, set())), len(ex)))
    hit, total = sum(r[1] for r in rows), sum(r[2] for r in rows)
    out = [f"self-coverage of airlean/ by the GPU tests (pytest process only, {len(hits)} files seen): "
           f"{hit} of {total} lines ({100 * hit / max(total, 1):.0f}%)",
           f"least covered modules of 100 lines or more ({worst}):"]
    big = sorted((r for r in rows if r[2] >= 100), key=lambda r: (r[1] / r[2], r[0]))
    return out + [f"  {rel}: {h} of {n} ({100 * h / n:.0f}%)" for rel, h, n in big[:worst]]


# --------------------------------------------------------------------------- the run

def load_state(path: Path) -> dict:
    try:
        return json.loads(path.read_text())
    except (OSError, ValueError):
        return {}


def save_state(path: Path, state: dict) -> None:
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(state, indent=1))
    tmp.replace(path)


def prune(folder: Path, keep: int = KEEP) -> None:
    """Keep the `keep` newest entries of `folder` (names sort by date)."""
    for p in sorted(folder.iterdir())[:-keep] if folder.is_dir() else ():
        shutil.rmtree(p) if p.is_dir() else p.unlink()


def trim(path: Path, limit: int = 1 << 20) -> None:
    """Keep the last `limit` bytes of a log that launchd appends to."""
    if path.exists() and path.stat().st_size > limit:
        with open(path, "rb") as fh:
            fh.seek(-limit, os.SEEK_END)
            data = fh.read()
        path.write_bytes(data)


def notify(text: str) -> None:
    """A local macOS notification; nothing is sent anywhere."""
    subprocess.run(["osascript", "-e", f'display notification "{text}" with title "AIRLean scheduled run"'],
                   capture_output=True, timeout=30, check=False)


def _cmd(argv) -> str:
    return " ".join(str(a) for a in argv)


def plan_text(plan: list, skipped: list) -> list:
    out = []
    for j, key, todo in plan:
        out.append(f"{j.name} ({j.about}; cycle {key}): {len(todo)} of {len(j.chunks)} chunks to run")
        for c in todo:
            argv = resolve(c)
            what = f"not run: {argv}" if isinstance(argv, str) else _cmd(argv)
            out.append(f"  {'gpu ' if c.gpu else 'cpu '}{c.name}: {what}")
    out += [f"{j.name} ({j.about}; cycle {key}): done" for j, key in skipped]
    return out


def leandiff_run() -> int:
    """Collect every test-suite leandiff case into a temporary folder and compare with leaneval."""
    from airlean.lean import exe as leanexe
    from airlean.lean import monitor as monitorlean
    if leanexe.stale("leaneval"):
        r = leanexe.build(("leaneval",), capture_output=True, text=True)
        if r.returncode != 0:
            print(r.stdout[-2000:] + r.stderr[-2000:], file=sys.stderr)
            return r.returncode
    rcp = monitorlean.rcp_file()
    exe = shlex.quote(str(leanexe.BIN / "leaneval")) + (f" --rcp {shlex.quote(str(rcp))}" if rcp else "")
    script = str(REPO / "tests" / "leandiff.py")
    with tempfile.TemporaryDirectory(prefix="airlean-leandiff-") as td:
        r = subprocess.run([PY, script, "collect", "--out", td], cwd=REPO)
        if r.returncode != 0:
            return r.returncode
        return subprocess.run([PY, script, "compare", "--exe", exe, td], cwd=REPO).returncode


def main(argv=None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if args[:1] == ["selfcov"]:     # before airlean is imported, so its import is covered too
        return selfcov(args[1], args[3:] if args[2:3] == ["--"] else args[2:])
    sys.path.insert(0, str(REPO))
    if args[:1] == ["selfcov-report"]:
        print("\n".join(selfcov_report(home() / "selfcov")))
        return 0
    if args[:1] == ["leandiff"]:
        return leandiff_run()
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--dry-run", action="store_true", help="print what would run; start nothing, write nothing")
    ap.add_argument("--only", nargs="+", metavar="JOB", choices=["apple", "nightly", "gpu-suite", "canary"])
    ap.add_argument("--force", action="store_true", help="run the jobs even if they ran in this cycle")
    ap.add_argument("--hours", type=float, default=7.0, help="start no chunk after this many hours (default 7)")
    ap.add_argument("--max-load", type=float, default=float(os.cpu_count() or 8),
                    help="wait while the 1-minute load is above this (default: the core count)")
    ap.add_argument("--min-free-gb", type=float, default=30.0, help="start no chunk with less free disk (default 30)")
    ap.add_argument("--require-ac", action="store_true", help="skip chunks when the Mac is running on battery power")
    a = ap.parse_args(args)
    from airlean.cli import host_environment
    env = host_environment()
    toolchain = f"{env.get('macos_build')}/{env.get('metal_compiler')}"
    now = datetime.datetime.now()
    state = load_state(home() / "state.json")
    plan, done = [], []
    for j in jobs(a.max_load, now.date(), toolchain):
        if a.only and j.name not in a.only:
            continue
        key = cycle(j.cadence, now, toolchain)
        todo = list(j.chunks) if a.force else pending(j, state, key)
        if todo:
            plan.append((j, key, todo))
        else:
            done.append((j, key))
    head = (f"macOS build and Metal compiler {toolchain}; AIRLean {env.get('airlean_commit')}; "
            f"load {os.getloadavg()[0]:.1f} (max {a.max_load:g}); window {a.hours:g} h; GPU lock: "
            "the hunt GPU lock")
    if a.dry_run:
        print("\n".join(["dry run: nothing is started and nothing is written", head, *plan_text(plan, done)]))
        return 0
    home().mkdir(parents=True, exist_ok=True)
    with open(home() / "run.lock", "a") as lk:
        try:
            fcntl.flock(lk, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print("another scheduled run is in progress")
            return 0
        trim(home() / "launchd.log")
        return run(a, plan, done, state, head, now)


def run(a, plan: list, done: list, state: dict, head: str, now: datetime.datetime) -> int:
    from airlean.hunt.builds import disk_usage  # skips files deleted while it counts
    from airlean.paths import RECORDINGS as recordings
    deadline = time.time() + a.hours * 3600
    rec0 = disk_usage(recordings)
    lines = [f"# AIRLean scheduled run {now:%Y-%m-%d %H:%M}", "", head, ""]
    failed = []
    scratch = Path(tempfile.mkdtemp(prefix="airlean-scheduled-"))
    try:
        for j, key, todo in plan:
            s = state.setdefault(j.name, {})
            if s.get("cycle") != key:
                s.update(cycle=key, ran=[])
            lines += [f"## {j.name}: {j.about} (cycle {key})", "", "| chunk | result | seconds |", "|---|---|---|"]
            details = []
            for c in todo:
                why = blocked(a.max_load, a.min_free_gb, deadline, require_ac=getattr(a, "require_ac", False))
                if why:
                    lines.append(f"| {c.name} | skipped: {why} | |")
                    continue
                print(f"{time.strftime('%H:%M')} {j.name}: {c.name}", flush=True)
                r = run_chunk(c, scratch)
                lines.append(f"| {c.name} | {r['status']} | {r['seconds']} |")
                s["ran"] = sorted(set(s["ran"]) | {c.name})
                save_state(home() / "state.json", state)
                if r["status"] != "ok":
                    failed.append(f"{j.name}: {c.name}")
                if r["tail"]:
                    cmd = [f"`{_cmd(r['argv'])}`", ""] if r["argv"] else []
                    details += [f"### {c.name}: {r['status']}", "", *cmd, "```text", *r["tail"], "```", ""]
            lines += ["", *details]
    finally:
        shutil.rmtree(scratch, ignore_errors=True)
    lines += [f"Not due: {', '.join(f'{j.name} ({key})' for j, key in done) or 'none'}.",
              f"Disk: out/recordings {rec0 / 2 ** 20:.0f} MiB before, "
              f"{disk_usage(recordings) / 2 ** 20:.0f} MiB after; "
              f"{shutil.disk_usage(REPO).free / 2 ** 30:.0f} GiB free.",
              f"Failed: {', '.join(failed) or 'none'}."]
    reports = home() / "reports"
    reports.mkdir(parents=True, exist_ok=True)
    path = reports / f"{now:%Y-%m-%d-%H%M}.md"
    path.write_text("\n".join(lines) + "\n")
    prune(reports)
    prune(home() / "airsmith")
    print(f"report: {path}")
    if failed:
        notify(f"{len(failed)} chunk(s) failed; report {path}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
