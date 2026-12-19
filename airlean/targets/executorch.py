"""ExecuTorch Metal backend target driver (reusing the PyTorch Inductor target).

ExecuTorch's Metal backend lowers graphs through PyTorch AOTInductor / Metal kernels
and ships a shell test harness (`tests/run_metal_test.sh` or
`backends/apple/metal/tests/run_metal_test.sh`).

Two modes:

1. **ExecuTorch test script mode (`--src DIR` or `--script PATH`)**: runs ExecuTorch's
   `run_metal_test.sh` under the AIRLean recorder, uniquifies runtime-compiled Metal
   kernel names (`driver.uniquify_kernel_names`), and runs the analysis pipeline.
2. **AOTInductor/Inductor Metal op subset (`--inductor-ops`)**: reuses
   `airlean.targets.inductor` via `airlean.targets.driver` to exercise the shared
   Inductor Metal codegen kernels when an ExecuTorch checkout is not present.

Usage:
    python -m airlean.targets.executorch --src /path/to/executorch [--tag dev]
    python -m airlean.targets.executorch --script /path/to/run_metal_test.sh -- -k conv
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from collections import Counter
from pathlib import Path

from ..paths import OUT
from .driver import exit_status, log_row, uniquify_kernel_names

DEFAULT_TAG = "executorch"
DEFAULT_INDUCTOR_ONLY = "op=add"

SCRIPT_CANDIDATES = (
    Path("tests/run_metal_test.sh"),
    Path("backends/apple/metal/tests/run_metal_test.sh"),
)


def find_metal_test_script(src: str | Path) -> Path:
    """Locate `run_metal_test.sh` inside an ExecuTorch checkout."""
    root = Path(src)
    if root.is_file():
        return root
    for rel in SCRIPT_CANDIDATES:
        cand = root / rel
        if cand.is_file():
            return cand
    searched = ", ".join(str(root / rel) for rel in SCRIPT_CANDIDATES)
    raise FileNotFoundError(f"ExecuTorch Metal test script not found (checked: {searched})")


def script_argv(script: Path, extra: list[str] | None = None, *, bash: str | None = None) -> list[str]:
    """Command line to execute `run_metal_test.sh`."""
    return [bash or "/bin/bash", str(script), *(extra or [])]


def _non_sip_bash() -> str | None:
    """Return a non-SIP bash binary (e.g. Homebrew bash) if installed, else None."""
    import shutil
    for cand in ("/opt/homebrew/bin/bash", "/usr/local/bin/bash", shutil.which("bash")):
        if cand and Path(cand).is_file() and not str(Path(cand).resolve()).startswith(("/bin/", "/usr/bin/")):
            return cand
    return None


def record_script(
    script: Path,
    root: Path,
    *,
    name: str = "run_metal_test",
    extra: list[str] | None = None,
    cwd: Path | None = None,
    snapshot_max: int = 4 << 20,
    timeout: float = 600.0,
) -> dict:
    """Record ExecuTorch's `run_metal_test.sh` (and its child processes) under AIRLean.

    macOS strips `DYLD_INSERT_LIBRARIES` from SIP-protected `/bin/bash`. When a non-SIP
    bash is installed we record it directly; otherwise we run `/bin/bash` on a thin
    wrapper that exports the recorder environment (`airlean.record.recorder.env_vars`)
    before sourcing `run_metal_test.sh` so every non-SIP child process (Python / C++
    Metal test binary) inherits `DYLD_INSERT_LIBRARIES`.
    """
    import os
    import shlex
    import subprocess
    import tempfile

    from ..dispatch import load_jsonl
    from ..record.recorder import ensure_built, record, recorder_env

    rec_path = root / "rec" / f"{name}.jsonl"
    rec_path.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    bash = _non_sip_bash()
    if bash is not None:
        argv = script_argv(script, extra, bash=bash)
        ds = record(
            argv,
            rec_path,
            snapshot=True,
            dedupe_n=2,
            snapshot_max=snapshot_max,
            check=False,
            timeout=timeout,
            cwd=str(cwd) if cwd is not None else None,
        )
        st_ok = record.last_status.ok()
        st_desc = record.last_status.describe()
        stdout_text, stderr_text = record.last_stdout, record.last_stderr
    else:
        dylib = ensure_built()
        rec_env = recorder_env(
            rec_path,
            {"PYTHONPATH": os.environ.get("PYTHONPATH", "")},
            dylib=dylib,
            snapshot=True,
            dedupe_n=2,
            snapshot_max=snapshot_max,
        )
        exports = "\n".join(f"export {k}={shlex.quote(str(v))}" for k, v in rec_env.items())
        wrapper = f"#!/bin/bash\n{exports}\nsource {shlex.quote(str(script.resolve()))} \"$@\"\n"
        with tempfile.NamedTemporaryFile("w", suffix=".sh", delete=False, encoding="utf-8") as tf:
            tf.write(wrapper)
            wrap_path = Path(tf.name)
        try:
            proc = subprocess.run(
                ["/bin/bash", str(wrap_path), *(extra or [])],
                cwd=str(cwd) if cwd is not None else None,
                env=os.environ.copy(),
                capture_output=True,
                text=True,
                timeout=timeout,
            )
        finally:
            wrap_path.unlink(missing_ok=True)
        stdout_text, stderr_text = proc.stdout, proc.stderr
        st_ok = proc.returncode == 0
        st_desc = f"exited with status {proc.returncode}"
        ds = load_jsonl(str(rec_path)) if rec_path.is_file() else []

    (root / "rec" / f"{name}.stdout.txt").write_text(stdout_text, encoding="utf-8")
    (root / "rec" / f"{name}.stderr.txt").write_text(stderr_text, encoding="utf-8")
    return {
        "run": name,
        "script": str(script),
        "dispatches": len(ds),
        "kernels": len({d.kernel for d in ds}),
        "program_ok": st_ok,
        "program": st_desc,
        "secs": time.time() - t0,
    }


def analyze_recording(
    root: Path,
    *,
    name: str = "run_metal_test",
    workers: int = 4,
    sem_time_limit: float = 60.0,
    max_per_kernel: int = 4,
    all_kernels: bool = False,
    gpu: bool = True,
) -> dict:
    """Analyse a recorded ExecuTorch Metal session."""
    from ..analyze import Options, run_pipeline
    from ..dispatch import CONFIRMED, DEFINITE, load_jsonl
    from .ggml import select_per_kernel

    rec_path = root / "rec" / f"{name}.jsonl"
    if not rec_path.is_file():
        return {"run": name, "error": "no recording", "bugs": 0}
    ds = load_jsonl(str(rec_path))
    if not ds:
        return {
            "run": name,
            "dispatches": 0,
            "analysed": 0,
            "kernels": 0,
            "bugs": 0,
            "stats": {},
            "tiers": {},
            "not_analysed": [],
            "coverage": {},
            "secs": 0.0,
        }
    for d in ds:
        d.origin = f"{name} {d.kernel} #{d.seq}"
    uniquify_kernel_names(ds)
    pool = ds if all_kernels else [d for d in ds if d.source] or ds
    sel = select_per_kernel(pool, max_per_kernel)
    t0 = time.time()
    res = run_pipeline(
        ds,
        rec_path,
        Options(
            gpu=gpu,
            workers=workers,
            sem_time_limit=sem_time_limit,
            only=None if len(sel) == len(ds) else {d.key() for d in sel},
        ),
    )
    out_path = root / "findings" / f"{name}.jsonl"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("w", encoding="utf-8") as fh:
        for f in res.findings:
            fh.write(json.dumps(f.to_dict(), default=str) + "\n")
    summary = {
        "run": name,
        "dispatches": len(ds),
        "analysed": len(sel),
        "kernels": len({d.kernel for d in ds}),
        "bugs": sum(f.tier in (CONFIRMED, DEFINITE) for f in res.findings),
        "stats": dict(res.stats),
        "tiers": dict(Counter(f.tier for f in res.findings)),
        "not_analysed": Counter(r for _, r in res.not_analysed).most_common(6),
        "coverage": res.coverage.to_dict(),
        "secs": time.time() - t0,
    }
    (root / "findings" / f"{name}.summary.json").write_text(
        json.dumps(summary, indent=2, default=str) + "\n", encoding="utf-8"
    )
    return summary


def run_inductor_ops(
    root: Path,
    *,
    python: str | None = None,
    only: str = "",
    chunks: int = 4,
    parallel: int = 2,
    functional_only: bool = False,
    all_kernels: bool = False,
    workers: int = 4,
    repeats: int = 3,
    sem_time_limit: float = 60.0,
    snapshot_max: int = 4 << 20,
    timeout: float = 600.0,
    no_record: bool = False,
    no_analyze: bool = False,
) -> tuple[list[dict], dict]:
    """Mode 2: reuse `airlean.targets.inductor` via `airlean.targets.driver` to exercise
    the shared AOTInductor/Inductor Metal codegen kernels when no ExecuTorch checkout is present."""
    from concurrent.futures import ThreadPoolExecutor

    from . import driver

    py = python or sys.executable
    sel_only = only or DEFAULT_INDUCTOR_ONLY
    root.mkdir(parents=True, exist_ok=True)
    rows: list[dict] = []
    idx = list(range(max(1, chunks)))
    if not no_record:
        with ThreadPoolExecutor(max(1, parallel)) as ex:
            for r in ex.map(
                lambda i: driver.record_chunk(
                    driver.MODULES["inductor"],
                    py,
                    root,
                    i,
                    len(idx),
                    sel_only,
                    snapshot_max,
                    timeout,
                    functional_only,
                ),
                idx,
            ):
                rows.append(r)
    if not no_analyze and not functional_only:
        for i in idx:
            try:
                r = driver.analyze_chunk(root, i, all_kernels, workers, repeats, sem_time_limit)
            except Exception as exc:  # noqa: BLE001
                r = {"chunk": i, "error": f"analysis: {type(exc).__name__}: {exc}"[:2000]}
            rows.append(r)
    summary = driver.summarize(root, len(idx))
    return rows, summary


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Record and analyse ExecuTorch Metal backend tests.")
    ap.add_argument("--src", default="", help="ExecuTorch checkout directory (locates run_metal_test.sh)")
    ap.add_argument("--script", default="", help="explicit path to run_metal_test.sh")
    ap.add_argument("--inductor-ops", action="store_true",
                    help="Mode 2: run the shared AOTInductor/Inductor Metal op subset via airlean.targets.driver")
    ap.add_argument("--python", default=None, help="Python interpreter for --inductor-ops (default: current Python)")
    ap.add_argument("--only", default="", help="Case filter for --inductor-ops (e.g. 'op=add')")
    ap.add_argument("--chunks", type=int, default=4, help="Chunk count for --inductor-ops")
    ap.add_argument("--parallel", type=int, default=2, help="Parallel recording workers for --inductor-ops")
    ap.add_argument("--functional-only", action="store_true",
                    help="Run --inductor-ops cases without the Metal recorder")
    ap.add_argument("--tag", default=DEFAULT_TAG)
    ap.add_argument("--no-record", action="store_true")
    ap.add_argument("--no-analyze", action="store_true")
    ap.add_argument("--no-gpu", action="store_true", help="skip Stage A GPU replay during analysis")
    ap.add_argument("--all-kernels", action="store_true",
                    help="also analyse precompiled library kernels alongside runtime-compiled Metal kernels")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--sem-time-limit", type=float, default=60.0)
    ap.add_argument("--max-per-kernel", type=int, default=4)
    ap.add_argument("--snapshot-max", type=int, default=4 << 20)
    ap.add_argument("--timeout", type=float, default=600.0)
    ap.add_argument("extra", nargs=argparse.REMAINDER, help="optional arguments after -- forwarded to run_metal_test.sh")
    args = ap.parse_args(argv)

    extra = list(args.extra)
    if extra and extra[0] == "--":
        extra = extra[1:]

    root = OUT / "targets" / "executorch" / args.tag
    root.mkdir(parents=True, exist_ok=True)
    log_path = root / "driver.log"
    rows: list[dict] = []

    if args.inductor_ops:
        ind_rows, summary = run_inductor_ops(
            root,
            python=args.python,
            only=args.only,
            chunks=args.chunks,
            parallel=args.parallel,
            functional_only=args.functional_only,
            all_kernels=args.all_kernels,
            workers=args.workers,
            sem_time_limit=args.sem_time_limit,
            snapshot_max=args.snapshot_max,
            timeout=args.timeout,
            no_record=args.no_record,
            no_analyze=args.no_analyze,
        )
        for r in ind_rows:
            log_row(log_path, "inductor_ops", r, 100000)
        return exit_status(ind_rows, len(summary.get("bugs", [])))

    if not args.no_record:
        target = args.script or args.src
        if not target:
            print(
                "error: pass --src EXECUTORCH_DIR, --script PATH/run_metal_test.sh, or --inductor-ops",
                file=sys.stderr,
            )
            return 2
        try:
            script = find_metal_test_script(target)
            cwd = Path(args.src) if args.src else script.parent
            r = record_script(
                script,
                root,
                extra=extra,
                cwd=cwd,
                snapshot_max=args.snapshot_max,
                timeout=args.timeout,
            )
        except Exception as exc:
            r = {"run": "run_metal_test", "error": f"record: {type(exc).__name__}: {exc}"[:2000]}
        rows.append(r)
        log_row(log_path, "record", r, 100000)

    if not args.no_analyze:
        try:
            a = analyze_recording(
                root,
                workers=args.workers,
                sem_time_limit=args.sem_time_limit,
                max_per_kernel=args.max_per_kernel,
                all_kernels=args.all_kernels,
                gpu=not args.no_gpu,
            )
        except Exception as exc:
            a = {"run": "run_metal_test", "error": f"analyze: {type(exc).__name__}: {exc}"[:2000]}
        rows.append(a)
        log_row(log_path, "analyze", a, 100000)

    return exit_status(rows, sum(r.get("bugs", 0) for r in rows))


if __name__ == "__main__":
    raise SystemExit(main())
