#!/usr/bin/env python3
"""One-command upstream test-suite recipes with baseline comparison.

Supports three upstream suites:
  - `mlx`:       MLX Python unit test suite (`unittest`)
  - `torch-mps`: PyTorch `test_mps.py` (`pytest`)
  - `llama-tbo`: llama.cpp / ggml `test-backend-ops` (`MTL0`)

Examples:
    .venv/bin/python scripts/upstream_suite.py --suite mlx --test-path corpus/mlx/python/tests \\
        -k test_fft --baseline examples/upstream-suites/baselines/mlx.json
    .venv/bin/python scripts/upstream_suite.py --suite torch-mps --test-path corpus/torch-tests/test_mps.py \\
        -k test_add --baseline examples/upstream-suites/baselines/torch-mps.json
    .venv/bin/python scripts/upstream_suite.py --suite llama-tbo --ops GROUP_NORM,UPSCALE \\
        --baseline examples/upstream-suites/baselines/llama-tbo.json
"""
from __future__ import annotations

import argparse
import shutil
import sys
from pathlib import Path

from airlean import cli
from airlean.paths import OUT, REPO, ggml_src

SUITES = ("mlx", "torch-mps", "llama-tbo")
DEFAULT_BASELINES = {
    s: REPO / "examples" / "upstream-suites" / "baselines" / f"{s}.json"
    for s in SUITES
}


def build_target_argv(
    suite: str,
    *,
    python: str = sys.executable,
    test_path: str = "",
    bin_dir: str = "",
    k_expr: str = "",
    ops: str = "GROUP_NORM,UPSCALE",
    extra: list[str] | None = None,
) -> list[str]:
    """Build the command executed under `airlean check` for `suite`."""
    tail = list(extra or [])
    if suite == "mlx":
        path = test_path or str(REPO / "corpus" / "mlx" / "python" / "tests")
        p = Path(path)
        if p.is_file():
            argv = [python, "-m", "unittest", str(p)]
        else:
            argv = [python, "-m", "unittest", "discover", "-s", str(p), "-p", "test_*.py"]
        if k_expr:
            argv += ["-k", k_expr]
        return argv + tail

    if suite == "torch-mps":
        path = test_path or str(REPO / "corpus" / "torch-tests" / "test_mps.py")
        argv = [python, "-m", "pytest", path, "-q"]
        if k_expr:
            argv += ["-k", k_expr]
        return argv + tail

    if suite == "llama-tbo":
        bdir = Path(bin_dir) if bin_dir else (ggml_src() / "build" / "bin")
        argv = [str(bdir / "test-backend-ops"), "test", "-b", "MTL0", "-o", ops]
        return argv + tail

    raise ValueError(f"unknown suite {suite!r} (expected one of {', '.join(SUITES)})")


def build_airlean_argv(
    target_argv: list[str],
    out_json: Path,
    *,
    baseline: Path | None = None,
    quick: bool = True,
    no_gpu: bool = False,
    workers: int = 4,
    sem_time_limit: float | None = None,
    max_per_kernel: int | None = None,
) -> list[str]:
    """Build the `airlean check` argument list for running a suite and writing `out_json`."""
    argv = ["check", "--json", str(out_json), "--workers", str(workers)]
    if quick:
        argv.append("--quick")
    if no_gpu:
        argv.append("--no-gpu")
    if sem_time_limit is not None:
        argv += ["--sem-time-limit", str(sem_time_limit)]
    if max_per_kernel is not None:
        argv += ["--max-per-kernel", str(max_per_kernel)]
    if baseline is not None and baseline.is_file():
        argv += ["--new-since", str(baseline)]
    argv.append("--")
    argv.extend(target_argv)
    return argv


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Record, analyse, and baseline-diff an upstream test suite.")
    ap.add_argument("--suite", required=True, choices=SUITES)
    ap.add_argument("--python", default=sys.executable, help="Python interpreter for mlx / torch-mps")
    ap.add_argument("--test-path", default="", help="test file or directory for mlx / torch-mps")
    ap.add_argument("--bin", dest="bin_dir", default="", help="build/bin directory holding test-backend-ops")
    ap.add_argument("-k", dest="k_expr", default="", help="test name filter for mlx / torch-mps")
    ap.add_argument("--ops", default="GROUP_NORM,UPSCALE", help="comma-separated ggml ops for llama-tbo")
    ap.add_argument("--baseline", default="", help="baseline findings JSON (default: examples/upstream-suites/baselines/<suite>.json)")
    ap.add_argument("--no-baseline", action="store_true", help="do not compare against a baseline")
    ap.add_argument("--update-baseline", default="", help="copy the resulting findings JSON to this path")
    ap.add_argument("--out-json", default="", help="output findings JSON (default: out/results/upstream/<suite>.json)")
    ap.add_argument("--diff-json", default="", help="output diff JSON (default: out/results/upstream/<suite>-diff.json)")
    ap.add_argument("--no-quick", action="store_true", help="run full stage B without --quick")
    ap.add_argument("--no-gpu", action="store_true", help="skip stage A GPU replay")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--sem-time-limit", type=float, default=None)
    ap.add_argument("--max-per-kernel", type=int, default=None)
    ap.add_argument("--dry-run", action="store_true", help="print the planned commands and exit 0")
    ap.add_argument("extra", nargs=argparse.REMAINDER, help="extra arguments after -- forwarded to the test suite")
    args = ap.parse_args(argv)

    extra = list(args.extra)
    if extra and extra[0] == "--":
        extra = extra[1:]

    out_dir = OUT / "results" / "upstream"
    out_json = Path(args.out_json) if args.out_json else out_dir / f"{args.suite}.json"
    diff_json = Path(args.diff_json) if args.diff_json else out_dir / f"{args.suite}-diff.json"
    baseline = None if args.no_baseline else Path(args.baseline or DEFAULT_BASELINES[args.suite])

    target = build_target_argv(
        args.suite,
        python=args.python,
        test_path=args.test_path,
        bin_dir=args.bin_dir,
        k_expr=args.k_expr,
        ops=args.ops,
        extra=extra,
    )
    check_argv = build_airlean_argv(
        target,
        out_json,
        baseline=baseline,
        quick=not args.no_quick,
        no_gpu=args.no_gpu,
        workers=args.workers,
        sem_time_limit=args.sem_time_limit,
        max_per_kernel=args.max_per_kernel,
    )
    if args.dry_run:
        print("airlean " + " ".join(check_argv))
        if baseline is not None:
            print(f"airlean diff {baseline} {out_json} --json {diff_json}")
        return 0

    out_json.parent.mkdir(parents=True, exist_ok=True)
    rc = cli.main(check_argv)

    final_rc = rc
    if baseline is not None and baseline.is_file() and out_json.is_file():
        diff_rc = cli.main(["diff", str(baseline), str(out_json), "--json", str(diff_json)])
        final_rc = rc if rc in (2, 3, 4) else diff_rc

    if args.update_baseline and out_json.is_file() and rc not in (2, 3, 4):
        dst = Path(args.update_baseline)
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(out_json, dst)
        print(f"updated baseline -> {dst}")

    return final_rc


if __name__ == "__main__":
    raise SystemExit(main())
