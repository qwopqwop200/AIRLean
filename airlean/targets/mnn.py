"""Alibaba `MNN` Metal backend target driver (8-12 / K).

Discovers or runs MNN Metal test/benchmark executables (`run_test.out`,
`benchmark.out`, `MNNTest`) built with `-DMNN_METAL=ON`, records their Metal
compute dispatches under the AIRLean recorder, and runs stages A and B.

Usage:
    python -m airlean.targets.mnn --build /path/to/MNN/build [--suite op/convolution]
    python -m airlean.targets.mnn --bin /path/to/MNN/build/run_test.out -- op/matmul 1
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import time
from collections import Counter
from pathlib import Path
from typing import Optional

from ..errors import exit_code
from ..paths import OUT
from .driver import log_row, uniquify_kernel_names

DEFAULT_TAG = "mnn"

# MNN forward type 1 selects MNN_FORWARD_METAL in run_test.out.
MNN_FORWARD_METAL = "1"

MNN_SUITES: tuple[str, ...] = (
    "op/convolution",
    "op/matmul",
    "op/softmax",
    "op/binary",
    "op/unary",
    "op/pooling",
)

_KERNEL_FAMILIES: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("conv", ("conv", "winograd", "depthwise", "im2col")),
    ("matmul", ("matmul", "gemm", "sgemm", "hgemm", "linear")),
    ("norm", ("softmax", "layernorm", "batchnorm", "rmsnorm", "groupnorm")),
    ("pool", ("pool", "resize", "interp", "grid_sample")),
    ("elementwise", ("binary", "unary", "eltwise", "relu", "silu", "gelu", "cast")),
    ("layout", ("pack", "unpack", "transpose", "convert", "nc4hw4", "c4")),
)


def classify_mnn_kernel(name: str) -> str:
    low = (name or "").lower()
    for fam, needles in _KERNEL_FAMILIES:
        if any(tok in low for tok in needles):
            return fam
    return "other"


def discover_mnn_binaries(build_dir: str | Path) -> list[Path]:
    """Find executable MNN test/benchmark binaries under `build_dir`."""
    root = Path(build_dir)
    if not root.is_dir():
        return []
    wanted = ("run_test.out", "benchmark.out", "MNNTest")
    found: list[Path] = []
    seen: set[Path] = set()
    for name in wanted:
        for p in sorted(root.rglob(name)):
            if p.is_file() and os.access(p, os.X_OK):
                rp = p.resolve()
                if rp not in seen:
                    seen.add(rp)
                    found.append(p)
    return found


def build_mnn_argv(
    binary: str | Path,
    *,
    suite: Optional[str] = None,
    extra_args: Optional[list[str]] = None,
) -> list[str]:
    """Construct argv for `run_test.out` / `benchmark.out` targeting the Metal backend."""
    b = Path(binary)
    argv = [str(b)]
    if extra_args:
        argv.extend(extra_args)
    elif b.name == "run_test.out":
        if suite:
            argv.extend([suite, MNN_FORWARD_METAL])
        else:
            argv.extend(["op/binary", MNN_FORWARD_METAL])
    return argv


def record_binary(
    binary: str | Path,
    out_path: str | Path,
    *,
    suite: Optional[str] = None,
    extra_args: Optional[list[str]] = None,
    timeout: float = 300.0,
    resign_copy: bool = False,
) -> list:
    from ..record.recorder import record

    argv = build_mnn_argv(binary, suite=suite, extra_args=extra_args)
    return record(argv, out_path, timeout=timeout, check=False, partial=True, resign_copy=resign_copy)


def analyze_recording(
    rec_path: str | Path,
    *,
    gpu: bool = True,
    sem: bool = True,
    gpu_workers: int = 2,
    workers: int = 2,
) -> dict:
    from .. import analyze, recording

    ds = list(recording.iter_dispatches(rec_path))
    uniquify_kernel_names(ds)
    fams = Counter(classify_mnn_kernel(d.kernel) for d in ds)
    res = analyze.run_pipeline(
        ds,
        rec_path,
        analyze.Options(gpu=gpu, sem=sem, gpu_workers=gpu_workers, workers=workers, diffexec_sample=0),
    )
    return {
        "recording": str(rec_path),
        "dispatches": len(ds),
        "kernels": len({d.kernel for d in ds}),
        "families": dict(sorted(fams.items())),
        "findings": [
            {
                "kind": f.kind,
                "tier": f.tier,
                "kernel": f.kernel,
                "family": classify_mnn_kernel(f.kernel),
                "message": f.message,
                "details": f.details,
            }
            for f in res.findings
        ],
        "coverage": {
            "launches": res.coverage.launches,
            "full": res.coverage.full,
            "not_analysed": dict(res.coverage.not_analysed),
        },
        "exit_code": exit_code(res.findings, res.status),
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Record and analyse Alibaba MNN Metal binaries")
    src_g = ap.add_mutually_exclusive_group(required=True)
    src_g.add_argument("--build", type=Path, help="Path to an MNN CMake build directory (-DMNN_METAL=ON)")
    src_g.add_argument("--bin", type=Path, help="Path to run_test.out / benchmark.out")
    ap.add_argument("--suite", default=None, help="MNN test suite name (e.g. op/convolution)")
    ap.add_argument("--tag", default=DEFAULT_TAG, help="Output folder tag under out/targets/")
    ap.add_argument("--no-gpu", action="store_true", help="Skip stage A GPU replay")
    ap.add_argument("--no-sem", action="store_true", help="Skip stage B Lean evaluation")
    ap.add_argument("--resign-copy", action="store_true", help="Ad-hoc resign binary copy if hardened")
    ap.add_argument("--timeout", type=float, default=300.0, help="Recording timeout per binary (s)")
    ap.add_argument("extra", nargs="*", help="Extra arguments forwarded to the MNN binary")
    args = ap.parse_args(argv)

    out_dir = OUT / "targets" / args.tag
    out_dir.mkdir(parents=True, exist_ok=True)
    binaries = [args.bin] if args.bin else discover_mnn_binaries(args.build)
    if not binaries:
        print("mnn: no executable MNN binaries found", file=sys.stderr)
        return 2
    worst = 0
    for idx, b in enumerate(binaries):
        rec = out_dir / f"{b.stem}_{idx}.jsonl"
        t0 = time.monotonic()
        record_binary(b, rec, suite=args.suite, extra_args=args.extra,
                      timeout=args.timeout, resign_copy=args.resign_copy)
        summary = analyze_recording(rec, gpu=not args.no_gpu, sem=not args.no_sem)
        summary["binary"] = str(b)
        summary["seconds"] = round(time.monotonic() - t0, 3)
        log_row(out_dir / "results.jsonl", "mnn", summary, 200)
        print(json.dumps(summary, indent=2))
        worst = max(worst, int(summary["exit_code"]))
    return worst


if __name__ == "__main__":
    raise SystemExit(main())
