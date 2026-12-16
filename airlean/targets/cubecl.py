"""Rust `cubecl` / `burn` Metal backend target driver (8-12 / K).

Discovers or builds CubeCL/Burn Rust test binaries (via
`cargo test --features metal --no-run --message-format=json`, reusing
`airlean.targets.candle.parse_cargo_test_executables`), records them under the
AIRLean recorder, and runs stages A and B on the recorded runtime-compiled MSL
(wgpu/naga/cubecl-metal) dispatches.

Usage:
    python -m airlean.targets.cubecl --src /path/to/cubecl [--pkg cubecl-wgpu] [--only matmul]
    python -m airlean.targets.cubecl --bin /path/to/target/release/deps/cubecl_tests -- --nocapture
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Optional

from ..errors import exit_code
from ..paths import OUT
from .candle import parse_cargo_test_executables
from .driver import log_row, uniquify_kernel_names

DEFAULT_TAG = "cubecl"


@dataclass(frozen=True)
class CubeCLCase:
    name: str
    test_filter: str
    description: str


CUBECL_CASES: dict[str, CubeCLCase] = {
    "matmul": CubeCLCase("matmul", "matmul", "CubeCL/Burn tiled & plane-MMA matmul kernels"),
    "reduce": CubeCLCase("reduce", "reduce", "CubeCL/Burn shared-memory / plane reductions"),
    "conv": CubeCLCase("conv", "conv", "CubeCL/Burn im2col and direct convolution kernels"),
    "attention": CubeCLCase("attention", "attention", "CubeCL/Burn flash/SDPA attention kernels"),
    "elementwise": CubeCLCase("elementwise", "binary", "CubeCL/Burn fused elementwise & broadcast kernels"),
}

_KERNEL_FAMILIES: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("matmul", ("matmul", "gemm", "cmma", "mma", "plane_matmul")),
    ("reduce", ("reduce", "sum", "argmax", "argmin", "mean", "prod")),
    ("conv", ("conv", "im2col", "col2im", "deconv")),
    ("attention", ("attention", "sdpa", "flash", "softmax")),
    ("quant", ("quant", "q4", "q8", "dequant")),
    ("elementwise", ("unary", "binary", "fused", "elem", "broadcast", "cast")),
)


def classify_cubecl_kernel(name: str) -> str:
    low = (name or "").lower()
    for fam, needles in _KERNEL_FAMILIES:
        if any(tok in low for tok in needles):
            return fam
    return "other"


def build_cargo_test_binaries(
    crate_dir: str | Path,
    *,
    package: Optional[str] = None,
    features: str = "metal",
    release: bool = True,
    timeout: float = 900.0,
) -> list[Path]:
    """Compile CubeCL/Burn Rust test binaries with Metal enabled and return executable paths."""
    cmd = ["cargo", "test", "--no-run", "--message-format=json"]
    if package:
        cmd.extend(["-p", package])
    if features:
        cmd.extend(["--features", features])
    if release:
        cmd.append("--release")
    r = subprocess.run(cmd, cwd=str(Path(crate_dir)), capture_output=True, text=True, timeout=timeout)
    if r.returncode != 0:
        raise RuntimeError(f"cargo test --no-run failed (exit {r.returncode}):\n{r.stderr[-2000:]}")
    return parse_cargo_test_executables(r.stdout)


def record_binary(
    binary: str | Path,
    out_path: str | Path,
    *,
    extra_args: list[str] | None = None,
    test_filter: str | None = None,
    timeout: float = 300.0,
    resign_copy: bool = False,
) -> list:
    from ..record.recorder import record

    argv = [str(Path(binary))]
    if test_filter:
        argv.append(test_filter)
    if extra_args:
        argv.extend(extra_args)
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
    fams = Counter(classify_cubecl_kernel(d.kernel) for d in ds)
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
                "family": classify_cubecl_kernel(f.kernel),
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
    ap = argparse.ArgumentParser(description="Record and analyse CubeCL / Burn Metal Rust tests")
    src_g = ap.add_mutually_exclusive_group(required=True)
    src_g.add_argument("--src", type=Path, help="Path to a cubecl/burn crate directory")
    src_g.add_argument("--bin", type=Path, help="Pre-built Rust test/harness executable")
    ap.add_argument("--pkg", default=None, help="Cargo package (-p) when using --src")
    ap.add_argument("--features", default="metal", help="Cargo features (default: metal)")
    ap.add_argument("--only", choices=sorted(CUBECL_CASES), default=None, help="Named test filter")
    ap.add_argument("--tag", default=DEFAULT_TAG, help="Output folder tag under out/targets/")
    ap.add_argument("--no-gpu", action="store_true", help="Skip stage A GPU replay")
    ap.add_argument("--no-sem", action="store_true", help="Skip stage B Lean evaluation")
    ap.add_argument("--resign-copy", action="store_true", help="Ad-hoc resign binary copy if hardened")
    ap.add_argument("--timeout", type=float, default=300.0, help="Recording timeout per binary (s)")
    ap.add_argument("extra", nargs="*", help="Extra arguments forwarded to the test binary")
    args = ap.parse_args(argv)

    out_dir = OUT / "targets" / args.tag
    out_dir.mkdir(parents=True, exist_ok=True)
    binaries = [args.bin] if args.bin else build_cargo_test_binaries(
        args.src, package=args.pkg, features=args.features,
    )
    if not binaries:
        print("cubecl: no test binaries found", file=sys.stderr)
        return 2
    tfilter = CUBECL_CASES[args.only].test_filter if args.only else None
    worst = 0
    for idx, b in enumerate(binaries):
        rec = out_dir / f"{b.stem}_{idx}.jsonl"
        t0 = time.monotonic()
        record_binary(b, rec, extra_args=args.extra, test_filter=tfilter,
                      timeout=args.timeout, resign_copy=args.resign_copy)
        summary = analyze_recording(rec, gpu=not args.no_gpu, sem=not args.no_sem)
        summary["binary"] = str(b)
        summary["seconds"] = round(time.monotonic() - t0, 3)
        log_row(out_dir / "results.jsonl", "cubecl", summary, 200)
        print(json.dumps(summary, indent=2))
        worst = max(worst, int(summary["exit_code"]))
    return worst


if __name__ == "__main__":
    raise SystemExit(main())
