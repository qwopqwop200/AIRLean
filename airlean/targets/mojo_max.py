"""Mojo / MAX Metal AIR-only capture target driver (8-21 / K).

Mojo and MAX ship a closed-source compiler binary under Modular's license terms. This driver
does NOT download, bundle, or redistribute Mojo/MAX or any generated AIR bitcode; it only
interposes a user-supplied local `mojo`/`max` executable, writes AIR-only recordings under
the gitignored `out/` tree, and analyses the captured Metal AIR launches with AIRLean.

Before using this driver, verify that your local Mojo/MAX installation and intended use comply
with Modular's current license terms. If Mojo/MAX is not installed locally, discovery returns
`None` and callers skip cleanly.

Usage:
    python -m airlean.targets.mojo_max --script my_kernel.mojo [--out out/targets/mojo_max]
    python -m airlean.targets.mojo_max --analyze out/targets/mojo_max/mojo_max.jsonl
"""
from __future__ import annotations

import argparse
import json
import shutil
import time
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Optional

from ..errors import exit_code
from ..paths import OUT
from .driver import log_row, uniquify_kernel_names

DEFAULT_TAG = "mojo_max"

MODULAR_LICENSE_NOTICE = (
    "Mojo/MAX uses a closed-source compiler binary governed by Modular's license terms. "
    "AIRLean only records user-installed local executions into out/ (never committed); "
    "verify your license terms before running."
)


@dataclass(frozen=True)
class MojoToolchain:
    mojo: Optional[Path]
    max_cli: Optional[Path]

    @property
    def available(self) -> bool:
        return self.mojo is not None or self.max_cli is not None


_KERNEL_FAMILIES: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("matmul", ("matmul", "gemm", "mma", "dot")),
    ("attention", ("attention", "sdpa", "flash", "mha")),
    ("reduce", ("reduce", "sum", "softmax", "norm", "mean")),
    ("conv", ("conv", "im2col")),
    ("quant", ("quant", "dequant", "fp8", "fp4", "int4", "q4", "q8")),
    ("elementwise", ("elem", "map", "add", "mul", "relu", "silu", "gelu", "cast")),
)


def classify_mojo_kernel(name: str) -> str:
    low = (name or "").lower()
    for fam, needles in _KERNEL_FAMILIES:
        if any(tok in low for tok in needles):
            return fam
    return "other"


def discover_mojo_toolchain(*, search_path: Optional[str] = None) -> MojoToolchain:
    """Locate locally installed `mojo` and `max` binaries without modifying or downloading anything."""
    m = shutil.which("mojo", path=search_path)
    mx = shutil.which("max", path=search_path)
    return MojoToolchain(
        mojo=Path(m) if m else None,
        max_cli=Path(mx) if mx else None,
    )


def build_mojo_argv(
    script: str | Path,
    *,
    toolchain: Optional[MojoToolchain] = None,
    extra_args: list[str] | None = None,
) -> list[str]:
    tc = toolchain or discover_mojo_toolchain()
    if tc.mojo is None:
        raise FileNotFoundError(
            "Local `mojo` executable not found on PATH. " + MODULAR_LICENSE_NOTICE
        )
    argv = [str(tc.mojo), "run", str(Path(script))]
    if extra_args:
        argv.extend(extra_args)
    return argv


def record_air_only(
    argv: list[str],
    out_path: str | Path,
    *,
    timeout: float = 300.0,
    resign_copy: bool = False,
) -> list:
    """Record a local Mojo/MAX Metal program capturing AIR/metallib launches for analysis."""
    from ..record.recorder import record

    return record(argv, out_path, timeout=timeout, check=False, partial=True, resign_copy=resign_copy)


def analyze_air_recording(
    rec_path: str | Path,
    *,
    gpu: bool = True,
    sem: bool = True,
    gpu_workers: int = 2,
    workers: int = 2,
) -> dict:
    """Analyse a locally captured Mojo/MAX AIR recording."""
    from .. import analyze, recording

    ds = list(recording.iter_dispatches(rec_path))
    uniquify_kernel_names(ds)
    fams = Counter(classify_mojo_kernel(d.kernel) for d in ds)
    air_backed = sum(1 for d in ds if bool(d.library_path or d.source))

    res = analyze.run_pipeline(
        ds,
        rec_path,
        analyze.Options(gpu=gpu, sem=sem, gpu_workers=gpu_workers, workers=workers, diffexec_sample=0),
    ) if ds else None

    findings = [
        {
            "kernel": f.kernel,
            "family": classify_mojo_kernel(f.kernel),
            "tier": f.tier,
            "kind": f.kind,
            "message": f.message,
            "details": f.details,
        }
        for f in (res.findings if res else [])
    ]

    return {
        "recording": str(rec_path),
        "dispatches": len(ds),
        "air_backed_dispatches": air_backed,
        "families": dict(sorted(fams.items())),
        "findings": findings,
        "license_notice": MODULAR_LICENSE_NOTICE,
        "exit_code": exit_code(res.findings, res.status) if res else 0,
    }


def main(argv: Optional[list[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="AIR-only capture and analysis for local Mojo/MAX Metal kernels.")
    ap.add_argument("--script", type=Path, help="Local .mojo script to execute under the recorder")
    ap.add_argument("--analyze", type=Path, help="Analyse an existing local AIR recording JSONL")
    ap.add_argument("--out", type=Path, default=OUT / "targets" / DEFAULT_TAG, help="Output directory (under out/)")
    ap.add_argument("--no-gpu", action="store_true")
    ap.add_argument("--no-sem", action="store_true")
    ap.add_argument("--timeout", type=float, default=300.0)
    ap.add_argument("--resign-copy", action="store_true")
    ap.add_argument("--extra", nargs="*", default=[])
    args = ap.parse_args(argv)

    t0 = time.monotonic()
    if args.analyze is not None:
        rec = args.analyze
    elif args.script is not None:
        tc = discover_mojo_toolchain()
        if not tc.available or tc.mojo is None:
            print(json.dumps({"skipped": True, "reason": "mojo not installed", "notice": MODULAR_LICENSE_NOTICE}))
            return 0
        args.out.mkdir(parents=True, exist_ok=True)
        rec = args.out / "mojo_max.jsonl"
        record_air_only(build_mojo_argv(args.script, toolchain=tc, extra_args=args.extra), rec,
                        timeout=args.timeout, resign_copy=args.resign_copy)
    else:
        ap.error("specify --script FILE.mojo or --analyze RECORDING.jsonl")
        return 2

    summary = analyze_air_recording(rec, gpu=not args.no_gpu, sem=not args.no_sem)
    summary["elapsed_s"] = round(time.monotonic() - t0, 2)
    args.out.mkdir(parents=True, exist_ok=True)
    log_row(args.out / "summary.jsonl", "mojo_max", summary, 200)
    print(json.dumps(summary, indent=2))
    return int(summary["exit_code"])


if __name__ == "__main__":
    raise SystemExit(main())
