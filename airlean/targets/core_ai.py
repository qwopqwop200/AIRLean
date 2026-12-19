"""Core AI / custom Apple Silicon Metal kernel target driver.

Records and analyses custom Metal compute kernels (standalone `.metal`/`.metallib` harnesses,
Core ML custom Metal layers, or MLX custom kernel extensions), separating custom kernels from
Apple-owned framework dispatches (`pipeline.apple_origin`) so Apple kernels remain capped at
SUSPECT while custom kernels receive full Stage A and Stage B analysis.

Usage:
    python -m airlean.targets.core_ai --cmd python my_custom_layer.py
    python -m airlean.targets.core_ai --analyze out/targets/core_ai/run.jsonl
"""
from __future__ import annotations

import argparse
import json
import time
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

from ..errors import exit_code
from ..paths import OUT
from .driver import log_row, uniquify_kernel_names

DEFAULT_TAG = "core_ai"


@dataclass(frozen=True)
class CoreAICase:
    name: str
    description: str


CORE_AI_CASES: dict[str, CoreAICase] = {
    "attention": CoreAICase("attention", "Custom Flash/Paged/GQA attention Metal kernels"),
    "matmul": CoreAICase("matmul", "Custom tiled/cooperative-tensor/quantized GEMM kernels"),
    "quant": CoreAICase("quant", "Custom MX/FP8/FP4/INT4 dequantize and block-scale kernels"),
    "norm": CoreAICase("norm", "Custom RMSNorm/LayerNorm/Softmax reduction kernels"),
    "rope": CoreAICase("rope", "Custom rotary positional embedding and KV-cache kernels"),
}

_KERNEL_FAMILIES: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("attention", ("attention", "sdpa", "flash", "paged", "gqa", "mha")),
    ("matmul", ("matmul", "gemm", "gemv", "mm_", "mma", "mpp")),
    ("quant", ("quant", "dequant", "fp4", "fp8", "mxfp", "q4", "q8", "int4", "scale")),
    ("norm", ("norm", "rmsnorm", "layernorm", "softmax", "groupnorm")),
    ("rope", ("rope", "rotary", "kv_cache", "kvcache")),
    ("conv", ("conv", "im2col", "depthwise")),
    ("elementwise", ("silu", "gelu", "swiglu", "geglu", "add", "mul", "cast", "copy")),
)


def classify_core_ai_kernel(name: str) -> str:
    low = (name or "").lower()
    for fam, needles in _KERNEL_FAMILIES:
        if any(tok in low for tok in needles):
            return fam
    return "other"


def record_command(
    argv: list[str],
    out_path: str | Path,
    *,
    timeout: float = 300.0,
    resign_copy: bool = False,
) -> list:
    """Record an arbitrary Core AI / custom Metal kernel program under the AIRLean recorder."""
    from ..record.recorder import record

    return record(argv, out_path, timeout=timeout, check=False, partial=True, resign_copy=resign_copy)


def analyze_recording(
    rec_path: str | Path,
    *,
    gpu: bool = True,
    sem: bool = True,
    gpu_workers: int = 2,
    workers: int = 2,
    custom_only: bool = True,
) -> dict:
    """Analyse a Core AI recording, splitting custom kernels from Apple framework dispatches."""
    from airlean import analyze
    from airlean.engine import pipeline
    from airlean.record import reader as recording

    ds = list(recording.iter_dispatches(rec_path))
    uniquify_kernel_names(ds)

    custom_ds = []
    apple_count = 0
    for d in ds:
        if pipeline.apple_origin(d):
            apple_count += 1
        else:
            custom_ds.append(d)

    target_ds = custom_ds if custom_only else ds
    fams = Counter(classify_core_ai_kernel(d.kernel) for d in target_ds)

    res = analyze.run_pipeline(
        ds,
        rec_path,
        analyze.Options(
            gpu=gpu,
            sem=sem,
            gpu_workers=gpu_workers,
            workers=workers,
            diffexec_sample=0,
            only={d.key() for d in target_ds} if custom_only else None,
        ),
    ) if target_ds else None

    findings = [
        {
            "kernel": f.kernel,
            "family": classify_core_ai_kernel(f.kernel),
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
        "custom_dispatches": len(custom_ds),
        "apple_dispatches": apple_count,
        "analysed_dispatches": len(target_ds),
        "families": dict(sorted(fams.items())),
        "findings": findings,
        "exit_code": exit_code(res.findings, res.status) if res else 0,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Record and analyse Core AI custom Metal kernels.")
    ap.add_argument("--analyze", type=Path, help="Analyse an existing recording JSONL")
    ap.add_argument("--out", type=Path, default=OUT / "targets" / DEFAULT_TAG, help="Output directory")
    ap.add_argument("--no-gpu", action="store_true", help="Skip Stage A GPU replay")
    ap.add_argument("--no-sem", action="store_true", help="Skip Stage B Lean evaluator")
    ap.add_argument("--include-apple", action="store_true", help="Also pass Apple-origin dispatches (capped SUSPECT)")
    ap.add_argument("--timeout", type=float, default=300.0)
    ap.add_argument("--resign-copy", action="store_true")
    ap.add_argument("--cmd", nargs=argparse.REMAINDER, help="Command to record (after --cmd)")
    args = ap.parse_args(argv)

    t0 = time.monotonic()
    if args.analyze is not None:
        rec = args.analyze
    elif args.cmd:
        args.out.mkdir(parents=True, exist_ok=True)
        rec = args.out / "core_ai.jsonl"
        record_command(args.cmd, rec, timeout=args.timeout, resign_copy=args.resign_copy)
    else:
        ap.error("specify --cmd ... or --analyze RECORDING.jsonl")
        return 2

    summary = analyze_recording(
        rec,
        gpu=not args.no_gpu,
        sem=not args.no_sem,
        custom_only=not args.include_apple,
    )
    summary["elapsed_s"] = round(time.monotonic() - t0, 2)
    args.out.mkdir(parents=True, exist_ok=True)
    log_row(args.out / "summary.jsonl", "core_ai", summary, 200)
    print(json.dumps(summary, indent=2))
    return int(summary["exit_code"])


if __name__ == "__main__":
    raise SystemExit(main())
