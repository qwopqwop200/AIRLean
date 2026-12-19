"""Multimodal & audio MLX model target driver (`mlx-vlm`, `mlx-audio`/Kokoro).

Records and analyses vision-language (ViT patch embed + cross/causal attention) and
audio/TTS (Kokoro-style Conv1d/ConvTranspose1d + AdaIN + ISTFT, Conformer + STFT) MLX
workloads on Apple Silicon through `airlean.analyze.run_pipeline`.

Runs either:
1. **Self-contained random-weight MLX workloads (`--workload NAME`)**: zero external downloads,
   requiring only `mlx` (`vlm_vit_fp16`, `vlm_vit_bf16`, `audio_kokoro_fp16`, `audio_mel_bf16`).
2. **Optional upstream `mlx-vlm` / `mlx-audio` checkpoints (`--mlx-vlm-repo` / `--mlx-audio-repo`)**:
   when `mlx_vlm` or `mlx_audio` is installed locally, records real checkpoint inference under AIRLean.

Usage:
    python -m airlean.targets.mlx_multimodal --list
    python -m airlean.targets.mlx_multimodal --workload vlm_vit_fp16 [--no-gpu]
    python -m airlean.targets.mlx_multimodal --workload audio_kokoro_fp16
    python -m airlean.targets.mlx_multimodal --mlx-vlm-repo mlx-community/SmolVLM-256M-Instruct-bf16
    python -m airlean.targets.mlx_multimodal --mlx-audio-repo mlx-community/Kokoro-82M-bf16
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from collections import Counter
from pathlib import Path

from ..errors import exit_code
from ..paths import OUT
from .driver import log_row, uniquify_kernel_names
from .models import TARGETS

DEFAULT_TAG = "mlx_multimodal"

WORKLOAD_MAP: dict[str, str] = {
    "vlm_vit_fp16": "mlx_vlm_vit_fp16",
    "vlm_vit_bf16": "mlx_vlm_vit_bf16",
    "audio_kokoro_fp16": "mlx_audio_kokoro_fp16",
    "audio_mel_bf16": "mlx_audio_mel_bf16",
}

_KERNEL_FAMILIES: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("fft", ("fft", "rfft", "irfft")),
    ("conv", ("conv", "im2col", "winograd", "gemm_conv")),
    ("attention", ("sdpa", "attention", "softmax", "rope")),
    ("quant", ("qmm", "qmv", "quant", "dequant", "affine_q")),
    ("matmul", ("gemm", "gemv", "matmul", "steel_gemm")),
    ("norm", ("norm", "rms_norm", "layer_norm")),
    ("elementwise", ("unary", "binary", "silu", "gelu", "cos", "sin", "exp")),
)


def classify_multimodal_kernel(name: str) -> str:
    low = (name or "").lower()
    for fam, needles in _KERNEL_FAMILIES:
        if any(tok in low for tok in needles):
            return fam
    return "other"


def workload_program(name: str) -> str:
    if name not in WORKLOAD_MAP:
        raise ValueError(f"unknown MLX multimodal workload {name!r}; expected one of {sorted(WORKLOAD_MAP)}")
    return TARGETS[WORKLOAD_MAP[name]].program


def _mlx_vlm_repo_program(repo: str, prompt: str, max_tokens: int) -> str:
    return (
        "import numpy as np\n"
        "from PIL import Image\n"
        "from mlx_vlm import generate, load\n"
        f"model, proc = load({repo!r})\n"
        "img = Image.fromarray(np.zeros((64, 64, 3), dtype=np.uint8))\n"
        f"out = generate(model, proc, {prompt!r}, image=img, max_tokens={int(max_tokens)}, verbose=False)\n"
        "print(str(out)[:120])\n"
    )


def _mlx_audio_repo_program(repo: str, text: str) -> str:
    return (
        "from mlx_audio.tts.utils import load_model\n"
        f"model = load_model({repo!r})\n"
        f"res = list(model.generate(text={text!r}))\n"
        "print('segments:', len(res))\n"
    )


def record_program(
    program: str,
    out_path: str | Path,
    *,
    python: str | None = None,
    snapshot_max: int = 4 << 20,
    timeout: float = 300.0,
) -> dict:
    """Record an MLX multimodal/audio Python snippet under AIRLean."""
    from ..record.recorder import record

    py = python or sys.executable
    out = Path(out_path)
    out.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()
    ds = record(
        [py, "-c", program],
        out,
        snapshot=True,
        dedupe_n=2,
        snapshot_max=snapshot_max,
        check=False,
        timeout=timeout,
    )
    st = record.last_status
    return {
        "recording": str(out),
        "dispatches": len(ds),
        "kernels": len({d.kernel for d in ds}),
        "families": dict(sorted(Counter(classify_multimodal_kernel(d.kernel) for d in ds).items())),
        "program_ok": st.ok(),
        "program": st.describe(),
        "stderr_tail": record.last_stderr[-400:],
        "seconds": round(time.monotonic() - t0, 3),
    }


def analyze_recording(
    rec_path: str | Path,
    *,
    gpu: bool = True,
    sem: bool = True,
    workers: int = 2,
    sem_time_limit: float = 10.0,
    max_per_kernel: int = 2,
) -> dict:
    """Analyse recorded MLX multimodal/audio dispatches through `airlean.analyze.run_pipeline`."""
    from airlean import analyze
    from airlean.record import reader as recording

    from .ggml import select_per_kernel

    ds = list(recording.iter_dispatches(rec_path))
    uniquify_kernel_names(ds)
    sel = select_per_kernel(ds, max_per_kernel) if max_per_kernel > 0 else ds
    fams = Counter(classify_multimodal_kernel(d.kernel) for d in sel)
    res = analyze.run_pipeline(
        ds,
        rec_path,
        analyze.Options(
            gpu=gpu,
            sem=sem,
            workers=workers,
            sem_time_limit=sem_time_limit,
            diffexec_sample=0,
            only=None if len(sel) == len(ds) else {d.key() for d in sel},
        ),
    )
    return {
        "recording": str(rec_path),
        "dispatches": len(ds),
        "selected": len(sel),
        "kernels": len({d.kernel for d in sel}),
        "families": dict(sorted(fams.items())),
        "findings": [
            {
                "kind": f.kind,
                "tier": f.tier,
                "kernel": f.kernel,
                "family": classify_multimodal_kernel(f.kernel),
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
    ap = argparse.ArgumentParser(description="Record and analyse MLX multimodal (VLM) and audio/Kokoro targets")
    mode = ap.add_mutually_exclusive_group(required=False)
    mode.add_argument("--list", action="store_true", help="List built-in self-contained VLM/audio workloads")
    mode.add_argument("--workload", choices=sorted(WORKLOAD_MAP), help="Built-in self-contained MLX workload")
    mode.add_argument("--all", action="store_true", help="Run all built-in VLM and audio workloads")
    mode.add_argument("--mlx-vlm-repo", default=None, help="Run real mlx-vlm inference on a HuggingFace repo/path")
    mode.add_argument("--mlx-audio-repo", default=None, help="Run real mlx-audio/Kokoro TTS on a HuggingFace repo/path")
    ap.add_argument("--prompt", default="Describe this image briefly.", help="Prompt for --mlx-vlm-repo")
    ap.add_argument("--text", default="Hello from Apple Silicon.", help="Text for --mlx-audio-repo")
    ap.add_argument("--max-tokens", type=int, default=8, help="Max tokens for --mlx-vlm-repo")
    ap.add_argument("--python", default=None, help="Python interpreter with mlx (and optional mlx-vlm/mlx-audio)")
    ap.add_argument("--tag", default=DEFAULT_TAG, help="Output folder tag under out/targets/")
    ap.add_argument("--no-gpu", action="store_true", help="Skip stage A GPU replay")
    ap.add_argument("--no-sem", action="store_true", help="Skip stage B Lean evaluation")
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--sem-time-limit", type=float, default=10.0)
    ap.add_argument("--max-per-kernel", type=int, default=2)
    ap.add_argument("--timeout", type=float, default=300.0)
    args = ap.parse_args(argv)

    if args.list:
        for name, tgt_key in sorted(WORKLOAD_MAP.items()):
            print(f"{name:22s} {TARGETS[tgt_key].note}")
        return 0

    out_dir = OUT / "targets" / args.tag
    out_dir.mkdir(parents=True, exist_ok=True)

    runs: list[tuple[str, str]] = []
    if args.mlx_vlm_repo:
        runs.append(("mlx_vlm_repo", _mlx_vlm_repo_program(args.mlx_vlm_repo, args.prompt, args.max_tokens)))
    elif args.mlx_audio_repo:
        runs.append(("mlx_audio_repo", _mlx_audio_repo_program(args.mlx_audio_repo, args.text)))
    elif args.all:
        runs = [(k, workload_program(k)) for k in sorted(WORKLOAD_MAP)]
    else:
        chosen = args.workload or "vlm_vit_fp16"
        runs = [(chosen, workload_program(chosen))]

    worst = 0
    for name, prog in runs:
        rec_path = out_dir / f"{name}.jsonl"
        rec = record_program(prog, rec_path, python=args.python, timeout=args.timeout)
        log_row(out_dir / "results.jsonl", "record", {"name": name, **rec}, 240)
        if not rec["program_ok"]:
            print(f"mlx_multimodal: {name} failed: {rec['program']}: {rec['stderr_tail']}", file=sys.stderr)
            worst = max(worst, 3)
            continue
        summary = analyze_recording(
            rec_path,
            gpu=not args.no_gpu,
            sem=not args.no_sem,
            workers=args.workers,
            sem_time_limit=args.sem_time_limit,
            max_per_kernel=args.max_per_kernel,
        )
        summary["name"] = name
        log_row(out_dir / "results.jsonl", "analyze", summary, 240)
        print(json.dumps(summary, indent=2))
        worst = max(worst, int(summary["exit_code"]))
    return worst


if __name__ == "__main__":
    raise SystemExit(main())
