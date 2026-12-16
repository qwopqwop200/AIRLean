"""stable-diffusion.cpp target driver (reusing the ggml Metal target).

Covers the diffusion-heavy ggml Metal kernels (conv2d/im2col, GROUP_NORM, UPSCALE,
PAD, SILU/GEGLU, attention) in two modes:

1. `sd-cli` mode: runs a `stable-diffusion.cpp` `sd-cli` (or `sd`) binary on a small
   random-weight checkpoint (or a user-supplied checkpoint via `--model`) with tiny
   64x64 / 2-step generation.
2. `ops` mode (default when `--sd-bin` is not given): reuses ggml's `test-backend-ops`
   binary from `airlean.targets.ggml` (`out/build/llama.cpp-b13115/build/bin`) on the
   diffusion operator subset (`SD_OPS_RUNS`: conv, GROUP_NORM, UPSCALE, attention).

Usage:
    python -m airlean.targets.sdcpp --bin <ggml-build/bin> [--runs sd_conv,sd_group_norm,sd_upscale]
    python -m airlean.targets.sdcpp --sd-bin <sd-cpp/build/bin/sd-cli> --model tiny.safetensors
"""
from __future__ import annotations

import argparse
import json
import struct
import sys
import time
from pathlib import Path

from ..paths import OUT, ggml_src
from . import ggml
from .driver import exit_status, log_row

DEFAULT_TAG = "sdcpp"

#: Diffusion-focused ggml Metal operator groups run via `test-backend-ops`.
SD_OPS_RUNS: dict[str, tuple[str, str]] = {
    "sd_conv": ("IM2COL,CONV_2D,CONV_2D_DW,CONV_TRANSPOSE_2D", ""),
    "sd_group_norm": ("GROUP_NORM", ""),
    "sd_upscale": ("UPSCALE,PAD", ""),
    "sd_attn_act": ("FLASH_ATTN_EXT,SILU,GEGLU", ""),
}


def write_tiny_safetensors(path: str | Path, tensors: dict[str, tuple[tuple[int, ...], bytes]] | None = None,
                           *, seed: int = 0) -> Path:
    """Write a minimal random-weight `.safetensors` checkpoint for smoke testing.

    `tensors` maps tensor name -> `(shape, float32_le_bytes)`. When omitted, creates
    a tiny synthetic set of conv2d, group_norm, and upscale weights (a few KiB).
    """
    import random

    out = Path(path)
    out.parent.mkdir(parents=True, exist_ok=True)
    if tensors is None:
        rng = random.Random(seed)
        specs = {
            "model.diffusion_model.input_blocks.0.0.weight": (4, 4, 3, 3),
            "model.diffusion_model.input_blocks.0.0.bias": (4,),
            "model.diffusion_model.out.0.weight": (4,),
            "model.diffusion_model.out.0.bias": (4,),
            "model.diffusion_model.out.2.weight": (4, 4, 3, 3),
            "model.diffusion_model.out.2.bias": (4,),
        }
        tensors = {}
        for name, shape in specs.items():
            n = 1
            for d in shape:
                n *= d
            vals = [rng.uniform(-0.05, 0.05) for _ in range(n)]
            tensors[name] = (shape, struct.pack(f"<{n}f", *vals))

    header: dict[str, dict] = {}
    chunks: list[bytes] = []
    offset = 0
    for name in sorted(tensors):
        shape, raw = tensors[name]
        end = offset + len(raw)
        header[name] = {"dtype": "F32", "shape": list(shape), "data_offsets": [offset, end]}
        chunks.append(raw)
        offset = end

    header_bytes = json.dumps(header, separators=(",", ":")).encode("utf-8")
    with out.open("wb") as fh:
        fh.write(struct.pack("<Q", len(header_bytes)))
        fh.write(header_bytes)
        for c in chunks:
            fh.write(c)
    return out


def sd_cli_argv(sd_bin: Path, model: Path, out_image: Path, *, width: int = 64, height: int = 64,
                steps: int = 2, seed: int = 1, prompt: str = "a red square") -> list[str]:
    """Build the command line for a tiny `sd-cli` diffusion inference run."""
    return [
        str(sd_bin),
        "-m", str(model),
        "-p", prompt,
        "-W", str(width),
        "-H", str(height),
        "--steps", str(steps),
        "--seed", str(seed),
        "-o", str(out_image),
    ]


def ops_argv(bin_dir: Path, name: str) -> list[str]:
    """Build the `test-backend-ops` command line for one diffusion op group."""
    ops, params = SD_OPS_RUNS[name]
    argv = [str(bin_dir / "test-backend-ops"), "test", "-b", "MTL0", "-o", ops]
    return argv + (["-p", params] if params else [])


def run_ops(bin_dir: Path, name: str, root: Path, snapshot_max: int, timeout: float) -> dict:
    """Record one diffusion op group via `test-backend-ops`."""
    from ..record.recorder import record

    argv = ops_argv(bin_dir, name)
    if not Path(argv[0]).exists():
        raise FileNotFoundError(f"test-backend-ops not found: {argv[0]}")
    out = root / "rec" / f"{name}.jsonl"
    out.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    ds = record(argv, out, snapshot=True, dedupe_n=2, snapshot_max=snapshot_max, check=False, timeout=timeout)
    text, err, st = record.last_stdout, record.last_stderr, record.last_status
    (root / "rec" / f"{name}.stdout.txt").write_text(text, encoding="utf-8")
    (root / "rec" / f"{name}.stderr.txt").write_text(err, encoding="utf-8")
    fails = ggml.tbo_failures(text)
    return {
        "run": name,
        "dispatches": len(ds),
        "kernels": len({d.kernel for d in ds}),
        "kernel_names": sorted({d.kernel for d in ds}),
        "program_ok": st.ok(),
        "program": st.describe(),
        "tbo_failures": len(fails),
        "secs": time.time() - t0,
    }


def run_sd_cli(sd_bin: Path, model: Path, root: Path, snapshot_max: int, timeout: float,
               *, width: int = 64, height: int = 64, steps: int = 2) -> dict:
    """Record a `sd-cli` inference run on `model`."""
    from ..record.recorder import record

    if not sd_bin.exists():
        raise FileNotFoundError(f"sd-cli binary not found: {sd_bin}")
    if not model.exists():
        raise FileNotFoundError(f"model checkpoint not found: {model}")
    out_img = root / "rec" / "sd_infer.png"
    out_rec = root / "rec" / "sd_infer.jsonl"
    out_rec.parent.mkdir(parents=True, exist_ok=True)
    argv = sd_cli_argv(sd_bin, model, out_img, width=width, height=height, steps=steps)
    t0 = time.time()
    ds = record(argv, out_rec, snapshot=True, dedupe_n=2, snapshot_max=snapshot_max, check=False, timeout=timeout)
    text, err, st = record.last_stdout, record.last_stderr, record.last_status
    (root / "rec" / "sd_infer.stdout.txt").write_text(text, encoding="utf-8")
    (root / "rec" / "sd_infer.stderr.txt").write_text(err, encoding="utf-8")
    return {
        "run": "sd_infer",
        "dispatches": len(ds),
        "kernels": len({d.kernel for d in ds}),
        "kernel_names": sorted({d.kernel for d in ds}),
        "program_ok": st.ok(),
        "program": st.describe(),
        "secs": time.time() - t0,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Record and analyse stable-diffusion.cpp / ggml diffusion kernels.")
    ap.add_argument("--tag", default=DEFAULT_TAG)
    ap.add_argument("--bin", default="", help="directory with test-backend-ops (default <$AIRLEAN_GGML_SRC>/build/bin)")
    ap.add_argument("--sd-bin", default="", help="path to stable-diffusion.cpp sd-cli binary")
    ap.add_argument("--model", default="", help="checkpoint file for --sd-bin (default: tiny synthetic safetensors)")
    ap.add_argument("--runs", default="sd_conv,sd_group_norm,sd_upscale",
                    help="comma-separated diffusion op groups (default: sd_conv,sd_group_norm,sd_upscale)")
    ap.add_argument("--no-record", action="store_true")
    ap.add_argument("--no-analyze", action="store_true")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--sem-time-limit", type=float, default=30.0)
    ap.add_argument("--max-per-kernel", type=int, default=4)
    ap.add_argument("--snapshot-max", type=int, default=2 << 20)
    ap.add_argument("--timeout", type=float, default=300.0)
    args = ap.parse_args(argv)

    root = OUT / "targets" / "sdcpp" / args.tag
    root.mkdir(parents=True, exist_ok=True)
    log_path = root / "driver.log"
    rows: list[dict] = []

    if args.sd_bin:
        names = ["sd_infer"]
        model = Path(args.model) if args.model else write_tiny_safetensors(root / "tiny_random.safetensors")
        if not args.no_record:
            try:
                r = run_sd_cli(Path(args.sd_bin), model, root, args.snapshot_max, args.timeout)
            except Exception as exc:
                r = {"run": "sd_infer", "error": f"record: {type(exc).__name__}: {exc}"[:2000]}
            rows.append(r)
            log_row(log_path, "record", r, 100000)
    else:
        bin_dir = Path(args.bin) if args.bin else ggml_src() / "build" / "bin"
        names = [x.strip() for x in args.runs.split(",") if x.strip()]
        bad = [n for n in names if n not in SD_OPS_RUNS]
        if bad:
            print(f"unknown sdcpp run(s): {', '.join(bad)} (valid: {', '.join(SD_OPS_RUNS)})", file=sys.stderr)
            return 2
        if not args.no_record:
            for name in names:
                try:
                    r = run_ops(bin_dir, name, root, args.snapshot_max, args.timeout)
                except Exception as exc:
                    r = {"run": name, "error": f"record: {type(exc).__name__}: {exc}"[:2000]}
                rows.append(r)
                log_row(log_path, "record", r, 100000)

    if not args.no_analyze:
        for name in names:
            try:
                a = ggml.analyze(root, name, args.workers, args.sem_time_limit, args.max_per_kernel)
            except Exception as exc:
                a = {"run": name, "error": f"analyze: {type(exc).__name__}: {exc}"[:2000]}
            rows.append(a)
            log_row(log_path, "analyze", a, 100000)

    return exit_status(rows, sum(r.get("bugs", 0) for r in rows))


if __name__ == "__main__":
    raise SystemExit(main())
