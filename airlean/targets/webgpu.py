"""WebGPU Metal shader compiler target driver (`wgpu`/Naga, Dawn/Tint, ONNX Runtime WebGPU EP).

Records and analyses native macOS Apple Silicon WebGPU compute workloads without a browser:

1. **WGSL -> MSL compiler mode (`--wgsl FILE` or `--builtin NAME`)**: translates WGSL compute
   shaders to Metal Shading Language with `naga` (wgpu) or `tint` (Dawn) and runs the resulting
   MSL kernel through AIRLean's analysis pipeline (`airlean.analyze.run_pipeline`).
2. **Rust `wgpu` crate mode (`--wgpu-src DIR`)**: builds Rust `wgpu` test/example binaries via
   `cargo test --no-run --message-format=json`, records them with `WGPU_BACKEND=metal`, and
   analyses the recorded Naga-generated MSL dispatches.
3. **Native Dawn/wgpu binary mode (`--bin PATH`)**: records any prebuilt Dawn (Tint) or wgpu
   native Metal compute executable under AIRLean's recorder.
4. **ONNX Runtime WebGPU EP mode (`--ort-webgpu [--script PATH]`)**: records a Python script
   using ONNX Runtime's `WebGpuExecutionProvider` (Dawn/Metal backend) under AIRLean.

Usage:
    python -m airlean.targets.webgpu --list
    python -m airlean.targets.webgpu --wgsl shader.wgsl --compiler naga --entry main
    python -m airlean.targets.webgpu --wgpu-src /path/to/wgpu-crate [--pkg my_crate]
    python -m airlean.targets.webgpu --bin /path/to/dawn_compute_test [-- --filter Matmul]
    python -m airlean.targets.webgpu --ort-webgpu [--script run_ort.py]
"""
from __future__ import annotations

import argparse
import json
import re
import shutil
import struct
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

DEFAULT_TAG = "webgpu"


@dataclass(frozen=True)
class WGSLWorkload:
    name: str
    entry: str
    wgsl: str
    grid: tuple[int, int, int]
    tg: tuple[int, int, int]
    buffer_lengths: tuple[int, ...]
    description: str


WGSL_WORKLOADS: dict[str, WGSLWorkload] = {
    "vector_add_ok": WGSLWorkload(
        name="vector_add_ok",
        entry="main",
        wgsl="""
@group(0) @binding(0) var<storage, read> a: array<f32>;
@group(0) @binding(1) var<storage, read> b: array<f32>;
@group(0) @binding(2) var<storage, read_write> out: array<f32>;

@compute @workgroup_size(32)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x;
    if (i < arrayLength(&out)) {
        out[i] = a[i] + b[i];
    }
}
""".strip(),
        grid=(32, 1, 1),
        tg=(32, 1, 1),
        buffer_lengths=(32 * 4, 32 * 4, 32 * 4),
        description="Bounds-checked WGSL storage buffer vector addition",
    ),
    "vector_add_oob": WGSLWorkload(
        name="vector_add_oob",
        entry="main",
        wgsl="""
@group(0) @binding(0) var<storage, read> a: array<f32, 32>;
@group(0) @binding(1) var<storage, read_write> out: array<f32, 32>;

@compute @workgroup_size(32)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x;
    out[i + 1u] = a[i] * 2.0;
}
""".strip(),
        grid=(32, 1, 1),
        tg=(32, 1, 1),
        buffer_lengths=(32 * 4, 32 * 4),
        description="Intentional off-by-one WGSL storage write for compiler bounds-check audit",
    ),
    "workgroup_reduce_ok": WGSLWorkload(
        name="workgroup_reduce_ok",
        entry="main",
        wgsl="""
@group(0) @binding(0) var<storage, read> src: array<f32, 64>;
@group(0) @binding(1) var<storage, read_write> dst: array<f32, 64>;
var<workgroup> scratch: array<f32, 64>;

@compute @workgroup_size(64)
fn main(@builtin(local_invocation_id) lid: vec3<u32>) {
    let i = lid.x;
    scratch[i] = src[i];
    workgroupBarrier();
    dst[i] = scratch[63u - i];
}
""".strip(),
        grid=(64, 1, 1),
        tg=(64, 1, 1),
        buffer_lengths=(64 * 4, 64 * 4),
        description="Synchronized WGSL workgroup shared-memory reverse copy (2 SIMD groups)",
    ),
    "workgroup_reduce_race": WGSLWorkload(
        name="workgroup_reduce_race",
        entry="main",
        wgsl="""
@group(0) @binding(0) var<storage, read> src: array<f32, 64>;
@group(0) @binding(1) var<storage, read_write> dst: array<f32, 64>;
var<workgroup> scratch: array<f32, 64>;

@compute @workgroup_size(64)
fn main(@builtin(local_invocation_id) lid: vec3<u32>) {
    let i = lid.x;
    scratch[i] = src[i];
    dst[i] = scratch[63u - i];
}
""".strip(),
        grid=(64, 1, 1),
        tg=(64, 1, 1),
        buffer_lengths=(64 * 4, 64 * 4),
        description="Unsynchronized WGSL workgroup shared-memory race (missing workgroupBarrier)",
    ),
}

_KERNEL_FAMILIES: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("matmul", ("matmul", "gemm", "mm_", "dot")),
    ("reduce", ("reduce", "sum", "scan", "prefix", "softmax", "argmax")),
    ("conv", ("conv", "im2col", "pool")),
    ("atomic", ("atomic", "hist", "scatter")),
    ("elementwise", ("add", "mul", "relu", "gelu", "elem", "unary", "binary", "main")),
)

ORT_WEBGPU_SMOKE = """
import numpy as np
import onnxruntime as ort

avail = ort.get_available_providers()
if "WebGpuExecutionProvider" not in avail:
    raise SystemExit(f"WebGpuExecutionProvider not available (installed: {avail})")
print("ort-webgpu available:", avail)
""".strip()


def classify_webgpu_kernel(name: str) -> str:
    low = (name or "").lower()
    for fam, needles in _KERNEL_FAMILIES:
        if any(tok in low for tok in needles):
            return fam
    return "other"


def detect_shader_translator(source: str | None) -> str:
    """Identify whether recorded MSL was emitted by Naga (wgpu), Tint (Dawn), or raw MSL."""
    src = source or ""
    if "tint_module_vars" in src or "tint_array<" in src or "tint_symbol" in src:
        return "tint"
    if "_buffer_sizes" in src or "Naga" in src or "metal::uint3 _e" in src or "struct type_" in src:
        return "naga"
    return "msl"


def find_wgsl_compiler(compiler: str = "auto") -> tuple[str, Path] | None:
    """Locate `naga` (wgpu) or `tint` (Dawn) CLI binary on PATH."""
    order = ("naga", "tint") if compiler == "auto" else (compiler,)
    for name in order:
        exe = shutil.which(name)
        if exe:
            return name, Path(exe)
    return None


def compile_wgsl_to_msl(
    wgsl_path: str | Path,
    out_metal: str | Path,
    *,
    compiler: str = "auto",
    entry: str | None = None,
    compiler_bin: str | Path | None = None,
    timeout: float = 120.0,
) -> tuple[str, Path]:
    """Translate a `.wgsl` file to `.metal` via `naga` or `tint` and return `(tool_name, msl_path)`."""
    src = Path(wgsl_path)
    dst = Path(out_metal)
    dst.parent.mkdir(parents=True, exist_ok=True)
    if compiler_bin is not None:
        exe = Path(compiler_bin)
        tool = compiler if compiler in ("naga", "tint") else ("tint" if "tint" in exe.name.lower() else "naga")
    else:
        found = find_wgsl_compiler(compiler)
        if found is None:
            raise FileNotFoundError(
                f"no WGSL->MSL compiler found for {compiler!r}; install `naga-cli` (`cargo install naga-cli`) "
                "or Google Dawn `tint` CLI"
            )
        tool, exe = found

    if tool == "naga":
        cmd = [str(exe), str(src), str(dst)]
        if entry:
            cmd += ["--entry-point", entry]
    elif tool == "tint":
        cmd = [str(exe), "--format", "msl", "-o", str(dst), str(src)]
    else:
        raise ValueError(f"unsupported WGSL compiler {tool!r}; expected 'naga' or 'tint'")

    r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    if r.returncode != 0:
        raise RuntimeError(f"{tool} WGSL->MSL failed (exit {r.returncode}): {(r.stderr or r.stdout)[-1500:]}")
    if not dst.is_file():
        raise RuntimeError(f"{tool} succeeded but did not produce {dst}")
    return tool, dst


def _extract_msl_kernel_name(msl_source: str, fallback: str = "main") -> str:
    m = re.search(r"\bkernel\s+void\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(", msl_source)
    return m.group(1) if m else fallback


def build_synthetic_dispatch_for_msl(
    msl_source: str,
    rec_path: Path,
    *,
    entry: str | None = None,
    grid: tuple[int, int, int] = (32, 1, 1),
    tg: tuple[int, int, int] = (32, 1, 1),
    buffer_lengths: tuple[int, ...] = (128, 128),
) -> Path:
    """Create a 1-dispatch synthetic recording for a translated MSL compute shader."""
    from ..dispatch import BufferBinding, Dispatch

    kernel = entry or _extract_msl_kernel_name(msl_source)
    buffers = []
    for idx, nbytes in enumerate(buffer_lengths):
        n_f32 = max(1, nbytes // 4)
        payload = struct.pack(f"<{n_f32}f", *[float(i + 1) * 0.25 for i in range(n_f32)])[:nbytes]
        buffers.append(
            BufferBinding(
                idx,
                nbytes,
                buffer_id=f"0x{idx + 1:x}",
                alloc_length=nbytes,
                data=payload,
                data_valid=True,
            )
        )
    rec_path.parent.mkdir(parents=True, exist_ok=True)
    rec_path.write_text(
        Dispatch(
            kernel=kernel,
            seq=0,
            pid=1,
            library_kind="source",
            source=msl_source,
            dispatch_kind="threads",
            grid=grid,
            threads_per_threadgroup=tg,
            buffers=buffers,
        ).to_json()
        + "\n",
        encoding="utf-8",
    )
    return rec_path


def build_wgpu_test_binaries(
    crate_dir: str | Path,
    *,
    package: Optional[str] = None,
    features: str = "",
    release: bool = True,
    timeout: float = 900.0,
) -> list[Path]:
    """Compile Rust `wgpu` compute test binaries and return executable paths."""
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
    timeout: float = 300.0,
    resign_copy: bool = False,
) -> list:
    """Record a native `wgpu` or Dawn compute executable with `WGPU_BACKEND=metal`."""
    from ..record.recorder import record

    bin_path = Path(binary)
    if not bin_path.exists():
        raise FileNotFoundError(f"WebGPU binary not found: {bin_path}")
    argv = [str(bin_path), *(extra_args or [])]
    return record(
        argv,
        out_path,
        timeout=timeout,
        check=False,
        partial=True,
        resign_copy=resign_copy,
        env={"WGPU_BACKEND": "metal"},
    )


def record_ort_webgpu(
    out_path: str | Path,
    *,
    python: str | None = None,
    script: str | Path | None = None,
    extra_args: list[str] | None = None,
    timeout: float = 300.0,
) -> list:
    """Record a Python ONNX Runtime WebGPU EP workload under AIRLean."""
    from ..record.recorder import record

    py = python or sys.executable
    if script is not None:
        sp = Path(script)
        if not sp.is_file():
            raise FileNotFoundError(f"ONNX Runtime WebGPU script not found: {sp}")
        argv = [py, str(sp), *(extra_args or [])]
    else:
        argv = [py, "-c", ORT_WEBGPU_SMOKE]
    return record(argv, out_path, timeout=timeout, check=False, partial=True)


def analyze_recording(
    rec_path: str | Path,
    *,
    gpu: bool = True,
    sem: bool = True,
    gpu_workers: int = 2,
    workers: int = 2,
) -> dict:
    """Run AIRLean's analysis pipeline on a WebGPU Metal recording."""
    from .. import analyze, recording

    ds = list(recording.iter_dispatches(rec_path))
    uniquify_kernel_names(ds)
    fams = Counter(classify_webgpu_kernel(d.kernel) for d in ds)
    translators = Counter(detect_shader_translator(d.source) for d in ds)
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
        "translators": dict(sorted(translators.items())),
        "findings": [
            {
                "kind": f.kind,
                "tier": f.tier,
                "kernel": f.kernel,
                "family": classify_webgpu_kernel(f.kernel),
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
    ap = argparse.ArgumentParser(description="Record and analyse WebGPU (wgpu/Naga, Dawn/Tint, ORT WebGPU) Metal compute kernels")
    mode = ap.add_mutually_exclusive_group(required=False)
    mode.add_argument("--list", action="store_true", help="List built-in WGSL compute workloads and exit")
    mode.add_argument("--wgsl", type=Path, help="Compile a WGSL compute shader via naga/tint and analyse its MSL")
    mode.add_argument("--builtin", choices=sorted(WGSL_WORKLOADS), help="Compile and analyse a built-in WGSL workload")
    mode.add_argument("--wgpu-src", type=Path, help="Build and record a Rust wgpu crate with WGPU_BACKEND=metal")
    mode.add_argument("--bin", type=Path, help="Record a native Dawn or wgpu Metal compute executable")
    mode.add_argument("--ort-webgpu", action="store_true", help="Record an ONNX Runtime WebGPU EP Python workload")
    ap.add_argument("--compiler", choices=("auto", "naga", "tint"), default="auto", help="WGSL->MSL compiler")
    ap.add_argument("--compiler-bin", type=Path, default=None, help="Explicit path to naga or tint binary")
    ap.add_argument("--entry", default=None, help="Compute entry point name for --wgsl")
    ap.add_argument("--pkg", default=None, help="Cargo package (-p) when using --wgpu-src")
    ap.add_argument("--features", default="", help="Cargo features when using --wgpu-src")
    ap.add_argument("--script", type=Path, default=None, help="Python script for --ort-webgpu")
    ap.add_argument("--python", default=None, help="Python interpreter for --ort-webgpu")
    ap.add_argument("--tag", default=DEFAULT_TAG, help="Output folder tag under out/targets/")
    ap.add_argument("--no-gpu", action="store_true", help="Skip stage A GPU replay")
    ap.add_argument("--no-sem", action="store_true", help="Skip stage B Lean evaluation")
    ap.add_argument("--resign-copy", action="store_true", help="Ad-hoc resign binary copy if hardened")
    ap.add_argument("--timeout", type=float, default=300.0, help="Timeout per build/record (s)")
    ap.add_argument("extra", nargs=argparse.REMAINDER, help="Extra arguments forwarded to --bin/--script (after --)")
    args = ap.parse_args(argv)

    if args.list:
        for name, wl in sorted(WGSL_WORKLOADS.items()):
            print(f"{name:24s} {wl.description}")
        return 0

    if not any((args.wgsl, args.builtin, args.wgpu_src, args.bin, args.ort_webgpu)):
        ap.error("choose one of --list, --wgsl, --builtin, --wgpu-src, --bin, or --ort-webgpu")

    extra = list(args.extra)
    if extra and extra[0] == "--":
        extra = extra[1:]

    out_dir = OUT / "targets" / args.tag
    out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()

    if args.wgsl or args.builtin:
        if args.builtin:
            wl = WGSL_WORKLOADS[args.builtin]
            wgsl_path = out_dir / f"{wl.name}.wgsl"
            wgsl_path.write_text(wl.wgsl + "\n", encoding="utf-8")
            entry = args.entry or wl.entry
            grid, tg, blens = wl.grid, wl.tg, wl.buffer_lengths
            stem = wl.name
        else:
            wgsl_path = args.wgsl
            entry = args.entry
            grid, tg, blens = (32, 1, 1), (32, 1, 1), (128, 128)
            stem = wgsl_path.stem
        try:
            tool, msl_path = compile_wgsl_to_msl(
                wgsl_path,
                out_dir / f"{stem}.metal",
                compiler=args.compiler,
                entry=entry,
                compiler_bin=args.compiler_bin,
                timeout=args.timeout,
            )
        except Exception as exc:  # noqa: BLE001
            print(f"webgpu: {exc}", file=sys.stderr)
            return 4
        rec = build_synthetic_dispatch_for_msl(
            msl_path.read_text(encoding="utf-8"),
            out_dir / f"{stem}.jsonl",
            entry=entry,
            grid=grid,
            tg=tg,
            buffer_lengths=blens,
        )
        summary = analyze_recording(rec, gpu=not args.no_gpu, sem=not args.no_sem)
        summary["compiler"] = tool
        summary["msl"] = str(msl_path)
        summary["seconds"] = round(time.monotonic() - t0, 3)
        log_row(out_dir / "results.jsonl", "webgpu", summary, 200)
        print(json.dumps(summary, indent=2))
        return int(summary["exit_code"])

    if args.ort_webgpu:
        rec = out_dir / "ort_webgpu.jsonl"
        try:
            record_ort_webgpu(rec, python=args.python, script=args.script, extra_args=extra, timeout=args.timeout)
        except Exception as exc:  # noqa: BLE001
            print(f"webgpu: {exc}", file=sys.stderr)
            return 4
        summary = analyze_recording(rec, gpu=not args.no_gpu, sem=not args.no_sem)
        summary["mode"] = "ort-webgpu"
        summary["seconds"] = round(time.monotonic() - t0, 3)
        log_row(out_dir / "results.jsonl", "webgpu", summary, 200)
        print(json.dumps(summary, indent=2))
        return int(summary["exit_code"])

    binaries = [args.bin] if args.bin else build_wgpu_test_binaries(
        args.wgpu_src, package=args.pkg, features=args.features, timeout=args.timeout,
    )
    if not binaries:
        print("webgpu: no test binaries found", file=sys.stderr)
        return 2
    worst = 0
    for idx, b in enumerate(binaries):
        rec = out_dir / f"{b.stem}_{idx}.jsonl"
        record_binary(b, rec, extra_args=extra, timeout=args.timeout, resign_copy=args.resign_copy)
        summary = analyze_recording(rec, gpu=not args.no_gpu, sem=not args.no_sem)
        summary["binary"] = str(b)
        summary["seconds"] = round(time.monotonic() - t0, 3)
        log_row(out_dir / "results.jsonl", "webgpu", summary, 200)
        print(json.dumps(summary, indent=2))
        worst = max(worst, int(summary["exit_code"]))
    return worst


if __name__ == "__main__":
    raise SystemExit(main())
