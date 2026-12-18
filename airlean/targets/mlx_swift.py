"""Native `mlx-swift` (`ml-explore/mlx-swift`) target driver.

Builds and records Swift Package Manager (`Package.swift`) / Xcode targets using
`mlx-swift` (or custom `MLXFast.metalKernel` Swift Metal compute executables) on
Apple Silicon, then analyses recorded dispatches through `airlean.analyze.run_pipeline`.

Three modes:

1. **SwiftPM package mode (`--package DIR`)**: inspects `Package.swift` via
   `swift package describe --type json`, builds with `swift build` (or `xcodebuild`
   when `--xcodebuild` is set so `.metallib` resource bundles are compiled cleanly),
   and records the resulting executable under AIRLean.
2. **Prebuilt executable mode (`--bin PATH`)**: records any built `mlx-swift` or Swift
   Metal binary directly (with optional `--resign-copy`).
3. **Self-contained Swift Metal smoke harness (`--smoke`)**: compiles a zero-dependency
   Swift `import Metal` compute harness via `swiftc` (clean or `--smoke-buggy`) and
   records + analyses it end-to-end on Apple Silicon.

Usage:
    python -m airlean.targets.mlx_swift --package /path/to/mlx-swift-examples [--product llm-tool]
    python -m airlean.targets.mlx_swift --bin /path/to/.build/release/mlx-swift-bench [-- --prompt hi]
    python -m airlean.targets.mlx_swift --smoke [--smoke-buggy]
"""
from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path
from typing import Optional

from ..errors import exit_code
from ..paths import OUT
from .driver import log_row, uniquify_kernel_names

DEFAULT_TAG = "mlx_swift"

_KERNEL_FAMILIES: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("matmul", ("gemm", "gemv", "matmul", "steel_gemm", "quantized_matmul", "qmm", "qmv")),
    ("fast_attn", ("sdpa", "attention", "rope", "rms_norm", "layer_norm", "softmax")),
    ("reduce", ("reduce", "sum", "arg_reduce", "argmax", "argmin", "scan", "cumsum")),
    ("quant", ("quant", "dequant", "affine_q", "q4", "q8")),
    ("conv", ("conv", "im2col", "winograd")),
    ("fft", ("fft", "rfft")),
    ("copy", ("copy", "contiguous", "gather", "scatter", "slice", "pad")),
    ("elementwise", ("unary", "binary", "ternary", "add", "mul", "silu", "gelu", "mlx_swift")),
)


def classify_mlx_swift_kernel(name: str) -> str:
    low = (name or "").lower()
    for fam, needles in _KERNEL_FAMILIES:
        if any(tok in low for tok in needles):
            return fam
    return "other"


def describe_swift_package(package_dir: str | Path, *, timeout: float = 120.0) -> dict:
    """Return parsed JSON output of `swift package describe --type json`."""
    pkg = Path(package_dir)
    if not (pkg / "Package.swift").is_file():
        raise FileNotFoundError(f"Package.swift not found under {pkg}")
    swift = shutil.which("swift")
    if not swift:
        raise FileNotFoundError("swift toolchain not found on PATH (install Xcode or Command Line Tools)")
    r = subprocess.run(
        [swift, "package", "describe", "--type", "json"],
        cwd=str(pkg),
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    if r.returncode != 0:
        raise RuntimeError(f"swift package describe failed (exit {r.returncode}): {(r.stderr or r.stdout)[-1500:]}")
    return json.loads(r.stdout)


def executable_products(description: dict) -> list[str]:
    """Extract executable product names from `swift package describe --type json`."""
    out: list[str] = []
    for prod in description.get("products", []):
        ptype = prod.get("type", {})
        if isinstance(ptype, dict) and "executable" in ptype:
            name = prod.get("name")
            if name:
                out.append(name)
    return out


def build_swift_package(
    package_dir: str | Path,
    *,
    product: Optional[str] = None,
    configuration: str = "release",
    use_xcodebuild: bool = False,
    scheme: Optional[str] = None,
    timeout: float = 900.0,
) -> Path:
    """Build a SwiftPM `mlx-swift` executable product and return its path."""
    pkg = Path(package_dir)
    if not (pkg / "Package.swift").is_file():
        raise FileNotFoundError(f"Package.swift not found under {pkg}")

    if use_xcodebuild:
        xcb = shutil.which("xcodebuild")
        if not xcb:
            raise FileNotFoundError("xcodebuild not found on PATH")
        chosen_scheme = scheme or product
        if not chosen_scheme:
            prods = executable_products(describe_swift_package(pkg))
            if not prods:
                raise RuntimeError(f"no executable product found in {pkg}/Package.swift; pass --scheme")
            chosen_scheme = prods[0]
        derived = pkg / ".build" / "airlean-xcodebuild"
        cfg = "Release" if configuration.lower() == "release" else "Debug"
        cmd = [
            xcb,
            "-scheme", chosen_scheme,
            "-configuration", cfg,
            "-destination", "platform=macOS",
            "-derivedDataPath", str(derived),
            "build",
        ]
        r = subprocess.run(cmd, cwd=str(pkg), capture_output=True, text=True, timeout=timeout)
        if r.returncode != 0:
            raise RuntimeError(f"xcodebuild failed (exit {r.returncode}): {(r.stderr or r.stdout)[-2000:]}")
        cand = derived / "Build" / "Products" / cfg / chosen_scheme
        if cand.is_file():
            return cand
        raise FileNotFoundError(f"xcodebuild succeeded but executable not found at {cand}")

    swift = shutil.which("swift")
    if not swift:
        raise FileNotFoundError("swift toolchain not found on PATH")
    chosen = product
    if not chosen:
        prods = executable_products(describe_swift_package(pkg))
        if not prods:
            raise RuntimeError(f"no executable product found in {pkg}/Package.swift; pass --product")
        chosen = prods[0]
    cmd = [swift, "build", "-c", configuration, "--product", chosen]
    r = subprocess.run(cmd, cwd=str(pkg), capture_output=True, text=True, timeout=timeout)
    if r.returncode != 0:
        raise RuntimeError(f"swift build failed (exit {r.returncode}): {(r.stderr or r.stdout)[-2000:]}")
    bp = subprocess.run(
        [swift, "build", "-c", configuration, "--show-bin-path"],
        cwd=str(pkg),
        capture_output=True,
        text=True,
        timeout=60.0,
    )
    if bp.returncode != 0:
        raise RuntimeError(f"swift build --show-bin-path failed: {bp.stderr[-1000:]}")
    bin_path = Path(bp.stdout.strip()) / chosen
    if not bin_path.is_file():
        raise FileNotFoundError(f"built Swift executable not found at {bin_path}")
    return bin_path


def build_swift_metal_smoke(out_dir: str | Path, *, buggy: bool = False, timeout: float = 120.0) -> Path:
    """Compile a self-contained Swift `import Metal` compute harness via `swiftc`."""
    swiftc = shutil.which("swiftc")
    if not swiftc:
        raise FileNotFoundError("swiftc not found on PATH (install Xcode or Command Line Tools)")
    out = Path(out_dir)
    out.mkdir(parents=True, exist_ok=True)
    name = "mlx_swift_smoke_buggy" if buggy else "mlx_swift_smoke_ok"
    src_path = out / f"{name}.swift"
    bin_path = out / name
    idx_expr = "gid + 1" if buggy else "gid"
    kname = "mlx_swift_custom_oob" if buggy else "mlx_swift_custom_scale"
    swift_code = f'''import Foundation
import Metal

let msl = """
#include <metal_stdlib>
using namespace metal;
kernel void {kname}(
    device const float* inp [[buffer(0)]],
    device float* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) {{
    out[{idx_expr}] = inp[gid] * 2.0f + 1.0f;
}}
"""

guard let dev = MTLCreateSystemDefaultDevice() else {{
    fputs("no Metal device\\n", stderr)
    exit(1)
}}
let lib = try dev.makeLibrary(source: msl, options: nil)
guard let fn = lib.makeFunction(name: "{kname}") else {{
    fputs("missing kernel function\\n", stderr)
    exit(1)
}}
let pso = try dev.makeComputePipelineState(function: fn)
let n = 32
let byteLen = n * MemoryLayout<Float>.stride
guard let inBuf = dev.makeBuffer(length: byteLen, options: .storageModeShared),
      let outBuf = dev.makeBuffer(length: byteLen, options: .storageModeShared),
      let queue = dev.makeCommandQueue(),
      let cb = queue.makeCommandBuffer(),
      let enc = cb.makeComputeCommandEncoder() else {{
    fputs("failed to allocate Metal resources\\n", stderr)
    exit(1)
}}
let ptr = inBuf.contents().bindMemory(to: Float.self, capacity: n)
for i in 0..<n {{ ptr[i] = Float(i) * 0.5 }}
enc.setComputePipelineState(pso)
enc.setBuffer(inBuf, offset: 0, index: 0)
enc.setBuffer(outBuf, offset: 0, index: 1)
enc.dispatchThreads(MTLSize(width: n, height: 1, depth: 1),
                    threadsPerThreadgroup: MTLSize(width: n, height: 1, depth: 1))
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
exit(cb.status == .completed ? 0 : 1)
'''
    src_path.write_text(swift_code, encoding="utf-8")
    r = subprocess.run(
        [swiftc, "-O", "-framework", "Metal", "-framework", "Foundation", str(src_path), "-o", str(bin_path)],
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    if r.returncode != 0:
        raise RuntimeError(f"swiftc failed (exit {r.returncode}): {(r.stderr or r.stdout)[-1500:]}")
    return bin_path


def record_binary(
    binary: str | Path,
    out_path: str | Path,
    *,
    extra_args: list[str] | None = None,
    timeout: float = 300.0,
    resign_copy: bool = False,
) -> list:
    """Record a native `mlx-swift` or Swift Metal executable under AIRLean."""
    from ..record.recorder import record

    bin_path = Path(binary)
    if not bin_path.exists():
        raise FileNotFoundError(f"mlx-swift binary not found: {bin_path}")
    argv = [str(bin_path), *(extra_args or [])]
    return record(argv, out_path, timeout=timeout, check=False, partial=True, resign_copy=resign_copy)


def analyze_recording(
    rec_path: str | Path,
    *,
    custom_only: bool = False,
    gpu: bool = True,
    sem: bool = True,
    gpu_workers: int = 2,
    workers: int = 2,
) -> dict:
    """Analyse recorded `mlx-swift` dispatches through `airlean.analyze.run_pipeline`."""
    from .. import analyze, recording

    ds = list(recording.iter_dispatches(rec_path))
    uniquify_kernel_names(ds)
    sel = [d for d in ds if d.source] if custom_only else ds
    fams = Counter(classify_mlx_swift_kernel(d.kernel) for d in sel)
    res = analyze.run_pipeline(
        ds,
        rec_path,
        analyze.Options(
            gpu=gpu,
            sem=sem,
            gpu_workers=gpu_workers,
            workers=workers,
            diffexec_sample=0,
            only=None if len(sel) == len(ds) else {d.key() for d in sel},
        ),
    )
    return {
        "recording": str(rec_path),
        "dispatches": len(ds),
        "selected": len(sel),
        "custom_kernels": sum(1 for d in ds if d.source),
        "kernels": len({d.kernel for d in sel}),
        "families": dict(sorted(fams.items())),
        "findings": [
            {
                "kind": f.kind,
                "tier": f.tier,
                "kernel": f.kernel,
                "family": classify_mlx_swift_kernel(f.kernel),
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
    ap = argparse.ArgumentParser(description="Build, record, and analyse native mlx-swift Metal workloads")
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--package", type=Path, help="Path to an mlx-swift SwiftPM package directory")
    mode.add_argument("--bin", type=Path, help="Pre-built mlx-swift or Swift Metal executable")
    mode.add_argument("--smoke", action="store_true", help="Compile and run a built-in Swift Metal smoke harness")
    ap.add_argument("--product", default=None, help="SwiftPM executable product name (for --package)")
    ap.add_argument("--scheme", default=None, help="Xcode scheme name (with --xcodebuild)")
    ap.add_argument("--xcodebuild", action="store_true", help="Build --package via xcodebuild for .metallib bundles")
    ap.add_argument("--config", choices=("debug", "release"), default="release", help="Swift build configuration")
    ap.add_argument("--smoke-buggy", action="store_true", help="Use an intentional OOB kernel in --smoke mode")
    ap.add_argument("--custom-only", action="store_true", help="Only analyse runtime-compiled custom MSL kernels")
    ap.add_argument("--tag", default=DEFAULT_TAG, help="Output folder tag under out/targets/")
    ap.add_argument("--no-gpu", action="store_true", help="Skip stage A GPU replay")
    ap.add_argument("--no-sem", action="store_true", help="Skip stage B Lean evaluation")
    ap.add_argument("--resign-copy", action="store_true", help="Ad-hoc resign binary copy if hardened")
    ap.add_argument("--timeout", type=float, default=300.0, help="Recording timeout (s)")
    ap.add_argument("extra", nargs=argparse.REMAINDER, help="Extra arguments forwarded to the executable (after --)")
    args = ap.parse_args(argv)

    extra = list(args.extra)
    if extra and extra[0] == "--":
        extra = extra[1:]

    out_dir = OUT / "targets" / args.tag
    out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()

    try:
        if args.smoke:
            binary = build_swift_metal_smoke(out_dir / "smoke_bin", buggy=args.smoke_buggy, timeout=args.timeout)
        elif args.package is not None:
            binary = build_swift_package(
                args.package,
                product=args.product,
                configuration=args.config,
                use_xcodebuild=args.xcodebuild,
                scheme=args.scheme,
                timeout=max(args.timeout, 600.0),
            )
        else:
            binary = args.bin
        rec = out_dir / f"{binary.stem}.jsonl"
        record_binary(binary, rec, extra_args=extra, timeout=args.timeout, resign_copy=args.resign_copy)
        summary = analyze_recording(
            rec, custom_only=args.custom_only, gpu=not args.no_gpu, sem=not args.no_sem,
        )
    except Exception as exc:  # noqa: BLE001
        print(f"mlx_swift: {exc}", file=sys.stderr)
        return 4

    summary["binary"] = str(binary)
    summary["seconds"] = round(time.monotonic() - t0, 3)
    log_row(out_dir / "results.jsonl", "mlx_swift", summary, 200)
    print(json.dumps(summary, indent=2))
    return int(summary["exit_code"])


if __name__ == "__main__":
    raise SystemExit(main())
