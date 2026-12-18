"""Slang (`shader-slang/slang`) Metal backend target driver.

Compiles `.slang` compute shaders via `slangc -target metal -entry <entry> -stage compute`
to Metal Shading Language (MSL) — or records native executables dispatching Slang-generated
Metal shaders — and runs AIRLean's analysis pipeline (`airlean.analyze.run_pipeline`).

Usage:
    python -m airlean.targets.slang --list
    python -m airlean.targets.slang --slang kernel.slang --entry computeMain [--slangc /path/to/slangc]
    python -m airlean.targets.slang --builtin vector_add_oob [--slangc /path/to/slangc]
    python -m airlean.targets.slang --bin /path/to/slang_metal_runner [-- --extra-args]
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

from ..errors import exit_code
from ..paths import OUT
from .driver import log_row, uniquify_kernel_names

DEFAULT_TAG = "slang"


@dataclass(frozen=True)
class SlangWorkload:
    name: str
    entry: str
    slang: str
    grid: tuple[int, int, int]
    tg: tuple[int, int, int]
    buffer_lengths: tuple[int, ...]
    description: str


SLANG_WORKLOADS: dict[str, SlangWorkload] = {
    "vector_add_ok": SlangWorkload(
        name="vector_add_ok",
        entry="computeMain",
        slang="""
StructuredBuffer<float> bufA;
StructuredBuffer<float> bufB;
RWStructuredBuffer<float> bufOut;

[shader("compute")]
[numthreads(32, 1, 1)]
void computeMain(uint3 tid : SV_DispatchThreadID) {
    uint i = tid.x;
    if (i < 32u) {
        bufOut[i] = bufA[i] + bufB[i];
    }
}
""".strip(),
        grid=(32, 1, 1),
        tg=(32, 1, 1),
        buffer_lengths=(32 * 4, 32 * 4, 32 * 4),
        description="Bounds-checked Slang compute vector add",
    ),
    "vector_add_oob": SlangWorkload(
        name="vector_add_oob",
        entry="computeMain",
        slang="""
StructuredBuffer<float> bufA;
RWStructuredBuffer<float> bufOut;

[shader("compute")]
[numthreads(32, 1, 1)]
void computeMain(uint3 tid : SV_DispatchThreadID) {
    bufOut[tid.x + 1u] = bufA[tid.x] * 2.0f;
}
""".strip(),
        grid=(32, 1, 1),
        tg=(32, 1, 1),
        buffer_lengths=(32 * 4, 32 * 4),
        description="Intentional off-by-one RWStructuredBuffer write for OOB check",
    ),
    "groupshared_reduce_ok": SlangWorkload(
        name="groupshared_reduce_ok",
        entry="computeMain",
        slang="""
StructuredBuffer<float> bufIn;
RWStructuredBuffer<float> bufOut;
groupshared float scratch[64];

[shader("compute")]
[numthreads(64, 1, 1)]
void computeMain(uint3 lid : SV_GroupThreadID) {
    uint i = lid.x;
    scratch[i] = bufIn[i];
    GroupMemoryBarrierWithGroupSync();
    bufOut[i] = scratch[63u - i];
}
""".strip(),
        grid=(64, 1, 1),
        tg=(64, 1, 1),
        buffer_lengths=(64 * 4, 64 * 4),
        description="Synchronized Slang groupshared reverse copy (2 SIMD groups)",
    ),
    "groupshared_reduce_race": SlangWorkload(
        name="groupshared_reduce_race",
        entry="computeMain",
        slang="""
StructuredBuffer<float> bufIn;
RWStructuredBuffer<float> bufOut;
groupshared float scratch[64];

[shader("compute")]
[numthreads(64, 1, 1)]
void computeMain(uint3 lid : SV_GroupThreadID) {
    uint i = lid.x;
    scratch[i] = bufIn[i];
    bufOut[i] = scratch[63u - i];
}
""".strip(),
        grid=(64, 1, 1),
        tg=(64, 1, 1),
        buffer_lengths=(64 * 4, 64 * 4),
        description="Unsynchronized Slang groupshared race (missing GroupMemoryBarrierWithGroupSync)",
    ),
    "autodiff_grad_ok": SlangWorkload(
        name="autodiff_grad_ok",
        entry="computeMain",
        slang="""
[Differentiable]
float square_act(float x) { return x * x + x; }

StructuredBuffer<float> bufX;
RWStructuredBuffer<float> bufGrad;

[shader("compute")]
[numthreads(32, 1, 1)]
void computeMain(uint3 tid : SV_DispatchThreadID) {
    uint i = tid.x;
    if (i < 32u) {
        DifferentialPair<float> dp = diffPair(bufX[i]);
        bwd_diff(square_act)(dp, 1.0f);
        bufGrad[i] = dp.d;
    }
}
""".strip(),
        grid=(32, 1, 1),
        tg=(32, 1, 1),
        buffer_lengths=(32 * 4, 32 * 4),
        description="Slang reverse-mode autodiff (`bwd_diff`) compute shader",
    ),
}

_KERNEL_FAMILIES: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("autodiff", ("bwd_diff", "fwd_diff", "grad", "diff_")),
    ("matmul", ("matmul", "gemm", "coopmat", "mma")),
    ("reduce", ("reduce", "scan", "sum", "prefix", "softmax")),
    ("atomic", ("atomic", "interlocked", "hist")),
    ("elementwise", ("add", "mul", "compute", "main", "elem")),
)


def classify_slang_kernel(name: str) -> str:
    low = (name or "").lower()
    for fam, needles in _KERNEL_FAMILIES:
        if any(tok in low for tok in needles):
            return fam
    return "other"


def detect_slang_msl(source: str | None) -> bool:
    """True when recorded MSL exhibits Slang Metal backend markers."""
    src = source or ""
    return any(
        tok in src
        for tok in ("SLANG_", "KernelContext_", "RWStructuredBuffer", "StructuredBuffer", "s_bwd_diff", "Slang")
    )


def find_slangc(explicit: str | Path | None = None) -> Path | None:
    if explicit is not None:
        p = Path(explicit)
        return p if p.is_file() else None
    exe = shutil.which("slangc")
    return Path(exe) if exe else None


def compile_slang_to_msl(
    slang_path: str | Path,
    out_metal: str | Path,
    *,
    entry: str = "computeMain",
    slangc: str | Path | None = None,
    defines: list[str] | None = None,
    include_dirs: list[str | Path] | None = None,
    timeout: float = 120.0,
) -> Path:
    """Compile a `.slang` compute shader to `.metal` via `slangc -target metal`."""
    exe = find_slangc(slangc)
    if exe is None:
        raise FileNotFoundError(
            "slangc not found; install shader-slang (e.g. GitHub release or `brew install shader-slang`) "
            "or pass --slangc PATH"
        )
    src = Path(slang_path)
    dst = Path(out_metal)
    dst.parent.mkdir(parents=True, exist_ok=True)
    cmd = [str(exe), str(src), "-target", "metal", "-entry", entry, "-stage", "compute", "-o", str(dst)]
    for d in defines or ():
        cmd.extend(["-D", d])
    for inc in include_dirs or ():
        cmd.extend(["-I", str(inc)])
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    if r.returncode != 0:
        raise RuntimeError(f"slangc -target metal failed (exit {r.returncode}): {(r.stderr or r.stdout)[-1500:]}")
    if not dst.is_file():
        raise RuntimeError(f"slangc succeeded but did not write {dst}")
    return dst


def _extract_msl_kernel_name(msl_source: str, fallback: str = "computeMain") -> str:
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
    """Create a concrete 1-dispatch recording for a Slang-emitted MSL compute shader."""
    from ..dispatch import BufferBinding, Dispatch

    kernel = entry or _extract_msl_kernel_name(msl_source)
    buffers = []
    for idx, nbytes in enumerate(buffer_lengths):
        n_f32 = max(1, nbytes // 4)
        payload = struct.pack(f"<{n_f32}f", *[float(i + 1) * 0.5 for i in range(n_f32)])[:nbytes]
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


def record_binary(
    binary: str | Path,
    out_path: str | Path,
    *,
    extra_args: list[str] | None = None,
    timeout: float = 300.0,
    resign_copy: bool = False,
) -> list:
    """Record a native executable dispatching Slang-compiled Metal kernels under AIRLean."""
    from ..record.recorder import record

    bin_path = Path(binary)
    if not bin_path.exists():
        raise FileNotFoundError(f"Slang Metal binary not found: {bin_path}")
    return record(
        [str(bin_path), *(extra_args or [])],
        out_path,
        timeout=timeout,
        check=False,
        partial=True,
        resign_copy=resign_copy,
    )


def analyze_recording(
    rec_path: str | Path,
    *,
    gpu: bool = True,
    sem: bool = True,
    gpu_workers: int = 2,
    workers: int = 2,
) -> dict:
    """Analyse recorded Slang Metal compute dispatches through `airlean.analyze.run_pipeline`."""
    from .. import analyze, recording

    ds = list(recording.iter_dispatches(rec_path))
    uniquify_kernel_names(ds)
    fams = Counter(classify_slang_kernel(d.kernel) for d in ds)
    slang_marked = sum(1 for d in ds if detect_slang_msl(d.source))
    res = analyze.run_pipeline(
        ds,
        rec_path,
        analyze.Options(gpu=gpu, sem=sem, gpu_workers=gpu_workers, workers=workers, diffexec_sample=0),
    )
    return {
        "recording": str(rec_path),
        "dispatches": len(ds),
        "kernels": len({d.kernel for d in ds}),
        "slang_marked": slang_marked,
        "families": dict(sorted(fams.items())),
        "findings": [
            {
                "kind": f.kind,
                "tier": f.tier,
                "kernel": f.kernel,
                "family": classify_slang_kernel(f.kernel),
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
    ap = argparse.ArgumentParser(description="Compile/record and analyse Slang Metal compute shaders")
    mode = ap.add_mutually_exclusive_group(required=False)
    mode.add_argument("--list", action="store_true", help="List built-in Slang compute workloads and exit")
    mode.add_argument("--slang", type=Path, help="Compile a .slang compute shader via `slangc -target metal`")
    mode.add_argument("--builtin", choices=sorted(SLANG_WORKLOADS), help="Compile and analyse a built-in Slang workload")
    mode.add_argument("--bin", type=Path, help="Record a native executable dispatching Slang Metal kernels")
    ap.add_argument("--slangc", type=Path, default=None, help="Explicit path to `slangc` binary")
    ap.add_argument("--entry", default=None, help="Compute entry point name (default: computeMain)")
    ap.add_argument("-D", "--define", action="append", default=[], help="Preprocessor define passed to slangc")
    ap.add_argument("-I", "--include", action="append", default=[], help="Include directory passed to slangc")
    ap.add_argument("--tag", default=DEFAULT_TAG, help="Output folder tag under out/targets/")
    ap.add_argument("--no-gpu", action="store_true", help="Skip stage A GPU replay")
    ap.add_argument("--no-sem", action="store_true", help="Skip stage B Lean evaluation")
    ap.add_argument("--resign-copy", action="store_true", help="Ad-hoc resign binary copy if hardened")
    ap.add_argument("--timeout", type=float, default=300.0, help="Timeout per compile/record (s)")
    ap.add_argument("extra", nargs=argparse.REMAINDER, help="Extra arguments forwarded to --bin (after --)")
    args = ap.parse_args(argv)

    if args.list:
        for name, wl in sorted(SLANG_WORKLOADS.items()):
            print(f"{name:24s} {wl.description}")
        return 0

    if not any((args.slang, args.builtin, args.bin)):
        ap.error("choose one of --list, --slang, --builtin, or --bin")

    extra = list(args.extra)
    if extra and extra[0] == "--":
        extra = extra[1:]

    out_dir = OUT / "targets" / args.tag
    out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()

    try:
        if args.bin is not None:
            rec = out_dir / f"{args.bin.stem}.jsonl"
            record_binary(args.bin, rec, extra_args=extra, timeout=args.timeout, resign_copy=args.resign_copy)
            summary = analyze_recording(rec, gpu=not args.no_gpu, sem=not args.no_sem)
            summary["binary"] = str(args.bin)
        else:
            if args.builtin:
                wl = SLANG_WORKLOADS[args.builtin]
                slang_path = out_dir / f"{wl.name}.slang"
                slang_path.write_text(wl.slang + "\n", encoding="utf-8")
                entry = args.entry or wl.entry
                grid, tg, blens = wl.grid, wl.tg, wl.buffer_lengths
                stem = wl.name
            else:
                slang_path = args.slang
                entry = args.entry or "computeMain"
                grid, tg, blens = (32, 1, 1), (32, 1, 1), (128, 128)
                stem = slang_path.stem
            msl_path = compile_slang_to_msl(
                slang_path,
                out_dir / f"{stem}.metal",
                entry=entry,
                slangc=args.slangc,
                defines=args.define,
                include_dirs=args.include,
                timeout=args.timeout,
            )
            rec = build_synthetic_dispatch_for_msl(
                msl_path.read_text(encoding="utf-8"),
                out_dir / f"{stem}.jsonl",
                entry=entry,
                grid=grid,
                tg=tg,
                buffer_lengths=blens,
            )
            summary = analyze_recording(rec, gpu=not args.no_gpu, sem=not args.no_sem)
            summary["msl"] = str(msl_path)
    except Exception as exc:  # noqa: BLE001
        print(f"slang: {exc}", file=sys.stderr)
        return 4

    summary["seconds"] = round(time.monotonic() - t0, 3)
    log_row(out_dir / "results.jsonl", "slang", summary, 200)
    print(json.dumps(summary, indent=2))
    return int(summary["exit_code"])


if __name__ == "__main__":
    raise SystemExit(main())
