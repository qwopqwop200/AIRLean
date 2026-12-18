"""MoltenVK / SPIRV-Cross compute target driver (Vulkan SPIR-V -> Metal).

Translates Vulkan compute shaders (GLSL `.comp` or SPIR-V `.spv`) via `glslangValidator` /
`glslc` + `spirv-cross --msl`, or records native Vulkan compute executables running over
MoltenVK on macOS, and analyses the resulting Metal dispatches through `airlean.analyze.run_pipeline`.

Usage:
    python -m airlean.targets.moltenvk --list
    python -m airlean.targets.moltenvk --spv shader.spv [--msl-version 30100]
    python -m airlean.targets.moltenvk --glsl shader.comp [--msl-argument-buffers]
    python -m airlean.targets.moltenvk --builtin shared_barrier_race
    python -m airlean.targets.moltenvk --bin /path/to/vk_compute_test [--arg-buffers] [-- --extra]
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

DEFAULT_TAG = "moltenvk"
DEFAULT_MSL_VERSION = "30100"


@dataclass(frozen=True)
class GLSLWorkload:
    name: str
    glsl: str
    grid: tuple[int, int, int]
    tg: tuple[int, int, int]
    buffer_lengths: tuple[int, ...]
    description: str


GLSL_WORKLOADS: dict[str, GLSLWorkload] = {
    "ssbo_align_ok": GLSLWorkload(
        name="ssbo_align_ok",
        glsl="""
#version 450
layout(local_size_x = 32) in;
layout(std430, set = 0, binding = 0) readonly buffer InBuf { float data[]; } inp;
layout(std430, set = 0, binding = 1) writeonly buffer OutBuf { float data[]; } outp;
void main() {
    uint i = gl_GlobalInvocationID.x;
    if (i < 32u) {
        outp.data[i] = inp.data[i] * 2.0;
    }
}
""".strip(),
        grid=(32, 1, 1),
        tg=(32, 1, 1),
        buffer_lengths=(32 * 4, 32 * 4),
        description="Aligned std430 SSBO compute scale kernel",
    ),
    "ssbo_oob_write": GLSLWorkload(
        name="ssbo_oob_write",
        glsl="""
#version 450
layout(local_size_x = 32) in;
layout(std430, set = 0, binding = 0) readonly buffer InBuf { float data[]; } inp;
layout(std430, set = 0, binding = 1) writeonly buffer OutBuf { float data[]; } outp;
void main() {
    uint i = gl_GlobalInvocationID.x;
    outp.data[i + 1u] = inp.data[i] * 2.0;
}
""".strip(),
        grid=(32, 1, 1),
        tg=(32, 1, 1),
        buffer_lengths=(32 * 4, 32 * 4),
        description="Intentional off-by-one SSBO write for SPIRV-Cross/MoltenVK OOB check",
    ),
    "shared_barrier_ok": GLSLWorkload(
        name="shared_barrier_ok",
        glsl="""
#version 450
layout(local_size_x = 64) in;
layout(std430, set = 0, binding = 0) readonly buffer InBuf { float data[]; } inp;
layout(std430, set = 0, binding = 1) writeonly buffer OutBuf { float data[]; } outp;
shared float scratch[64];
void main() {
    uint lid = gl_LocalInvocationID.x;
    scratch[lid] = inp.data[lid];
    memoryBarrierShared();
    barrier();
    outp.data[lid] = scratch[63u - lid];
}
""".strip(),
        grid=(64, 1, 1),
        tg=(64, 1, 1),
        buffer_lengths=(64 * 4, 64 * 4),
        description="Synchronized Vulkan shared-memory reverse copy (2 SIMD groups)",
    ),
    "shared_barrier_race": GLSLWorkload(
        name="shared_barrier_race",
        glsl="""
#version 450
layout(local_size_x = 64) in;
layout(std430, set = 0, binding = 0) readonly buffer InBuf { float data[]; } inp;
layout(std430, set = 0, binding = 1) writeonly buffer OutBuf { float data[]; } outp;
shared float scratch[64];
void main() {
    uint lid = gl_LocalInvocationID.x;
    scratch[lid] = inp.data[lid];
    outp.data[lid] = scratch[63u - lid];
}
""".strip(),
        grid=(64, 1, 1),
        tg=(64, 1, 1),
        buffer_lengths=(64 * 4, 64 * 4),
        description="Unsynchronized Vulkan shared-memory race (missing barrier)",
    ),
    "subgroup_reduce_ok": GLSLWorkload(
        name="subgroup_reduce_ok",
        glsl="""
#version 450
#extension GL_KHR_shader_subgroup_arithmetic : require
layout(local_size_x = 32) in;
layout(std430, set = 0, binding = 0) readonly buffer InBuf { float data[]; } inp;
layout(std430, set = 0, binding = 1) writeonly buffer OutBuf { float data[]; } outp;
void main() {
    uint i = gl_GlobalInvocationID.x;
    outp.data[i] = subgroupAdd(inp.data[i]);
}
""".strip(),
        grid=(32, 1, 1),
        tg=(32, 1, 1),
        buffer_lengths=(32 * 4, 32 * 4),
        description="Vulkan KHR subgroupAdd lowered to Metal simd_sum",
    ),
}

_KERNEL_FAMILIES: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("matmul", ("matmul", "gemm", "coopmat", "mm_")),
    ("subgroup", ("subgroup", "simd_", "ballot", "shuffle")),
    ("shared_barrier", ("shared", "barrier", "reduce", "scan", "prefix")),
    ("atomic", ("atomic", "hist", "scatter")),
    ("ssbo", ("ssbo", "main0", "main", "copy", "align")),
)


def classify_moltenvk_kernel(name: str) -> str:
    low = (name or "").lower()
    for fam, needles in _KERNEL_FAMILIES:
        if any(tok in low for tok in needles):
            return fam
    return "other"


def detect_spirvcross_msl(source: str | None) -> bool:
    """True when recorded MSL exhibits SPIRV-Cross / MoltenVK markers."""
    src = source or ""
    return any(
        tok in src
        for tok in ("spvBufferSizeBuffer", "spvUnsafeArray", "SPIRV-Cross", "MoltenVK", "kernel void main0(")
    )


def find_glsl_compiler(explicit: str | Path | None = None) -> tuple[str, Path] | None:
    if explicit is not None:
        p = Path(explicit)
        if p.is_file():
            kind = "glslc" if "glslc" in p.name.lower() else "glslangValidator"
            return kind, p
        return None
    for name in ("glslangValidator", "glslc"):
        exe = shutil.which(name)
        if exe:
            return name, Path(exe)
    return None


def find_spirv_cross(explicit: str | Path | None = None) -> Path | None:
    if explicit is not None:
        p = Path(explicit)
        return p if p.is_file() else None
    exe = shutil.which("spirv-cross")
    return Path(exe) if exe else None


def compile_glsl_to_spv(
    glsl_path: str | Path,
    out_spv: str | Path,
    *,
    glsl_compiler: str | Path | None = None,
    timeout: float = 120.0,
) -> Path:
    """Compile a GLSL compute shader (`.comp`) to SPIR-V (`.spv`)."""
    found = find_glsl_compiler(glsl_compiler)
    if found is None:
        raise FileNotFoundError(
            "no GLSL->SPIR-V compiler found; install `glslang` (`brew install glslang`) or `shaderc` (`glslc`)"
        )
    kind, exe = found
    src, dst = Path(glsl_path), Path(out_spv)
    dst.parent.mkdir(parents=True, exist_ok=True)
    if kind == "glslc":
        cmd = [str(exe), "-fshader-stage=compute", str(src), "-o", str(dst)]
    else:
        cmd = [str(exe), "-V", "-S", "comp", str(src), "-o", str(dst)]
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    if r.returncode != 0:
        raise RuntimeError(f"{kind} failed (exit {r.returncode}): {(r.stderr or r.stdout)[-1500:]}")
    if not dst.is_file():
        raise RuntimeError(f"{kind} succeeded but did not produce {dst}")
    return dst


def translate_spv_to_msl(
    spv_path: str | Path,
    out_metal: str | Path,
    *,
    spirv_cross: str | Path | None = None,
    msl_version: str = DEFAULT_MSL_VERSION,
    argument_buffers: bool = False,
    timeout: float = 120.0,
) -> Path:
    """Translate a SPIR-V compute module (`.spv`) to `.metal` via `spirv-cross --msl`."""
    exe = find_spirv_cross(spirv_cross)
    if exe is None:
        raise FileNotFoundError(
            "spirv-cross not found; install `spirv-cross` (`brew install spirv-cross`) or pass --spirv-cross PATH"
        )
    src, dst = Path(spv_path), Path(out_metal)
    dst.parent.mkdir(parents=True, exist_ok=True)
    cmd = [str(exe), str(src), "--msl", "--msl-version", str(msl_version), "--output", str(dst)]
    if argument_buffers:
        cmd.append("--msl-argument-buffers")
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    if r.returncode != 0:
        raise RuntimeError(f"spirv-cross --msl failed (exit {r.returncode}): {(r.stderr or r.stdout)[-1500:]}")
    if not dst.is_file():
        raise RuntimeError(f"spirv-cross succeeded but did not produce {dst}")
    return dst


def _extract_msl_kernel_name(msl_source: str, fallback: str = "main0") -> str:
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
    """Create a concrete 1-dispatch recording for a SPIRV-Cross-translated MSL compute shader."""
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


def moltenvk_env(*, argument_buffers: bool = False, debug: bool = False, icd: str | None = None) -> dict[str, str]:
    """Construct MoltenVK environment variables for native Vulkan compute recording on macOS."""
    env: dict[str, str] = {}
    if argument_buffers:
        env["MVK_CONFIG_USE_METAL_ARGUMENT_BUFFERS"] = "1"
    if debug:
        env["MVK_CONFIG_DEBUG"] = "1"
    if icd:
        env["VK_ICD_FILENAMES"] = icd
    return env


def record_binary(
    binary: str | Path,
    out_path: str | Path,
    *,
    extra_args: list[str] | None = None,
    argument_buffers: bool = False,
    mvk_debug: bool = False,
    icd: str | None = None,
    timeout: float = 300.0,
    resign_copy: bool = False,
) -> list:
    """Record a native Vulkan/MoltenVK compute binary on macOS under AIRLean."""
    from ..record.recorder import record

    bin_path = Path(binary)
    if not bin_path.exists():
        raise FileNotFoundError(f"MoltenVK binary not found: {bin_path}")
    return record(
        [str(bin_path), *(extra_args or [])],
        out_path,
        timeout=timeout,
        check=False,
        partial=True,
        resign_copy=resign_copy,
        env=moltenvk_env(argument_buffers=argument_buffers, debug=mvk_debug, icd=icd) or None,
    )


def analyze_recording(
    rec_path: str | Path,
    *,
    gpu: bool = True,
    sem: bool = True,
    gpu_workers: int = 2,
    workers: int = 2,
) -> dict:
    """Analyse recorded MoltenVK / SPIRV-Cross compute dispatches through `airlean.analyze.run_pipeline`."""
    from .. import analyze, recording

    ds = list(recording.iter_dispatches(rec_path))
    uniquify_kernel_names(ds)
    fams = Counter(classify_moltenvk_kernel(d.kernel) for d in ds)
    spv_marked = sum(1 for d in ds if detect_spirvcross_msl(d.source))
    res = analyze.run_pipeline(
        ds,
        rec_path,
        analyze.Options(gpu=gpu, sem=sem, gpu_workers=gpu_workers, workers=workers, diffexec_sample=0),
    )
    return {
        "recording": str(rec_path),
        "dispatches": len(ds),
        "kernels": len({d.kernel for d in ds}),
        "spirvcross_marked": spv_marked,
        "families": dict(sorted(fams.items())),
        "findings": [
            {
                "kind": f.kind,
                "tier": f.tier,
                "kernel": f.kernel,
                "family": classify_moltenvk_kernel(f.kernel),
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
    ap = argparse.ArgumentParser(description="Translate/record and analyse MoltenVK / SPIRV-Cross compute shaders on Metal")
    mode = ap.add_mutually_exclusive_group(required=False)
    mode.add_argument("--list", action="store_true", help="List built-in GLSL compute workloads and exit")
    mode.add_argument("--glsl", type=Path, help="Compile GLSL compute shader -> SPIR-V -> MSL and analyse")
    mode.add_argument("--spv", type=Path, help="Translate SPIR-V compute module -> MSL via spirv-cross and analyse")
    mode.add_argument("--builtin", choices=sorted(GLSL_WORKLOADS), help="Compile and analyse a built-in GLSL workload")
    mode.add_argument("--bin", type=Path, help="Record a native Vulkan/MoltenVK compute executable")
    ap.add_argument("--glslang", type=Path, default=None, help="Explicit path to glslangValidator or glslc")
    ap.add_argument("--spirv-cross", type=Path, default=None, help="Explicit path to spirv-cross")
    ap.add_argument("--msl-version", default=DEFAULT_MSL_VERSION, help="SPIRV-Cross MSL version (default: 30100)")
    ap.add_argument("--msl-argument-buffers", action="store_true", help="Enable Metal argument buffers (SPIRV-Cross & MVK)")
    ap.add_argument("--mvk-debug", action="store_true", help="Set MVK_CONFIG_DEBUG=1 when recording --bin")
    ap.add_argument("--icd", default=None, help="Override VK_ICD_FILENAMES for MoltenVK")
    ap.add_argument("--tag", default=DEFAULT_TAG, help="Output folder tag under out/targets/")
    ap.add_argument("--no-gpu", action="store_true", help="Skip stage A GPU replay")
    ap.add_argument("--no-sem", action="store_true", help="Skip stage B Lean evaluation")
    ap.add_argument("--resign-copy", action="store_true", help="Ad-hoc resign binary copy if hardened")
    ap.add_argument("--timeout", type=float, default=300.0, help="Timeout per compile/record (s)")
    ap.add_argument("extra", nargs=argparse.REMAINDER, help="Extra arguments forwarded to --bin (after --)")
    args = ap.parse_args(argv)

    if args.list:
        for name, wl in sorted(GLSL_WORKLOADS.items()):
            print(f"{name:24s} {wl.description}")
        return 0

    if not any((args.glsl, args.spv, args.builtin, args.bin)):
        ap.error("choose one of --list, --glsl, --spv, --builtin, or --bin")

    extra = list(args.extra)
    if extra and extra[0] == "--":
        extra = extra[1:]

    out_dir = OUT / "targets" / args.tag
    out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()

    try:
        if args.bin is not None:
            rec = out_dir / f"{args.bin.stem}.jsonl"
            record_binary(
                args.bin,
                rec,
                extra_args=extra,
                argument_buffers=args.msl_argument_buffers,
                mvk_debug=args.mvk_debug,
                icd=args.icd,
                timeout=args.timeout,
                resign_copy=args.resign_copy,
            )
            summary = analyze_recording(rec, gpu=not args.no_gpu, sem=not args.no_sem)
            summary["binary"] = str(args.bin)
        else:
            if args.builtin:
                wl = GLSL_WORKLOADS[args.builtin]
                glsl_path = out_dir / f"{wl.name}.comp"
                glsl_path.write_text(wl.glsl + "\n", encoding="utf-8")
                spv_path = compile_glsl_to_spv(
                    glsl_path, out_dir / f"{wl.name}.spv", glsl_compiler=args.glslang, timeout=args.timeout
                )
                grid, tg, blens, stem = wl.grid, wl.tg, wl.buffer_lengths, wl.name
            elif args.glsl is not None:
                spv_path = compile_glsl_to_spv(
                    args.glsl, out_dir / f"{args.glsl.stem}.spv", glsl_compiler=args.glslang, timeout=args.timeout
                )
                grid, tg, blens, stem = (32, 1, 1), (32, 1, 1), (128, 128), args.glsl.stem
            else:
                spv_path = args.spv
                grid, tg, blens, stem = (32, 1, 1), (32, 1, 1), (128, 128), spv_path.stem
            msl_path = translate_spv_to_msl(
                spv_path,
                out_dir / f"{stem}.metal",
                spirv_cross=args.spirv_cross,
                msl_version=args.msl_version,
                argument_buffers=args.msl_argument_buffers,
                timeout=args.timeout,
            )
            rec = build_synthetic_dispatch_for_msl(
                msl_path.read_text(encoding="utf-8"),
                out_dir / f"{stem}.jsonl",
                grid=grid,
                tg=tg,
                buffer_lengths=blens,
            )
            summary = analyze_recording(rec, gpu=not args.no_gpu, sem=not args.no_sem)
            summary["msl"] = str(msl_path)
    except Exception as exc:  # noqa: BLE001
        print(f"moltenvk: {exc}", file=sys.stderr)
        return 4

    summary["seconds"] = round(time.monotonic() - t0, 3)
    log_row(out_dir / "results.jsonl", "moltenvk", summary, 200)
    print(json.dumps(summary, indent=2))
    return int(summary["exit_code"])


if __name__ == "__main__":
    raise SystemExit(main())
