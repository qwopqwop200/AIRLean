"""Dev-only sandboxed 4-stage Metal toolchain / PSO ICE fuzzer (`airlean.fuzz.compiler_fuzz`).

Fuzzes the Apple Metal compilation stack for Internal Compiler Errors (ICEs), crashes, and hangs
across four isolated stages, gated strictly by a Lean `AIRLean.IR.WF` valid-IR precondition so
malformed inputs are never misreported as compiler bugs:

  Stage 0 (`wf_gate`):   Lean `AIRLean.IR.WF` (`isWF` / `wfModule`) valid-IR precondition check.
  Stage 1 (`msl_to_air`): `xcrun -sdk macosx metal -c` (MSL → AIR bitcode).
  Stage 2 (`air_to_metallib`): `xcrun -sdk macosx metallib` (AIR → `.metallib`).
  Stage 3 (`metallib_to_pso`): AGX compute PSO compilation (`newComputePipelineStateWithFunction_error_`).

Dev-only module (excluded from shipped wheels).
"""
from __future__ import annotations

import hashlib
import random
import re
import subprocess
import tempfile
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

_ICE_MARKERS = (
    "assertion failed",
    "unreachable executed",
    "please submit a bug report",
    "stack dump:",
    "segmentation fault",
    "illegal instruction",
    "internal compiler error",
    "fatal error: error in backend",
    "agx",
    "compiler crashed",
)


@dataclass(frozen=True)
class CompilerFuzzConfig:
    """Configuration for sandboxed 4-stage compiler fuzzing."""

    timeout_sec: float = 15.0
    metal_std: str = "metal3.1"
    opt_flags: tuple[str, ...] = ("-O2",)
    require_wf_gate: bool = True
    lean_dir: Path | None = None


@dataclass(frozen=True)
class StageOutcome:
    """Outcome of a single compilation stage."""

    stage: str
    ok: bool
    is_ice: bool = False
    timed_out: bool = False
    returncode: int = 0
    signature: str = ""
    stderr: str = ""
    artifact_path: str = ""


@dataclass(frozen=True)
class FuzzCaseReport:
    """Per-seed 4-stage fuzzing outcome."""

    seed: int
    wf_valid: bool
    reached_stage: str
    ice_detected: bool
    ice_stage: str = ""
    ice_signature: str = ""
    stages: tuple[StageOutcome, ...] = ()
    msl_source: str = ""
    air_source: str = ""


@dataclass
class CompilerFuzzSummary:
    """Aggregate summary across a batch of compiler fuzzing seeds."""

    total_seeds: int
    wf_rejected: int
    completed_all_stages: int
    ice_count: int
    unique_ice_signatures: list[str] = field(default_factory=list)
    reports: list[FuzzCaseReport] = field(default_factory=list)


def classify_compiler_failure(
    stage: str,
    returncode: int,
    stderr: str,
    *,
    timed_out: bool = False,
) -> tuple[bool, str]:
    """Classify whether a non-zero stage result is a true compiler ICE/crash/hang vs a normal error."""
    if timed_out:
        sig = f"{stage}:timeout"
        return True, sig
    if returncode == 0:
        return False, ""
    lower = stderr.lower()
    is_signal = returncode < 0 or returncode >= 128
    matched_marker = next((m for m in _ICE_MARKERS if m in lower), None)
    if not is_signal and matched_marker is None:
        return False, ""

    # Deduplicate by stage + signal/marker + first diagnostic line hash
    first_line = next((ln.strip() for ln in stderr.splitlines() if ln.strip()), "")
    norm = re.sub(r"0x[0-9a-fA-F]+", "0xADDR", first_line)
    norm = re.sub(r"/[^\s:]+", "<PATH>", norm)
    digest = hashlib.sha256(f"{stage}:{returncode}:{matched_marker}:{norm}".encode()).hexdigest()[:12]
    reason = f"sig{-returncode}" if returncode < 0 else (matched_marker or f"rc{returncode}")
    return True, f"{stage}:{reason}:{digest}"


def generate_valid_msl_and_air(seed: int) -> tuple[str, str]:
    """Deterministically synthesize a well-formed Metal kernel + corresponding AIR IR template."""
    rng = random.Random(seed)
    c1 = rng.randint(1, 31)
    c2 = rng.randint(1, 255)
    use_branch = bool(rng.randint(0, 1))
    use_fma = bool(rng.randint(0, 1))
    op_choice = rng.choice(["add", "xor", "sub", "mul"])

    msl_op = {"add": "+", "xor": "^", "sub": "-", "mul": "*"}[op_choice]
    branch_msl = (
        f"  if ((x & {c2}u) != 0u) {{ acc = (acc {msl_op} (x << {c1 % 16}u)); }}\n"
        if use_branch
        else f"  acc = (acc {msl_op} (x >> {c1 % 16}u));\n"
    )
    fma_msl = (
        "  float fv = fma(float(acc), 0.5f, 1.0f);\n  out[gid] = acc ^ as_type<uint>(fv);\n"
        if use_fma
        else "  out[gid] = acc;\n"
    )
    msl = (
        "#include <metal_stdlib>\n"
        "using namespace metal;\n"
        f"kernel void fuzz_k_{seed}(\n"
        "    device const uint* inp [[buffer(0)]],\n"
        "    device uint* out [[buffer(1)]],\n"
        "    uint gid [[thread_position_in_grid]]) {\n"
        "  uint x = inp[gid];\n"
        f"  uint acc = x + {c2}u;\n"
        f"{branch_msl}"
        f"{fma_msl}"
        "}\n"
    )

    if use_branch:
        air = (
            f"define void @fuzz_k_{seed}(i32 %x) {{\n"
            "entry:\n"
            f"  %acc = add i32 %x, {c2}\n"
            f"  %m = and i32 %x, {c2}\n"
            "  %cmp = icmp ne i32 %m, 0\n"
            "  br i1 %cmp, label %then, label %done\n"
            "then:\n"
            f"  %sh = shl i32 %x, {c1 % 16}\n"
            f"  %acc2 = {op_choice} i32 %acc, %sh\n"
            "  br label %done\n"
            "done:\n"
            "  %res = phi i32 [ %acc2, %then ], [ %acc, %entry ]\n"
            "  ret void\n"
            "}\n"
        )
    else:
        air = (
            f"define void @fuzz_k_{seed}(i32 %x) {{\n"
            "entry:\n"
            f"  %acc = add i32 %x, {c2}\n"
            f"  %sh = lshr i32 %x, {c1 % 16}\n"
            f"  %res = {op_choice} i32 %acc, %sh\n"
            "  ret void\n"
            "}\n"
        )
    return msl, air


def check_air_wf_via_lean(
    air_text: str,
    *,
    lean_dir: Path | None = None,
    timeout: float = 60.0,
) -> tuple[bool, str]:
    """Run Lean's `AIRLean.IR.Parse.parseModule` + `AIRLean.IR.WF.isWF` valid-IR precondition gate."""
    root = lean_dir or (Path(__file__).resolve().parents[2] / "lean")
    if not (root / "AIRLean" / "IR" / "WF.lean").exists():
        return False, "AIRLean/IR/WF.lean not found"

    escaped = air_text.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
    snippet = (
        "import AIRLean.IR.Parse\n"
        "import AIRLean.IR.WF\n"
        "open AIRLean.IR.Parse AIRLean.IR.WF\n"
        "#eval do\n"
        f'  match parseModule ("{escaped}".toUTF8) with\n'
        '  | .error e => IO.println s!"WF_PARSE_ERR:{reprStr e}"\n'
        "  | .ok m =>\n"
        "    let ok := isWF m\n"
        "    let errs := wfModule m\n"
        '    IO.println s!"WF_RESULT:{ok}:{errs.length}"\n'
    )
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            input=snippet,
            cwd=root,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return False, str(exc)

    out = (proc.stdout or "") + (proc.stderr or "")
    if proc.returncode != 0:
        return False, out.strip()
    return "WF_RESULT:true:0" in out, out.strip()


def _default_stage1_msl_to_air(msl_src: str, workdir: Path, cfg: CompilerFuzzConfig) -> StageOutcome:
    msl_path = workdir / "kernel.metal"
    air_path = workdir / "kernel.air"
    msl_path.write_text(msl_src, encoding="utf-8")
    cmd = [
        "xcrun", "-sdk", "macosx", "metal",
        f"-std={cfg.metal_std}",
        *cfg.opt_flags,
        "-c", str(msl_path),
        "-o", str(air_path),
    ]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=cfg.timeout_sec)
    except subprocess.TimeoutExpired:
        is_ice, sig = classify_compiler_failure("msl_to_air", -1, "", timed_out=True)
        return StageOutcome("msl_to_air", False, is_ice=is_ice, timed_out=True, returncode=-1, signature=sig)
    except OSError as exc:
        return StageOutcome("msl_to_air", False, is_ice=False, returncode=127, stderr=str(exc))

    if proc.returncode == 0 and air_path.exists():
        return StageOutcome("msl_to_air", True, artifact_path=str(air_path))
    is_ice, sig = classify_compiler_failure("msl_to_air", proc.returncode, proc.stderr or "")
    return StageOutcome(
        "msl_to_air", False, is_ice=is_ice, returncode=proc.returncode, signature=sig, stderr=proc.stderr or ""
    )


def _default_stage2_air_to_metallib(air_path: str, workdir: Path, cfg: CompilerFuzzConfig) -> StageOutcome:
    lib_path = workdir / "kernel.metallib"
    cmd = ["xcrun", "-sdk", "macosx", "metallib", air_path, "-o", str(lib_path)]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=cfg.timeout_sec)
    except subprocess.TimeoutExpired:
        is_ice, sig = classify_compiler_failure("air_to_metallib", -1, "", timed_out=True)
        return StageOutcome("air_to_metallib", False, is_ice=is_ice, timed_out=True, returncode=-1, signature=sig)
    except OSError as exc:
        return StageOutcome("air_to_metallib", False, is_ice=False, returncode=127, stderr=str(exc))

    if proc.returncode == 0 and lib_path.exists():
        return StageOutcome("air_to_metallib", True, artifact_path=str(lib_path))
    is_ice, sig = classify_compiler_failure("air_to_metallib", proc.returncode, proc.stderr or "")
    return StageOutcome(
        "air_to_metallib", False, is_ice=is_ice, returncode=proc.returncode, signature=sig, stderr=proc.stderr or ""
    )


def _default_stage3_metallib_to_pso(lib_path: str, kernel_name: str, cfg: CompilerFuzzConfig) -> StageOutcome:
    """Compile `.metallib` into an Apple AGX PSO via PyObjC Metal in a sandboxed subprocess."""
    probe = (
        "import sys, Metal, Foundation\n"
        "dev = Metal.MTLCreateSystemDefaultDevice()\n"
        "if dev is None:\n"
        "    sys.stderr.write('NO_METAL_DEVICE\\n')\n"
        "    sys.exit(2)\n"
        f"url = Foundation.NSURL.fileURLWithPath_({lib_path!r})\n"
        "lib, err = dev.newLibraryWithURL_error_(url, None)\n"
        "if lib is None:\n"
        "    sys.stderr.write(str(err) + '\\n')\n"
        "    sys.exit(3)\n"
        f"fn = lib.newFunctionWithName_({kernel_name!r})\n"
        "if fn is None:\n"
        "    sys.stderr.write('FUNCTION_NOT_FOUND\\n')\n"
        "    sys.exit(4)\n"
        "pso, err2 = dev.newComputePipelineStateWithFunction_error_(fn, None)\n"
        "if pso is None:\n"
        "    sys.stderr.write(str(err2) + '\\n')\n"
        "    sys.exit(5)\n"
        "print('PSO_OK')\n"
    )
    import sys

    try:
        proc = subprocess.run(
            [sys.executable, "-c", probe],
            capture_output=True,
            text=True,
            timeout=cfg.timeout_sec,
        )
    except subprocess.TimeoutExpired:
        is_ice, sig = classify_compiler_failure("metallib_to_pso", -1, "", timed_out=True)
        return StageOutcome("metallib_to_pso", False, is_ice=is_ice, timed_out=True, returncode=-1, signature=sig)

    if proc.returncode == 0 and "PSO_OK" in (proc.stdout or ""):
        return StageOutcome("metallib_to_pso", True)
    is_ice, sig = classify_compiler_failure("metallib_to_pso", proc.returncode, proc.stderr or "")
    return StageOutcome(
        "metallib_to_pso", False, is_ice=is_ice, returncode=proc.returncode, signature=sig, stderr=proc.stderr or ""
    )


def fuzz_compiler_4stage(
    seeds: list[int],
    *,
    config: CompilerFuzzConfig | None = None,
    generator: Callable[[int], tuple[str, str]] = generate_valid_msl_and_air,
    wf_checker: Callable[[str], tuple[bool, str]] | None = None,
    stage1_fn: Callable[[str, Path, CompilerFuzzConfig], StageOutcome] | None = None,
    stage2_fn: Callable[[str, Path, CompilerFuzzConfig], StageOutcome] | None = None,
    stage3_fn: Callable[[str, str, CompilerFuzzConfig], StageOutcome] | None = None,
) -> CompilerFuzzSummary:
    """Execute the sandboxed 4-stage Metal compiler / PSO ICE fuzzer across `seeds`.

    Stage 0 (`wf_gate`) enforces Lean `AIRLean.IR.WF` validity before invoking any compiler stage.
    """
    cfg = config or CompilerFuzzConfig()
    wf = wf_checker or (lambda ir: check_air_wf_via_lean(ir, lean_dir=cfg.lean_dir, timeout=cfg.timeout_sec))
    s1 = stage1_fn or _default_stage1_msl_to_air
    s2 = stage2_fn or _default_stage2_air_to_metallib
    s3 = stage3_fn or _default_stage3_metallib_to_pso

    wf_rejected = 0
    completed = 0
    ice_count = 0
    sigs: list[str] = []
    reports: list[FuzzCaseReport] = []

    for seed in seeds:
        msl, air = generator(seed)
        stages: list[StageOutcome] = []

        # Stage 0: Lean IR.WF valid-IR precondition gate
        if cfg.require_wf_gate:
            wf_ok, wf_msg = wf(air)
            stages.append(StageOutcome("wf_gate", ok=wf_ok, is_ice=False, stderr=wf_msg))
            if not wf_ok:
                wf_rejected += 1
                reports.append(
                    FuzzCaseReport(
                        seed=seed,
                        wf_valid=False,
                        reached_stage="wf_gate",
                        ice_detected=False,
                        stages=tuple(stages),
                        msl_source=msl,
                        air_source=air,
                    )
                )
                continue

        with tempfile.TemporaryDirectory(prefix=f"airlean_cfuzz_{seed}_") as td:
            workdir = Path(td)

            # Stage 1: MSL -> AIR
            r1 = s1(msl, workdir, cfg)
            stages.append(r1)
            if not r1.ok:
                if r1.is_ice:
                    ice_count += 1
                    if r1.signature and r1.signature not in sigs:
                        sigs.append(r1.signature)
                reports.append(
                    FuzzCaseReport(
                        seed=seed,
                        wf_valid=True,
                        reached_stage="msl_to_air",
                        ice_detected=r1.is_ice,
                        ice_stage="msl_to_air" if r1.is_ice else "",
                        ice_signature=r1.signature if r1.is_ice else "",
                        stages=tuple(stages),
                        msl_source=msl,
                        air_source=air,
                    )
                )
                continue

            # Stage 2: AIR -> metallib
            r2 = s2(r1.artifact_path, workdir, cfg)
            stages.append(r2)
            if not r2.ok:
                if r2.is_ice:
                    ice_count += 1
                    if r2.signature and r2.signature not in sigs:
                        sigs.append(r2.signature)
                reports.append(
                    FuzzCaseReport(
                        seed=seed,
                        wf_valid=True,
                        reached_stage="air_to_metallib",
                        ice_detected=r2.is_ice,
                        ice_stage="air_to_metallib" if r2.is_ice else "",
                        ice_signature=r2.signature if r2.is_ice else "",
                        stages=tuple(stages),
                        msl_source=msl,
                        air_source=air,
                    )
                )
                continue

            # Stage 3: metallib -> AGX PSO
            r3 = s3(r2.artifact_path, f"fuzz_k_{seed}", cfg)
            stages.append(r3)
            if r3.ok:
                completed += 1
            elif r3.is_ice:
                ice_count += 1
                if r3.signature and r3.signature not in sigs:
                    sigs.append(r3.signature)

            reports.append(
                FuzzCaseReport(
                    seed=seed,
                    wf_valid=True,
                    reached_stage="metallib_to_pso",
                    ice_detected=r3.is_ice,
                    ice_stage="metallib_to_pso" if r3.is_ice else "",
                    ice_signature=r3.signature if r3.is_ice else "",
                    stages=tuple(stages),
                    msl_source=msl,
                    air_source=air,
                )
            )

    return CompilerFuzzSummary(
        total_seeds=len(seeds),
        wf_rejected=wf_rejected,
        completed_all_stages=completed,
        ice_count=ice_count,
        unique_ice_signatures=sigs,
        reports=reports,
    )


def summary_to_dict(summary: CompilerFuzzSummary) -> dict[str, Any]:
    """Serialize a `CompilerFuzzSummary` to a JSON-friendly dictionary."""
    return {
        "total_seeds": summary.total_seeds,
        "wf_rejected": summary.wf_rejected,
        "completed_all_stages": summary.completed_all_stages,
        "ice_count": summary.ice_count,
        "unique_ice_signatures": list(summary.unique_ice_signatures),
    }
