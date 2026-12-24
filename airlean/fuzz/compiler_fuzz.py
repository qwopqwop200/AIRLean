"""Dev-only sandboxed 4-stage Metal toolchain / PSO ICE fuzzer (`airlean.fuzz.compiler_fuzz`)."""
from __future__ import annotations

import hashlib
import random
import re
import subprocess
import sys
import tempfile
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from airlean.lean import wavecheck

_ICE_MARKERS = (
    "assertion failed", "unreachable executed", "please submit a bug report", "stack dump:",
    "segmentation fault", "illegal instruction", "internal compiler error",
    "fatal error: error in backend", "agx", "compiler crashed",
)
_LABEL_RE = re.compile(r"^([A-Za-z0-9_.-]+):\s*(?:;.*)?$")
_BR_TGT_RE = re.compile(r"\blabel\s+%([A-Za-z0-9_.-]+)")


@dataclass(frozen=True)
class CompilerFuzzConfig:
    timeout_sec: float = 15.0
    metal_std: str = "metal3.1"
    opt_flags: tuple[str, ...] = ("-O2",)
    require_wf_gate: bool = True
    lean_dir: Path | None = None


@dataclass(frozen=True)
class StageOutcome:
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
    total_seeds: int
    wf_rejected: int
    completed_all_stages: int
    ice_count: int
    unique_ice_signatures: list[str] = field(default_factory=list)
    reports: list[FuzzCaseReport] = field(default_factory=list)


def classify_compiler_failure(
    stage: str, returncode: int, stderr: str, *, timed_out: bool = False,
) -> tuple[bool, str]:
    if timed_out:
        return True, f"{stage}:timeout"
    if returncode == 0:
        return False, ""
    lower = stderr.lower()
    matched = next((m for m in _ICE_MARKERS if m in lower), None)
    if not (returncode < 0 or returncode >= 128) and matched is None:
        return False, ""
    first = next((ln.strip() for ln in stderr.splitlines() if ln.strip()), "")
    norm = re.sub(r"/[^\s:]+", "<PATH>", re.sub(r"0x[0-9a-fA-F]+", "0xADDR", first))
    digest = hashlib.sha256(f"{stage}:{returncode}:{matched}:{norm}".encode()).hexdigest()[:12]
    reason = f"sig{-returncode}" if returncode < 0 else (matched or f"rc{returncode}")
    return True, f"{stage}:{reason}:{digest}"


def generate_valid_msl_and_air(seed: int) -> tuple[str, str]:
    rng = random.Random(seed)
    c1, c2 = rng.randint(1, 31), rng.randint(1, 255)
    use_br, use_fma = bool(rng.randint(0, 1)), bool(rng.randint(0, 1))
    op = rng.choice(["add", "xor", "sub", "mul"])
    mop = {"add": "+", "xor": "^", "sub": "-", "mul": "*"}[op]
    br_msl = (f"  if ((x & {c2}u) != 0u) {{ acc = (acc {mop} (x << {c1 % 16}u)); }}\n"
              if use_br else f"  acc = (acc {mop} (x >> {c1 % 16}u));\n")
    fma_msl = ("  float fv = fma(float(acc), 0.5f, 1.0f);\n  out[gid] = acc ^ as_type<uint>(fv);\n"
               if use_fma else "  out[gid] = acc;\n")
    msl = (f"#include <metal_stdlib>\nusing namespace metal;\nkernel void fuzz_k_{seed}(\n"
           "    device const uint* inp [[buffer(0)]], device uint* out [[buffer(1)]],\n"
           f"    uint gid [[thread_position_in_grid]]) {{\n  uint x = inp[gid];\n  uint acc = x + {c2}u;\n"
           f"{br_msl}{fma_msl}}}\n")
    air = (
        f"define void @fuzz_k_{seed}(i32 %x) {{\nentry:\n  %acc = add i32 %x, {c2}\n  %m = and i32 %x, {c2}\n"
        f"  %cmp = icmp ne i32 %m, 0\n  br i1 %cmp, label %then, label %done\nthen:\n"
        f"  %sh = shl i32 %x, {c1 % 16}\n  %acc2 = {op} i32 %acc, %sh\n  br label %done\ndone:\n"
        "  %res = phi i32 [ %acc2, %then ], [ %acc, %entry ]\n  ret void\n}\n"
        if use_br else
        f"define void @fuzz_k_{seed}(i32 %x) {{\nentry:\n  %acc = add i32 %x, {c2}\n"
        f"  %sh = lshr i32 %x, {c1 % 16}\n  %res = {op} i32 %acc, %sh\n  ret void\n}}\n"
    )
    return msl, air


def check_air_wf_via_lean(air_text: str, *, timeout: float = 60.0, **_kw: object) -> tuple[bool, str]:
    """Validate AIR syntax + CFG well-formedness via compiled Lean `wavecheck`."""
    ans = wavecheck.ask("air_reduce", text=air_text, mode="simplify_branches", timeout=timeout, check_error=False)
    if not ans.get("ok"):
        return False, str(ans.get("error") or "parse failed")
    labels: list[str] = []
    targets: dict[str, list[str]] = {}
    cur = "entry"
    for raw in air_text.splitlines():
        s = raw.strip()
        if m := _LABEL_RE.match(s):
            cur = m.group(1)
            labels.append(cur)
            targets.setdefault(cur, [])
        elif labels:
            targets[cur].extend(_BR_TGT_RE.findall(s))
    lbl_idx = {lb: i for i, lb in enumerate(labels)}
    for lb, tgts in targets.items():
        for t in tgts:
            if t not in lbl_idx:
                return False, f"undefined branch target %{t} in block {lb}"
    if labels:
        graph = [[lbl_idx[t] for t in targets.get(lb, ())] for lb in labels]
        wto = wavecheck.ask("wto_check", graph=graph, entry=0, timeout=timeout, check_error=False)
        if not wto.get("valid"):
            return False, f"invalid CFG WTO: {wto}"
    return True, "wf ok"


def _run_stage(stage: str, cmd: list[str], timeout: float, artifact: Path | None = None, marker: str = "") -> StageOutcome:
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        is_ice, sig = classify_compiler_failure(stage, -1, "", timed_out=True)
        return StageOutcome(stage, False, is_ice=is_ice, timed_out=True, returncode=-1, signature=sig)
    except OSError as exc:
        return StageOutcome(stage, False, returncode=127, stderr=str(exc))
    ok = proc.returncode == 0 and (artifact is None or artifact.exists()) and (not marker or marker in (proc.stdout or ""))
    if ok:
        return StageOutcome(stage, True, artifact_path=str(artifact) if artifact else "")
    is_ice, sig = classify_compiler_failure(stage, proc.returncode, proc.stderr or "")
    return StageOutcome(stage, False, is_ice=is_ice, returncode=proc.returncode, signature=sig, stderr=proc.stderr or "")


def _default_stage1(msl: str, wd: Path, cfg: CompilerFuzzConfig) -> StageOutcome:
    mp, ap = wd / "kernel.metal", wd / "kernel.air"
    mp.write_text(msl, encoding="utf-8")
    return _run_stage("msl_to_air", ["xcrun", "-sdk", "macosx", "metal", f"-std={cfg.metal_std}",
                                     *cfg.opt_flags, "-c", str(mp), "-o", str(ap)], cfg.timeout_sec, ap)


def _default_stage2(air_path: str, wd: Path, cfg: CompilerFuzzConfig) -> StageOutcome:
    lp = wd / "kernel.metallib"
    return _run_stage("air_to_metallib", ["xcrun", "-sdk", "macosx", "metallib", air_path, "-o", str(lp)],
                      cfg.timeout_sec, lp)


def _default_stage3(lib_path: str, kname: str, cfg: CompilerFuzzConfig) -> StageOutcome:
    probe = (f"import sys, Metal, Foundation\ndev = Metal.MTLCreateSystemDefaultDevice()\n"
             f"assert dev\nlib, _ = dev.newLibraryWithURL_error_(Foundation.NSURL.fileURLWithPath_({lib_path!r}), None)\n"
             f"assert lib\nfn = lib.newFunctionWithName_({kname!r})\nassert fn\n"
             "pso, _ = dev.newComputePipelineStateWithFunction_error_(fn, None)\nassert pso\nprint('PSO_OK')\n")
    return _run_stage("metallib_to_pso", [sys.executable, "-c", probe], cfg.timeout_sec, marker="PSO_OK")


def fuzz_compiler_4stage(
    seeds: list[int], *, config: CompilerFuzzConfig | None = None,
    generator: Callable[[int], tuple[str, str]] = generate_valid_msl_and_air,
    wf_checker: Callable[[str], tuple[bool, str]] | None = None,
    stage1_fn: Callable[[str, Path, CompilerFuzzConfig], StageOutcome] | None = None,
    stage2_fn: Callable[[str, Path, CompilerFuzzConfig], StageOutcome] | None = None,
    stage3_fn: Callable[[str, str, CompilerFuzzConfig], StageOutcome] | None = None,
) -> CompilerFuzzSummary:
    cfg = config or CompilerFuzzConfig()
    wf = wf_checker or (lambda ir: check_air_wf_via_lean(ir, timeout=cfg.timeout_sec))
    s1, s2, s3 = stage1_fn or _default_stage1, stage2_fn or _default_stage2, stage3_fn or _default_stage3
    wf_rej = completed = ice_cnt = 0
    sigs, reports = [], []
    for seed in seeds:
        msl, air = generator(seed)
        stages: list[StageOutcome] = []
        if cfg.require_wf_gate:
            ok_wf, msg = wf(air)
            stages.append(StageOutcome("wf_gate", ok=ok_wf, stderr=msg))
            if not ok_wf:
                wf_rej += 1
                reports.append(FuzzCaseReport(seed, False, "wf_gate", False, stages=tuple(stages),
                                              msl_source=msl, air_source=air))
                continue
        with tempfile.TemporaryDirectory(prefix=f"airlean_cfuzz_{seed}_") as td:
            wd = Path(td)
            r = s1(msl, wd, cfg)
            stages.append(r)
            if r.ok:
                r = s2(r.artifact_path, wd, cfg)
                stages.append(r)
            if r.ok:
                r = s3(r.artifact_path, f"fuzz_k_{seed}", cfg)
                stages.append(r)
            if r.ok:
                completed += 1
            elif r.is_ice:
                ice_cnt += 1
                if r.signature and r.signature not in sigs:
                    sigs.append(r.signature)
            reports.append(FuzzCaseReport(
                seed, True, r.stage, r.is_ice, r.stage if r.is_ice else "",
                r.signature if r.is_ice else "", tuple(stages), msl, air,
            ))
    return CompilerFuzzSummary(len(seeds), wf_rej, completed, ice_cnt, sigs, reports)


def summary_to_dict(s: CompilerFuzzSummary) -> dict[str, Any]:
    return {"total_seeds": s.total_seeds, "wf_rejected": s.wf_rejected,
            "completed_all_stages": s.completed_all_stages, "ice_count": s.ice_count,
            "unique_ice_signatures": list(s.unique_ice_signatures)}
