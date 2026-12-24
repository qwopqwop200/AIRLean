"""WebGPU / Vulkan translated-AIR security & robustness admission gate.

Drives four Lean 4 proof modules as a single fail-closed admission gate for translated shaders
(e.g., WGSL/SPIR-V -> MSL/AIR via Naga or Tint):

1. ``AIRLean.Prove.GuardAudit``: exact 32-bit ``BitVec`` bounds-guard completeness (catches
   ``len == 0`` unsigned underflow in ``min(idx, len - 1)`` / ``clamp(idx, 0, len - 1)``,
   signed/unsigned comparison mix-ups, 32-bit stride wraparound, and missing ``sideEffectBarrier``).
2. ``AIRLean.Prove.ExecBudget``: pure-exit loop slices (rejecting Deathray-style spin loops) and
   hierarchical nested-loop step budgets.
3. ``AIRLean.Prove.SpinDeadlock``: OBE forward-progress deadlock detection with bounded-retry
   escape hatch.
4. ``AIRLean.Prove.RobustnessCert``: unified admission certificate combining all three pillars.

Python extracts candidates and formats requests; Lean decides admission.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections.abc import Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from airlean.errors import ToolError
from airlean.paths import REPO

EXIT_ADMITTED = 0
EXIT_REJECTED = 1

_GUARD_KIND_TO_LEAN = {
    "min_len_minus_one": "GuardKind.minLenMinusOne",
    "clamp_zero_len_minus_one": "GuardKind.clampZeroLenMinusOne",
    "if_ult_len": "GuardKind.ifUltLen",
    "if_slt_len": "GuardKind.ifSltLen",
    "if_len_pos_then_min": "GuardKind.ifLenPosThenMin",
    "none": "GuardKind.none",
}

_EXIT_OP_TO_LEAN = {
    "pure_arith": "ExitSliceOp.pureArith",
    "read_thread": "(ExitSliceOp.readMem .thread)",
    "read_constant": "(ExitSliceOp.readMem .constant)",
    "read_device": "(ExitSliceOp.readMem .device)",
    "read_threadgroup": "(ExitSliceOp.readMem .threadgroup)",
    "atomic_thread": "(ExitSliceOp.atomicRmw .thread)",
    "atomic_constant": "(ExitSliceOp.atomicRmw .constant)",
    "atomic_device": "(ExitSliceOp.atomicRmw .device)",
    "atomic_threadgroup": "(ExitSliceOp.atomicRmw .threadgroup)",
    "external_call": "ExitSliceOp.externalCall",
}


@dataclass(frozen=True)
class GuardSpec:
    access_name: str
    guard_kind: str
    max_len: int
    buf_bytes: int
    stride: int = 4
    elem_bytes: int = 4
    allow_zero_len: bool = True
    has_side_effect_barrier: bool = True


@dataclass(frozen=True)
class LoopNode:
    kind: str  # "leaf" | "seq" | "branch" | "loop"
    body_ops: int = 0
    left: LoopNode | None = None
    right: LoopNode | None = None
    loop_name: str = ""
    direction: str = "ascending"  # "ascending" | "descending"
    init_bound: int = 0
    step_delta: int = 1
    exit_bound: int = 0
    bit_width: int = 64
    exit_ops: tuple[str, ...] = ("pure_arith",)
    body: LoopNode | None = None


@dataclass(frozen=True)
class SpinEdgeSpec:
    waiter_tg: int
    flag_loc: int
    releaser_tg: int
    waiter_thread: int = 0
    wait_pc: int = 0
    max_retries: int | None = None


@dataclass(frozen=True)
class SpinGraphSpec:
    num_tgs: int
    co_residency: int
    threads_per_tg: int = 1
    edges: tuple[SpinEdgeSpec, ...] = ()


@dataclass(frozen=True)
class AdmissionRequest:
    kernel: str
    guards: tuple[GuardSpec, ...]
    loop_tree: LoopNode
    max_step_budget: int
    spin_graph: SpinGraphSpec
    require_side_effect_barriers: bool = True


@dataclass
class AdmissionVerdict:
    kernel: str
    admitted: bool
    lean_verified: bool
    step_budget: int
    max_step_budget: int
    obe_deadlock: bool
    failures: list[dict[str, Any]] = field(default_factory=list)
    raw_lean: dict[str, Any] | None = None


_MIN_SUB1_RE = re.compile(r"\bmin\s*\([^,]+,\s*[^)]*-\s*1[uU]?\s*\)")
_CLAMP_SUB1_RE = re.compile(r"\bclamp\s*\([^,]+,\s*0[uU]?\s*,\s*[^)]*-\s*1[uU]?\s*\)")
_ICMP_SLT_RE = re.compile(r"\bicmp\s+slt\b")
_ICMP_ULT_RE = re.compile(r"\bicmp\s+ult\b")
_SIDE_EFFECT_BARRIER_RE = re.compile(r"(sideEffectBarrier|air\.wg\.barrier|threadgroup_barrier)")


def extract_guard_candidates_from_source(
    text: str,
    *,
    max_len: int,
    buf_bytes: int,
    stride: int = 4,
    elem_bytes: int = 4,
    allow_zero_len: bool = True,
) -> list[GuardSpec]:
    """Scan translated MSL or AIR text for software bounds-guard idioms (candidate extractor only).

    Every extracted candidate is handed to Lean's ``GuardAudit`` / ``RobustnessCert`` for decision.
    """
    has_barrier = bool(_SIDE_EFFECT_BARRIER_RE.search(text))
    found: list[GuardSpec] = []
    if _CLAMP_SUB1_RE.search(text):
        found.append(
            GuardSpec(
                access_name="extracted_clamp_sub1",
                guard_kind="clamp_zero_len_minus_one",
                max_len=max_len,
                buf_bytes=buf_bytes,
                stride=stride,
                elem_bytes=elem_bytes,
                allow_zero_len=allow_zero_len,
                has_side_effect_barrier=has_barrier,
            )
        )
    if _MIN_SUB1_RE.search(text):
        found.append(
            GuardSpec(
                access_name="extracted_min_sub1",
                guard_kind="min_len_minus_one",
                max_len=max_len,
                buf_bytes=buf_bytes,
                stride=stride,
                elem_bytes=elem_bytes,
                allow_zero_len=allow_zero_len,
                has_side_effect_barrier=has_barrier,
            )
        )
    if _ICMP_SLT_RE.search(text):
        found.append(
            GuardSpec(
                access_name="extracted_slt",
                guard_kind="if_slt_len",
                max_len=max_len,
                buf_bytes=buf_bytes,
                stride=stride,
                elem_bytes=elem_bytes,
                allow_zero_len=allow_zero_len,
                has_side_effect_barrier=has_barrier,
            )
        )
    if _ICMP_ULT_RE.search(text) and not found:
        found.append(
            GuardSpec(
                access_name="extracted_ult",
                guard_kind="if_ult_len",
                max_len=max_len,
                buf_bytes=buf_bytes,
                stride=stride,
                elem_bytes=elem_bytes,
                allow_zero_len=allow_zero_len,
                has_side_effect_barrier=has_barrier,
            )
        )
    if not found:
        found.append(
            GuardSpec(
                access_name="extracted_unguarded",
                guard_kind="none",
                max_len=max_len,
                buf_bytes=buf_bytes,
                stride=stride,
                elem_bytes=elem_bytes,
                allow_zero_len=allow_zero_len,
                has_side_effect_barrier=has_barrier,
            )
        )
    return found


def _lean_bool(b: bool) -> str:
    return "true" if b else "false"


def _lean_str(s: str) -> str:
    return json.dumps(s)


def _lean_guard(g: GuardSpec) -> str:
    kind = _GUARD_KIND_TO_LEAN.get(g.guard_kind)
    if kind is None:
        raise ValueError(f"unknown guard kind: {g.guard_kind!r}")
    return (
        f"{{ accessName := {_lean_str(g.access_name)}, guard := {kind}, "
        f"allowZeroLen := {_lean_bool(g.allow_zero_len)}, "
        f"stride := {g.stride}, elemBytes := {g.elem_bytes}, "
        f"maxLen := {g.max_len}, bufBytes := {g.buf_bytes}, "
        f"hasSideEffectBarrier := {_lean_bool(g.has_side_effect_barrier)} }}"
    )


def _lean_loop_tree(node: LoopNode) -> str:
    if node.kind == "leaf":
        return f"(LoopTree.leaf {node.body_ops})"
    if node.kind == "seq":
        assert node.left is not None and node.right is not None
        return f"(LoopTree.seq {_lean_loop_tree(node.left)} {_lean_loop_tree(node.right)})"
    if node.kind == "branch":
        assert node.left is not None and node.right is not None
        return f"(LoopTree.branch {_lean_loop_tree(node.left)} {_lean_loop_tree(node.right)})"
    if node.kind == "loop":
        assert node.body is not None
        dir_expr = ".ascending" if node.direction == "ascending" else ".descending"
        ops_expr = ", ".join(_EXIT_OP_TO_LEAN[op] for op in node.exit_ops)
        cert_expr = (
            f"{{ loopName := {_lean_str(node.loop_name)}, dir := {dir_expr}, "
            f"initBound := ({node.init_bound} : Int), stepDelta := ({node.step_delta} : Int), "
            f"exitBound := ({node.exit_bound} : Int), bitWidth := {node.bit_width} }}"
        )
        slice_expr = f"{{ loopName := {_lean_str(node.loop_name)}, ops := [{ops_expr}] }}"
        return f"(LoopTree.loop {cert_expr} {slice_expr} {_lean_loop_tree(node.body)})"
    raise ValueError(f"unknown LoopNode kind: {node.kind!r}")


def _lean_spin_edge(e: SpinEdgeSpec) -> str:
    retries = "none" if e.max_retries is None else f"(some {e.max_retries})"
    return (
        f"{{ waiterTg := {e.waiter_tg}, waiterThread := {e.waiter_thread}, "
        f"waitPc := {e.wait_pc}, flagLoc := {e.flag_loc}, "
        f"releaserTg := {e.releaser_tg}, maxRetries := {retries} }}"
    )


def _lean_spin_graph(sg: SpinGraphSpec) -> str:
    edges_expr = ", ".join(_lean_spin_edge(e) for e in sg.edges)
    return (
        f"{{ numTgs := {sg.num_tgs}, threadsPerTg := {sg.threads_per_tg}, "
        f"coResidency := {sg.co_residency}, edges := [{edges_expr}] }}"
    )


def build_lean_admission_script(req: AdmissionRequest) -> str:
    """Emit a Lean 4 script evaluated by ``AIRLean.Prove.RobustnessCert``."""
    guards_expr = ", ".join(_lean_guard(g) for g in req.guards)
    lines = [
        "import AIRLean.Prove.RobustnessCert",
        "open AIRLean.Prove.GuardAudit",
        "open AIRLean.Prove.ExecBudget",
        "open AIRLean.Prove.SpinDeadlock",
        "open AIRLean.Prove.RobustnessCert",
        "open AIRLean.Prove.UniversalSafety",
        "",
        "def certReq : RobustnessCert := {",
        f"  kernelName := {_lean_str(req.kernel)},",
        f"  guards := [{guards_expr}],",
        f"  loopTree := {_lean_loop_tree(req.loop_tree)},",
        f"  maxStepBudget := {req.max_step_budget},",
        f"  spinGraph := {_lean_spin_graph(req.spin_graph)},",
        f"  requireSideEffectBarriers := {_lean_bool(req.require_side_effect_barriers)}",
        "}",
        "#eval IO.println certReq.toJson.compress",
    ]
    return "\n".join(lines) + "\n"


def admit_shader(
    req: AdmissionRequest,
    *,
    lean_dir: Path | None = None,
    timeout_s: float = 60.0,
) -> AdmissionVerdict:
    """Run the fail-closed WebGPU/Vulkan admission gate decided by Lean 4 ``RobustnessCert``."""
    script = build_lean_admission_script(req)
    cwd = lean_dir or (REPO / "lean")
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            input=script,
            text=True,
            capture_output=True,
            cwd=str(cwd),
            timeout=timeout_s,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ToolError(f"Lean RobustnessCert failed to execute: {exc}") from exc
    if proc.returncode != 0:
        raise ToolError(
            f"Lean RobustnessCert exited {proc.returncode}: {proc.stderr.strip() or proc.stdout.strip()}"
        )
    payload: dict[str, Any] | None = None
    for line in reversed(proc.stdout.splitlines()):
        text = line.strip()
        if text.startswith("{") and text.endswith("}"):
            payload = json.loads(text)
            break
    if payload is None:
        raise ToolError(f"Lean RobustnessCert produced no JSON payload: {proc.stdout!r}")
    return AdmissionVerdict(
        kernel=req.kernel,
        admitted=bool(payload.get("admitted", False)),
        lean_verified=True,
        step_budget=int(payload.get("step_budget", 0)),
        max_step_budget=int(payload.get("max_step_budget", req.max_step_budget)),
        obe_deadlock=bool(payload.get("obe_deadlock", False)),
        failures=list(payload.get("failures", [])),
        raw_lean=payload,
    )


def _loop_from_json(obj: dict[str, Any]) -> LoopNode:
    kind = obj["kind"]
    if kind == "leaf":
        return LoopNode(kind="leaf", body_ops=int(obj.get("body_ops", 0)))
    if kind in ("seq", "branch"):
        return LoopNode(
            kind=kind,
            left=_loop_from_json(obj["left"]),
            right=_loop_from_json(obj["right"]),
        )
    if kind == "loop":
        return LoopNode(
            kind="loop",
            loop_name=obj.get("loop_name", ""),
            direction=obj.get("direction", "ascending"),
            init_bound=int(obj.get("init_bound", 0)),
            step_delta=int(obj.get("step_delta", 1)),
            exit_bound=int(obj.get("exit_bound", 0)),
            bit_width=int(obj.get("bit_width", 64)),
            exit_ops=tuple(obj.get("exit_ops", ("pure_arith",))),
            body=_loop_from_json(obj["body"]),
        )
    raise ValueError(f"unknown LoopNode kind: {kind!r}")


def request_from_json(data: dict[str, Any]) -> AdmissionRequest:
    guards = tuple(GuardSpec(**g) for g in data.get("guards", ()))
    sg_data = data.get("spin_graph", {"num_tgs": 1, "co_residency": 1, "edges": []})
    edges = tuple(SpinEdgeSpec(**e) for e in sg_data.get("edges", ()))
    spin_graph = SpinGraphSpec(
        num_tgs=int(sg_data["num_tgs"]),
        co_residency=int(sg_data["co_residency"]),
        threads_per_tg=int(sg_data.get("threads_per_tg", 1)),
        edges=edges,
    )
    return AdmissionRequest(
        kernel=data["kernel"],
        guards=guards,
        loop_tree=_loop_from_json(data["loop_tree"]),
        max_step_budget=int(data["max_step_budget"]),
        spin_graph=spin_graph,
        require_side_effect_barriers=bool(data.get("require_side_effect_barriers", True)),
    )


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="airlean webgpu-gate", description="WebGPU/Vulkan robustness admission gate")
    p.add_argument("request_json", type=Path, help="Path to JSON admission request")
    p.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON verdict")
    return p


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(list(argv) if argv is not None else None)
    req = request_from_json(json.loads(args.request_json.read_text(encoding="utf-8")))
    verdict = admit_shader(req)
    if args.as_json:
        print(json.dumps(asdict(verdict), indent=2))
    else:
        state = "ADMITTED" if verdict.admitted else "REJECTED"
        print(f"{verdict.kernel}: {state} (budget {verdict.step_budget}/{verdict.max_step_budget})")
    return EXIT_ADMITTED if verdict.admitted else EXIT_REJECTED


if __name__ == "__main__":
    sys.exit(main())
