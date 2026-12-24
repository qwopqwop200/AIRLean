"""WebGPU / Vulkan translated-AIR security & robustness admission gate via `wavecheck`."""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections.abc import Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from airlean.lean import wavecheck

EXIT_ADMITTED, EXIT_REJECTED = 0, 1
_EXIT_OP_MAP: dict[str, dict[str, str]] = {
    "pure_arith": {"kind": "pure_arith"}, "external_call": {"kind": "external_call"},
    **{f"read_{s}": {"kind": "read_mem", "space": s} for s in ("thread", "constant", "device", "threadgroup")},
    **{f"atomic_{s}": {"kind": "atomic_rmw", "space": s} for s in ("thread", "constant", "device", "threadgroup")},
}
_PATTERNS = (
    ("extracted_clamp_sub1", "clamp_zero_len_minus_one", re.compile(r"\bclamp\s*\([^,]+,\s*0[uU]?\s*,\s*[^)]*-\s*1[uU]?\s*\)")),
    ("extracted_min_sub1", "min_len_minus_one", re.compile(r"\bmin\s*\([^,]+,\s*[^)]*-\s*1[uU]?\s*\)")),
    ("extracted_slt", "if_slt_len", re.compile(r"\bicmp\s+slt\b")),
)
_ICMP_ULT_RE = re.compile(r"\bicmp\s+ult\b")
_BARRIER_RE = re.compile(r"(sideEffectBarrier|air\.wg\.barrier|threadgroup_barrier)")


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
    kind: str
    body_ops: int = 0
    left: LoopNode | None = None
    right: LoopNode | None = None
    loop_name: str = ""
    direction: str = "ascending"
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


def extract_guard_candidates_from_source(
    text: str, *, max_len: int, buf_bytes: int, stride: int = 4, elem_bytes: int = 4, allow_zero_len: bool = True
) -> list[GuardSpec]:
    has_bar = bool(_BARRIER_RE.search(text))
    found = [GuardSpec(nm, k, max_len, buf_bytes, stride, elem_bytes, allow_zero_len, has_bar)
             for nm, k, rx in _PATTERNS if rx.search(text)]
    if not found:
        kind = "if_ult_len" if _ICMP_ULT_RE.search(text) else "none"
        found.append(GuardSpec(f"extracted_{kind}", kind, max_len, buf_bytes, stride, elem_bytes, allow_zero_len, has_bar))
    return found


def _loop_to_rpc(n: LoopNode) -> dict[str, Any]:
    if n.kind == "leaf":
        return {"kind": "leaf", "body_ops": n.body_ops}
    if n.kind in ("seq", "branch"):
        assert n.left is not None and n.right is not None
        return {"kind": n.kind, "a": _loop_to_rpc(n.left), "b": _loop_to_rpc(n.right)}
    if n.kind == "loop":
        assert n.body is not None
        return {
            "kind": "loop",
            "cert": {"loop_name": n.loop_name, "dir": n.direction, "init_bound": n.init_bound,
                     "step_delta": n.step_delta, "exit_bound": n.exit_bound, "bit_width": n.bit_width},
            "exit_slice": {"loop_name": n.loop_name, "ops": [_EXIT_OP_MAP[o] for o in n.exit_ops]},
            "body": _loop_to_rpc(n.body),
        }
    raise ValueError(f"unknown LoopNode kind: {n.kind!r}")


def admit_shader(req: AdmissionRequest, **_kw: object) -> AdmissionVerdict:
    tree_rpc = _loop_to_rpc(req.loop_tree)
    spin_rpc = {"num_tgs": req.spin_graph.num_tgs, "threads_per_tg": req.spin_graph.threads_per_tg,
                "co_residency": req.spin_graph.co_residency, "edges": [asdict(e) for e in req.spin_graph.edges]}
    guards_rpc = [
        {"access_name": g.access_name, "guard": g.guard_kind, "allow_zero_len": g.allow_zero_len,
         "stride": g.stride, "elem_bytes": g.elem_bytes, "max_len": g.max_len, "buf_bytes": g.buf_bytes,
         "has_side_effect_barrier": g.has_side_effect_barrier}
        for g in req.guards
    ]
    rob, bud, spin = wavecheck.ask_batch([
        {"op": "robustness_cert", "kernel_name": req.kernel, "guards": guards_rpc, "loop_tree": tree_rpc,
         "max_step_budget": req.max_step_budget, "spin_graph": spin_rpc,
         "require_side_effect_barriers": req.require_side_effect_barriers},
        {"op": "exec_budget", "tree": tree_rpc, "max_budget": req.max_step_budget},
        {"op": "spin_deadlock", **spin_rpc},
    ])
    return AdmissionVerdict(
        req.kernel, bool(rob.get("ok", False)), True, int(bud.get("step_budget", 0)), req.max_step_budget,
        bool(spin.get("deadlock", False)), list(rob.get("failures", [])),
        {"robustness": rob, "exec_budget": bud, "spin_deadlock": spin},
    )


def request_from_ll(ll_path: Path) -> AdmissionRequest:
    txt = ll_path.read_text(encoding="utf-8")
    m = re.search(r"define\s+[^@]*@([A-Za-z0-9_.$]+)\s*\(", txt)
    return AdmissionRequest(
        m.group(1) if m else ll_path.stem, tuple(extract_guard_candidates_from_source(txt, max_len=64, buf_bytes=256)),
        LoopNode("leaf", max(1, len(txt.splitlines()))), 100000, SpinGraphSpec(1, 1), False,
    )


def _loop_from_json(o: dict[str, Any]) -> LoopNode:
    k = o["kind"]
    if k == "leaf":
        return LoopNode("leaf", int(o.get("body_ops", 0)))
    if k in ("seq", "branch"):
        return LoopNode(k, left=_loop_from_json(o["left"]), right=_loop_from_json(o["right"]))
    if k == "loop":
        return LoopNode(
            "loop", loop_name=o.get("loop_name", ""), direction=o.get("direction", "ascending"),
            init_bound=int(o.get("init_bound", 0)), step_delta=int(o.get("step_delta", 1)),
            exit_bound=int(o.get("exit_bound", 0)), bit_width=int(o.get("bit_width", 64)),
            exit_ops=tuple(o.get("exit_ops", ("pure_arith",))), body=_loop_from_json(o["body"]),
        )
    raise ValueError(f"unknown LoopNode kind: {k!r}")


def request_from_json(d: dict[str, Any]) -> AdmissionRequest:
    sg = d.get("spin_graph", {"num_tgs": 1, "co_residency": 1, "edges": []})
    return AdmissionRequest(
        d["kernel"], tuple(GuardSpec(**g) for g in d.get("guards", ())), _loop_from_json(d["loop_tree"]),
        int(d["max_step_budget"]),
        SpinGraphSpec(int(sg["num_tgs"]), int(sg["co_residency"]), int(sg.get("threads_per_tg", 1)),
                      tuple(SpinEdgeSpec(**e) for e in sg.get("edges", ()))),
        bool(d.get("require_side_effect_barriers", True)),
    )


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="airlean webgpu-gate", description="WebGPU/Vulkan robustness admission gate")
    p.add_argument("input", type=Path)
    p.add_argument("--json", nargs="?", const="-", default=None)
    return p


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(list(argv) if argv is not None else None)
    req = request_from_ll(args.input) if args.input.suffix == ".ll" else request_from_json(json.loads(args.input.read_text(encoding="utf-8")))
    verdict = admit_shader(req)
    if args.json:
        payload = json.dumps(asdict(verdict), indent=2) + "\n"
        print(payload, end="") if args.json == "-" else Path(args.json).write_text(payload, encoding="utf-8")
    else:
        print(f"{verdict.kernel}: {'ADMITTED' if verdict.admitted else 'REJECTED'} (budget {verdict.step_budget}/{verdict.max_step_budget})")
    return EXIT_ADMITTED if verdict.admitted else EXIT_REJECTED


if __name__ == "__main__":
    sys.exit(main())
