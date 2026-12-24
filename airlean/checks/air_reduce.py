"""Thin AIR reducer wrapper backed by compiled Lean `airlean-bin wavecheck` (`air_reduce`)."""
from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass
from typing import Any

from airlean.lean import wavecheck

_LABEL_RE = re.compile(r"^([A-Za-z0-9_.-]+):\s*(?:;.*)?$")
_OPAQUE_PTR_RE = re.compile(r"\bptr\s+addrspace\((\d+)\)")


@dataclass(frozen=True)
class ReduceResult:
    original_ir: str
    reduced_ir: str
    original_instrs: int
    reduced_instrs: int
    witness_preserved: bool
    steps_applied: tuple[str, ...]
    lean_verified: bool = True
    lean_output: str = ""


def locate_target_line(ir_text: str, target_line: int) -> tuple[str, int]:
    """Map a 1-based source line number in `ir_text` to `(block_label, instr_idx)`."""
    in_fn = False
    cur_label = "entry"
    idx = 0
    for lineno, raw in enumerate(ir_text.splitlines(), start=1):
        s = raw.strip()
        if not in_fn:
            if s.startswith("define ") and s.endswith("{"):
                in_fn = True
            continue
        if s == "}":
            break
        if not s or s.startswith(";"):
            continue
        m = _LABEL_RE.match(s)
        if m:
            cur_label, idx = m.group(1), 0
            continue
        if lineno >= target_line:
            return cur_label, idx
        idx += 1
    return cur_label, max(0, idx - 1)


def _normalize_for_lean(ir_text: str) -> str:
    return _OPAQUE_PTR_RE.sub(r"i32 addrspace(\1)*", ir_text)


def reduce_air_lean(
    ir_text: str,
    *,
    function: str | None = None,
    steps: list[dict[str, Any]] | None = None,
    mode: str = "elim_dead",
    target_block: str | None = None,
    target_idx: int | None = None,
    keep_vars: list[str] | None = None,
) -> dict[str, Any]:
    """Invoke compiled Lean `AIRLean.IR.Reduce` directly via `wavecheck air_reduce`."""
    req: dict[str, Any] = {"text": _normalize_for_lean(ir_text)}
    if function is not None:
        req["function"] = function
    if steps is not None:
        req["steps"] = steps
    else:
        req["mode"] = mode
        if target_block is not None:
            req["target_block"] = target_block
        if target_idx is not None:
            req["target_idx"] = target_idx
        if keep_vars:
            req["keep_vars"] = keep_vars
    return wavecheck.ask("air_reduce", **req)


def reduce_air_kernel(
    ir_text: str,
    witness_preserves: Callable[[str], bool],
    *,
    target_block: str | None = None,
    target_idx: int | None = None,
    target_line: int | None = None,
    function: str | None = None,
    **_kw: object,
) -> ReduceResult:
    """Minimize an AIR kernel in Lean while fail-closed checking `witness_preserves` at each step."""
    if not witness_preserves(ir_text):
        return ReduceResult(ir_text, ir_text, 0, 0, False, (), lean_verified=False)

    if target_line is not None and (target_block is None or target_idx is None):
        target_block, target_idx = locate_target_line(ir_text, target_line)

    candidate_steps: list[tuple[str, dict[str, Any]]] = []
    if target_block is not None and target_idx is not None:
        candidate_steps.append(("backward_slice", {
            "kind": "backward_slice", "target_block": target_block, "target_idx": int(target_idx),
        }))
    candidate_steps.append(("simplify_branches", {"kind": "simplify_branches"}))
    candidate_steps.append(("elim_dead", {"kind": "elim_dead", "keep_vars": []}))

    cur_text = ir_text
    orig_count = 0
    cur_count = 0
    applied: list[str] = []
    for name, step in candidate_steps:
        res = reduce_air_lean(cur_text, function=function, steps=[step])
        if orig_count == 0:
            orig_count = int(res["before_instrs"])
            cur_count = orig_count
        nxt = str(res["text"])
        nxt_count = int(res["after_instrs"])
        if nxt != cur_text and witness_preserves(nxt):
            cur_text = nxt
            cur_count = nxt_count
            applied.append(name)

    return ReduceResult(
        original_ir=ir_text, reduced_ir=cur_text,
        original_instrs=orig_count, reduced_instrs=cur_count,
        witness_preserved=bool(witness_preserves(cur_text)),
        steps_applied=tuple(applied), lean_verified=True,
    )


def summarize_result(res: ReduceResult) -> dict[str, Any]:
    return {
        "original_instrs": res.original_instrs, "reduced_instrs": res.reduced_instrs,
        "witness_preserved": res.witness_preserved, "steps_applied": list(res.steps_applied),
        "lean_verified": res.lean_verified,
    }
