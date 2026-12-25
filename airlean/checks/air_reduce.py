"""Thin AIR reducer shim backed by compiled Lean `wavecheck air_reduce`."""
from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import make_dataclass
from typing import Any

from airlean.lean import wavecheck

_LABEL_RE, _OPAQUE_PTR_RE = re.compile(r"^([A-Za-z0-9_.-]+):\s*(?:;.*)?$"), re.compile(r"\bptr\s+addrspace\((\d+)\)")
ReduceResult = make_dataclass(
    "ReduceResult",
    [("original_ir", str), ("reduced_ir", str), ("original_instrs", int), ("reduced_instrs", int),
     ("witness_preserved", bool), ("steps_applied", tuple[str, ...]), ("lean_verified", bool, True),
     ("lean_output", str, "")],
    frozen=True,
)

def locate_target_line(ir_text: str, target_line: int) -> tuple[str, int]:
    in_fn, cur_label, idx = False, "entry", 0
    for lineno, raw in enumerate(ir_text.splitlines(), start=1):
        s = raw.strip()
        if not in_fn:
            in_fn = s.startswith("define ") and s.endswith("{")
        elif s == "}":
            break
        elif s and not s.startswith(";"):
            if m := _LABEL_RE.match(s):
                cur_label, idx = m.group(1), 0
            elif lineno >= target_line:
                return cur_label, idx
            else:
                idx += 1
    return cur_label, max(0, idx - 1)

def reduce_air_lean(
    ir_text: str, *, function: str | None = None, steps: list[dict[str, Any]] | None = None,
    mode: str = "elim_dead", target_block: str | None = None, target_idx: int | None = None,
    keep_vars: list[str] | None = None,
) -> dict[str, Any]:
    req: dict[str, Any] = {"text": _OPAQUE_PTR_RE.sub(r"i32 addrspace(\1)*", ir_text),
                           **({"function": function} if function is not None else {})}
    if steps is not None:
        req["steps"] = steps
    else:
        req.update({"mode": mode, **{k: v for k, v in (
            ("target_block", target_block), ("target_idx", target_idx), ("keep_vars", keep_vars or None)
        ) if v is not None}})
    return wavecheck.ask("air_reduce", **req)

def reduce_air_kernel(
    ir_text: str, witness_preserves: Callable[[str], bool], *, target_block: str | None = None,
    target_idx: int | None = None, target_line: int | None = None, function: str | None = None, **_kw: object,
) -> ReduceResult:
    if not witness_preserves(ir_text):
        return ReduceResult(ir_text, ir_text, 0, 0, False, (), lean_verified=False)
    if target_line is not None and (target_block is None or target_idx is None):
        target_block, target_idx = locate_target_line(ir_text, target_line)
    bs = [("backward_slice", {"kind": "backward_slice", "target_block": target_block, "target_idx": int(target_idx)})]
    steps = (bs if target_block is not None and target_idx is not None else []) + [
        ("simplify_branches", {"kind": "simplify_branches"}), ("elim_dead", {"kind": "elim_dead", "keep_vars": []})
    ]
    cur, orig_n, cur_n, applied = ir_text, 0, 0, []
    for name, step in steps:
        res = reduce_air_lean(cur, function=function, steps=[step])
        if orig_n == 0:
            orig_n = cur_n = int(res["before_instrs"])
        if (nxt := str(res["text"])) != cur and witness_preserves(nxt):
            cur, cur_n = nxt, int(res["after_instrs"])
            applied.append(name)
    return ReduceResult(ir_text, cur, orig_n, cur_n, bool(witness_preserves(cur)), tuple(applied), True)

def summarize_result(res: ReduceResult) -> dict[str, Any]:
    return {"original_instrs": res.original_instrs, "reduced_instrs": res.reduced_instrs,
            "witness_preserved": res.witness_preserved, "steps_applied": list(res.steps_applied),
            "lean_verified": res.lean_verified}
