"""The pair type of the dispatch-race candidates (Pair; hazardcheck enumerates them,
hazard.lean.pairs). The happens-before relation is Lean's (`CmdOrder.verdictFast`, hazardcheck
`order`, hazard.lean.ordered); the Python one it was checked against is tests/order_ref.py. The
MLX fast-synch fence kernels are Lean's too (HazardBind.fenceOf; tests/bindings_ref.py)."""
from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

from .trace import Op, Trace


@dataclass
class Pair:
    a: Op
    b: Op
    uid: int
    relation: str
    why: str
    uid2: Optional[int] = None
    heap_uid: int = 0
    exact_alias: bool = True
    off_a: int = 0
    off_b: int = 0
    span: int = 0


def _uncommitted(t: Trace, op: Op) -> bool:
    c = t.cbs.get(op.cb)
    return c is not None and c.get("commit") is None
