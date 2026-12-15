"""The barrier-uniformity lint as Python ran it (`airlean/air/lint.py` `barrier_divergence_leads`
before the rule moved to Lean, lean/AIRLean/Verdict/BarrierLint.lean): the reference of the
differential test in tests/test_air_lint.py. `leads(module, kernel)` gives (branch line, barrier
lines) per lead over a module parsed by air_ref.parse."""
from __future__ import annotations

from air_ref.ast import Local

# position arguments that differ between threads of one threadgroup
_VARYING = ("air.thread_position_in_grid", "air.thread_position_in_threadgroup",
            "air.thread_index_in_threadgroup", "air.thread_index_in_simdgroup",
            "air.simdgroup_index_in_threadgroup", "air.thread_index_in_quadgroup",
            "air.quadgroup_index_in_threadgroup")
_BARRIER = "air.wg.barrier"


def _succs(ins) -> list:
    if ins.op == "br":
        return [ins.extra["target"]]
    if ins.op == "condbr":
        return [ins.extra["true"], ins.extra["false"]]
    if ins.op == "switch":
        return [ins.extra["default"]] + [lb for _v, lb in ins.extra["cases"]]
    return []


def _postdoms(blocks: dict) -> dict:
    """label -> set of labels that post-dominate it (exits: blocks without successors)."""
    succ = {b: _succs(blk.instrs[-1]) for b, blk in blocks.items()}
    every = set(blocks)
    pd = {b: ({b} if not succ[b] else set(every)) for b in blocks}
    changed = True
    while changed:
        changed = False
        for b in blocks:
            if not succ[b]:
                continue
            new = {b} | set.intersection(*(pd[s] for s in succ[b] if s in pd))
            if new != pd[b]:
                pd[b], changed = new, True
    return pd


def leads(module, kernel: str) -> list:
    """(branch line, sorted barrier lines) of each lead of kernel `kernel` in a parsed module."""
    fn = module.functions.get(kernel)
    info = module.kernels.get(kernel)
    if fn is None or info is None or not fn.blocks:
        return []
    has_barrier: dict = {}

    def barrier_in(name, depth=0) -> bool:
        if name == _BARRIER:
            return True
        f = module.functions.get(name)
        if f is None or not f.blocks or depth > 8:
            return False
        if name not in has_barrier:
            has_barrier[name] = False
            has_barrier[name] = any(i.op == "call" and barrier_in(i.extra.get("callee", ""), depth + 1)
                                    for b in f.blocks for i in b.instrs)
        return has_barrier[name]

    blocks = {b.label: b for b in fn.blocks}
    pdom = _postdoms(blocks)
    varying = {fn.params[a.index].name for a in info.args
               if a.kind == "builtin" and a.builtin in _VARYING and a.index < len(fn.params)}
    if not varying:
        return []

    def is_var(v) -> bool:
        return isinstance(v, Local) and v.name in varying

    def branch_varying(ins) -> bool:
        return ins.op in ("condbr", "switch") and is_var(ins.args[0])

    def region(b) -> set:
        """Blocks between divergent branch block b and its immediate post-dominator."""
        # the immediate post-dominator: the closest one has the most post-dominators itself
        stop = max((pdom[b] - {b}), key=lambda x: len(pdom[x]), default=None)
        seen, todo = set(), list(_succs(blocks[b].instrs[-1]))
        while todo:
            x = todo.pop()
            if x in seen or x == stop or x not in blocks:
                continue
            seen.add(x)
            todo += _succs(blocks[x].instrs[-1])
        return seen | ({stop} if stop else set())

    changed = True
    while changed:              # def-use and divergent joins to a fixed point
        changed = False
        joins = set()
        for b, blk in blocks.items():
            if branch_varying(blk.instrs[-1]):
                joins |= region(b)
        for blk in fn.blocks:
            for ins in blk.instrs:
                if ins.res is None or ins.res in varying:
                    continue
                if ins.op == "phi":
                    inc = ins.extra.get("incoming") or []
                    var = any(is_var(v) for v, _ in inc) or (
                        blk.label in joins and len({repr(v) for v, _ in inc}) > 1)
                else:
                    var = any(is_var(a) for a in ins.args)
                if var:
                    varying.add(ins.res)
                    changed = True

    def first_barriers(start) -> set:
        """(line of) the first barrier on each path from block `start`; returning paths add none."""
        out, seen, todo = set(), set(), [start]
        while todo:
            x = todo.pop()
            if x in seen or x not in blocks:
                continue
            seen.add(x)
            hit = next((i.line for i in blocks[x].instrs
                        if i.op == "call" and barrier_in(i.extra.get("callee", ""))), None)
            if hit is not None:
                out.add(hit)
            else:
                todo += _succs(blocks[x].instrs[-1])
        return out

    found = []
    for b, blk in blocks.items():
        ins = blk.instrs[-1]
        if not branch_varying(ins):
            continue
        sets = {frozenset(first_barriers(s)) for s in set(_succs(ins))} - {frozenset()}
        if len(sets) < 2:
            continue
        lines = sorted(set().union(*sets))
        found.append((ins.line, lines))
    return found
