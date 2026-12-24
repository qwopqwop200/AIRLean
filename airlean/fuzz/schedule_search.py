"""Dev-only schedule search heuristics feeding Lean `ReplayPrefix` replay checkers.

Implements two complementary state-space reduction techniques for Metal threadgroup schedule
exploration:
1. SPIN-style two-phase Bounded Context Switching (`bcs_schedules`):
   - `B_PHASE1`: continue running the current thread without consuming preemption budget.
   - `B_PHASE2`: preempt to another runnable thread, consuming 1 preemption up to `max_preemptions`.
   Combined with a static `has_global` AIR instruction classifier (`is_thread_local_air_op`)
   that collapses consecutive thread-private instructions into single macro-steps.
2. Stateright-style `RewritePlan` symmetry canonicalization (`canonical_thread_key`,
   `dedup_symmetric_states`):
   - Deduplicates thread-ID permutations during Python schedule search while preserving the
     original un-canonicalized `ReplayPrefix` action trace verbatim for exact Lean replay.

Zero-FP boundary: this module NEVER assigns bug tiers (`CONFIRMED`/`DEFINITE`). It only
generates candidate `ReplayPrefix` JSON objects (`{"targetTg", "witnessLine", "choices"}`)
for `lean/AIRLean/Sem/ReplayPrefix.lean` to replay and verify.
"""
from __future__ import annotations

import itertools
import re
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass

__all__ = [
    "B_PHASE1",
    "B_PHASE2",
    "MacroStep",
    "RewritePlan",
    "is_thread_local_air_op",
    "has_global_effect",
    "collapse_macro_steps",
    "bcs_schedules",
    "canonical_thread_key",
    "dedup_symmetric_states",
]

B_PHASE1 = "B_PHASE1"
B_PHASE2 = "B_PHASE2"

_ASSIGN_RE = re.compile(r"^\s*(?:%[^\s=]+\s*=\s*)?(?:tail\s+|musttail\s+|notail\s+)?([a-zA-Z_][\w.]*)")
_ADDRSPACE_RE = re.compile(r"addrspace\(\s*(\d+)\s*\)")
_CALL_TARGET_RE = re.compile(r"@([\"A-Za-z0-9_.$:-]+)")

_PURE_LOCAL_OPS: frozenset[str] = frozenset({
    "add", "sub", "mul", "udiv", "sdiv", "urem", "srem",
    "shl", "lshr", "ashr", "and", "or", "xor",
    "fadd", "fsub", "fmul", "fdiv", "frem", "fneg",
    "icmp", "fcmp", "select", "freeze", "phi",
    "trunc", "zext", "sext", "fptrunc", "fpext",
    "fptoui", "fptosi", "uitofp", "sitofp",
    "ptrtoint", "inttoptr", "bitcast", "addrspacecast",
    "getelementptr",
    "extractelement", "insertelement", "shufflevector",
    "extractvalue", "insertvalue",
    "alloca", "br", "switch", "ret", "unreachable",
})

_GLOBAL_SYNC_OPS: frozenset[str] = frozenset({
    "atomicrmw", "cmpxchg", "fence",
})

_GLOBAL_CALL_MARKERS: tuple[str, ...] = (
    "air.wg.barrier",
    "air.simdgroup.barrier",
    "air.threadgroup.barrier",
    "air.barrier",
    "air.atomic",
    "air.simd_",
    "air.quad_",
    "air.sub_group",
    "air.write_texture",
    "air.read_texture",
    "air.sample_texture",
    "air.threadgroup_barrier",
    "llvm.memcpy",
    "llvm.memmove",
    "llvm.memset",
)

_PURE_CALL_PREFIXES: tuple[str, ...] = (
    "air.fast_",
    "air.fma",
    "air.clz",
    "air.ctz",
    "air.popcount",
    "air.reverse_bits",
    "air.extract_bits",
    "air.insert_bits",
    "air.clamp",
    "air.min",
    "air.max",
    "air.fmin",
    "air.fmax",
    "air.abs",
    "air.fabs",
    "air.sqrt",
    "air.rsqrt",
    "air.sin",
    "air.cos",
    "air.exp",
    "air.log",
    "air.floor",
    "air.ceil",
    "air.trunc",
    "air.rint",
    "air.round",
    "air.get_thread_position",
    "air.get_threadgroup_position",
    "air.get_threads_per",
    "llvm.fmuladd",
    "llvm.fma",
    "llvm.abs",
    "llvm.fabs",
    "llvm.smin",
    "llvm.smax",
    "llvm.umin",
    "llvm.umax",
    "llvm.minnum",
    "llvm.maxnum",
    "llvm.minimum",
    "llvm.maximum",
    "llvm.fshl",
    "llvm.fshr",
    "llvm.ctlz",
    "llvm.cttz",
    "llvm.ctpop",
    "llvm.bitreverse",
    "llvm.bswap",
    "llvm.sqrt",
    "llvm.floor",
    "llvm.ceil",
    "llvm.trunc",
    "llvm.rint",
    "llvm.round",
    "llvm.copysign",
    "llvm.lifetime.",
    "llvm.dbg.",
)

# Metal AIR address spaces:
#   0: default/stack alloca (thread-private in Metal AIR unless @global/atomic/volatile)
#   1: device (global mutable)
#   2: constant (device read-only)
#   3: threadgroup (shared mutable)
#   5: thread (private)
_SHARED_MUTABLE_ADDRSPACES: frozenset[int] = frozenset({1, 3})
_PRIVATE_ADDRSPACES: frozenset[int] = frozenset({0, 5})


def is_thread_local_air_op(instruction: str) -> bool:
    """Return True iff an AIR/LLVM IR instruction is statically thread-local (`has_global == False`).

    Conservative by design: unknown calls, device (`addrspace(1)`), threadgroup (`addrspace(3)`),
    atomic, volatile, barrier, and SIMD-collective instructions return False so preemption points
    around shared/inter-thread effects are never collapsed away.
    """
    text = (instruction or "").split(";", 1)[0].strip()
    if not text:
        return True
    m = _ASSIGN_RE.match(text)
    if not m:
        return False
    op = m.group(1).lower()

    if op in _PURE_LOCAL_OPS:
        return True
    if op in _GLOBAL_SYNC_OPS:
        return False

    if op in ("load", "store"):
        low = text.lower()
        if "atomic " in low or "volatile " in low:
            return False
        spaces = [int(x) for x in _ADDRSPACE_RE.findall(low)]
        if any(sp in _SHARED_MUTABLE_ADDRSPACES for sp in spaces):
            return False
        if "@" in text:
            return False
        if spaces and all(sp in _PRIVATE_ADDRSPACES for sp in spaces):
            return True
        # Bare `ptr` without explicit addrspace: treat private only for explicit stack-like local
        # accesses (no addrspace(1)/(3), no atomic/volatile, no global symbol).
        return not spaces

    if op == "call":
        low = text.lower()
        if any(tok in low for tok in _GLOBAL_CALL_MARKERS):
            return False
        cm = _CALL_TARGET_RE.search(text)
        if not cm:
            return False
        callee = cm.group(1).strip('"').lower()
        return any(callee.startswith(pref) for pref in _PURE_CALL_PREFIXES)

    return False


def has_global_effect(instruction: str) -> bool:
    """Inverse of `is_thread_local_air_op`: True if the instruction may interact across threads."""
    return not is_thread_local_air_op(instruction)


@dataclass(frozen=True)
class MacroStep:
    """A maximal run of thread-local AIR ops terminated by a global/sync op (or end of stream)."""

    thread: int
    instructions: tuple[str, ...]
    start_pc: int
    end_pc: int
    has_global: bool


def collapse_macro_steps(thread: int, instructions: Sequence[str]) -> list[MacroStep]:
    """Collapse consecutive thread-local AIR ops into macro-steps ending at each global/sync op."""
    steps: list[MacroStep] = []
    buf: list[str] = []
    start = 0
    for pc, raw in enumerate(instructions):
        instr = str(raw).strip()
        if not instr:
            continue
        if not buf:
            start = pc
        buf.append(instr)
        if has_global_effect(instr):
            steps.append(MacroStep(
                thread=int(thread),
                instructions=tuple(buf),
                start_pc=start,
                end_pc=pc + 1,
                has_global=True,
            ))
            buf = []
    if buf:
        steps.append(MacroStep(
            thread=int(thread),
            instructions=tuple(buf),
            start_pc=start,
            end_pc=len(instructions),
            has_global=False,
        ))
    return steps


def _thread_step_counts(
    thread_programs: Sequence[int] | Mapping[int, Sequence[str] | int] | Sequence[Sequence[str]],
    *,
    collapse_local: bool,
) -> tuple[list[int], dict[int, int]]:
    if isinstance(thread_programs, Mapping):
        tids = sorted(int(k) for k in thread_programs)
        counts: dict[int, int] = {}
        for tid in tids:
            prog = thread_programs[tid]
            if isinstance(prog, int):
                counts[tid] = max(0, int(prog))
            else:
                instrs = [str(x) for x in prog if str(x).strip()]
                counts[tid] = len(collapse_macro_steps(tid, instrs)) if collapse_local else len(instrs)
        return tids, counts

    seq = list(thread_programs)
    tids = list(range(len(seq)))
    counts = {}
    for tid, prog in enumerate(seq):
        if isinstance(prog, int):
            counts[tid] = max(0, int(prog))
        else:
            instrs = [str(x) for x in prog if str(x).strip()]
            counts[tid] = len(collapse_macro_steps(tid, instrs)) if collapse_local else len(instrs)
    return tids, counts


def bcs_schedules(
    thread_programs: Sequence[int] | Mapping[int, Sequence[str] | int] | Sequence[Sequence[str]],
    *,
    max_preemptions: int = 2,
    max_schedules: int = 256,
    target_tg: int = 0,
    witness_line: int = 0,
    collapse_local: bool = True,
    include_phases: bool = False,
) -> list[dict]:
    """Enumerate SPIN-style two-phase Bounded Context Switching schedules for Lean `ReplayPrefix`.

    - `B_PHASE1`: keep running `current_thread` without consuming preemption budget.
    - `B_PHASE2`: preempt `current_thread` (while still runnable) to another runnable thread,
      consuming 1 preemption up to `max_preemptions`.
    - Voluntary switch after `current_thread` finishes its remaining macro-steps costs 0 preemptions.

    Returns candidate dicts with Lean `ReplayPrefix.fromJson` schema:
    `{"targetTg", "witnessLine", "choices", "preemptions", ...}`.
    """
    if max_preemptions < 0:
        raise ValueError("max_preemptions must be >= 0")
    if max_schedules < 1:
        return []

    tids, init_counts = _thread_step_counts(thread_programs, collapse_local=collapse_local)
    active = [t for t in tids if init_counts[t] > 0]
    if not active:
        return [{
            "targetTg": int(target_tg),
            "witnessLine": int(witness_line),
            "choices": [],
            "preemptions": 0,
            **({"phases": []} if include_phases else {}),
        }]

    results: list[dict] = []

    def dfs(
        rem: dict[int, int],
        current: int | None,
        preemptions: int,
        choices: list[list],
        phases: list[str],
    ) -> None:
        if len(results) >= max_schedules:
            return
        runnable = [t for t in tids if rem[t] > 0]
        if not runnable:
            rec: dict = {
                "targetTg": int(target_tg),
                "witnessLine": int(witness_line),
                "choices": [list(c) for c in choices],
                "preemptions": preemptions,
            }
            if include_phases:
                rec["phases"] = list(phases)
            results.append(rec)
            return

        if current is None or rem[current] == 0:
            # Initial pick or voluntary handoff after completion: 0 preemption cost.
            for nxt in runnable:
                rem[nxt] -= 1
                choices.append(["run", nxt])
                phases.append(B_PHASE1)
                dfs(rem, nxt, preemptions, choices, phases)
                phases.pop()
                choices.pop()
                rem[nxt] += 1
                if len(results) >= max_schedules:
                    return
            return

        # B_PHASE1: continue current thread without consuming preemption budget.
        rem[current] -= 1
        choices.append(["run", current])
        phases.append(B_PHASE1)
        dfs(rem, current, preemptions, choices, phases)
        phases.pop()
        choices.pop()
        rem[current] += 1
        if len(results) >= max_schedules:
            return

        # B_PHASE2: preempt current thread to another runnable thread, consuming 1 preemption.
        if preemptions < max_preemptions:
            for nxt in runnable:
                if nxt == current:
                    continue
                rem[nxt] -= 1
                choices.append(["run", nxt])
                phases.append(B_PHASE2)
                dfs(rem, nxt, preemptions + 1, choices, phases)
                phases.pop()
                choices.pop()
                rem[nxt] += 1
                if len(results) >= max_schedules:
                    return

    dfs(dict(init_counts), None, 0, [], [])
    return results


# --------------------------------------------------------------------------- Stateright-style RewritePlan symmetry

DEFAULT_TID_FIELDS: frozenset[str] = frozenset({
    "owner",
    "writer",
    "last_writer",
    "reader",
    "last_reader",
    "thread",
    "tid",
    "current_thread",
})


@dataclass(frozen=True)
class RewritePlan:
    """Bijective thread-ID renaming plan (Stateright `RewritePlan`-style symmetry reduction)."""

    mapping: dict[int, int]

    def __post_init__(self) -> None:
        vals = list(self.mapping.values())
        if len(set(vals)) != len(vals):
            raise ValueError(f"RewritePlan mapping must be bijective, got {self.mapping!r}")

    @property
    def inverse(self) -> dict[int, int]:
        return {v: k for k, v in self.mapping.items()}

    @classmethod
    def from_order(cls, ordered_tids: Sequence[int]) -> RewritePlan:
        return cls({int(tid): idx for idx, tid in enumerate(ordered_tids)})

    @classmethod
    def from_choices(cls, choices: Sequence[object]) -> RewritePlan:
        """Build a canonical first-appearance renaming from a `ReplayPrefix` choice sequence."""
        mapping: dict[int, int] = {}
        nxt = 0
        for c in choices:
            if isinstance(c, (list, tuple)) and len(c) >= 2 and str(c[0]) == "run":
                tid = int(c[1])
                if tid not in mapping:
                    mapping[tid] = nxt
                    nxt += 1
        return cls(mapping)

    def rewrite_tid(self, tid: int) -> int:
        return self.mapping.get(int(tid), int(tid))

    def rewrite_choices(self, choices: Sequence[object]) -> tuple[tuple, ...]:
        out: list[tuple] = []
        for c in choices:
            if isinstance(c, (list, tuple)) and len(c) >= 2:
                tag = str(c[0])
                val = int(c[1])
                if tag == "run":
                    out.append(("run", self.rewrite_tid(val)))
                else:
                    out.append((tag, val))
            else:
                out.append((str(c),))
        return tuple(out)

    def rewrite_value(self, value: object, *, tid_fields: frozenset[str] = DEFAULT_TID_FIELDS) -> object:
        """Recursively encode `value` into a hashable, orderable structure with tid fields rewritten."""
        if value is None or isinstance(value, (bool, int, float, str, bytes)):
            return value
        if isinstance(value, Mapping):
            items = []
            for k in sorted(value, key=str):
                v = value[k]
                if str(k) in tid_fields and isinstance(v, int) and not isinstance(v, bool):
                    items.append((str(k), self.rewrite_tid(v)))
                else:
                    items.append((str(k), self.rewrite_value(v, tid_fields=tid_fields)))
            return tuple(items)
        if isinstance(value, (list, tuple)):
            return tuple(self.rewrite_value(x, tid_fields=tid_fields) for x in value)
        if isinstance(value, (set, frozenset)):
            encoded = [self.rewrite_value(x, tid_fields=tid_fields) for x in value]
            return tuple(sorted(encoded, key=repr))
        return repr(value)


def _apply_plan_to_state(
    state: object,
    plan: RewritePlan,
    *,
    tid_fields: frozenset[str],
) -> tuple:
    if isinstance(state, Mapping) and "threads" in state:
        raw_threads = state["threads"]
        if isinstance(raw_threads, Mapping):
            th_items = sorted(
                (plan.rewrite_tid(int(tid)), plan.rewrite_value(st, tid_fields=tid_fields))
                for tid, st in raw_threads.items()
            )
        else:
            th_items = sorted(
                (plan.rewrite_tid(idx), plan.rewrite_value(st, tid_fields=tid_fields))
                for idx, st in enumerate(raw_threads)
            )
        rest = {k: v for k, v in state.items() if k not in ("threads", "choices")}
        choices_enc = (
            plan.rewrite_choices(state["choices"])
            if "choices" in state and isinstance(state["choices"], (list, tuple))
            else None
        )
        return (
            tuple(th_items),
            plan.rewrite_value(rest, tid_fields=tid_fields),
            choices_enc,
        )
    if isinstance(state, Mapping) and "choices" in state:
        rest = {k: v for k, v in state.items() if k != "choices"}
        return (
            plan.rewrite_choices(state["choices"]),
            plan.rewrite_value(rest, tid_fields=tid_fields),
        )
    if isinstance(state, Mapping) and state and all(isinstance(k, int) for k in state):
        return tuple(
            sorted(
                (plan.rewrite_tid(int(tid)), plan.rewrite_value(st, tid_fields=tid_fields))
                for tid, st in state.items()
            )
        )
    if isinstance(state, (list, tuple)):
        return plan.rewrite_choices(state)
    return (plan.rewrite_value(state, tid_fields=tid_fields),)


def _extract_tids(state: object) -> list[int]:
    if isinstance(state, Mapping):
        if "threads" in state:
            raw = state["threads"]
            if isinstance(raw, Mapping):
                return sorted(int(k) for k in raw)
            if isinstance(raw, (list, tuple)):
                return list(range(len(raw)))
        if "choices" in state and isinstance(state["choices"], (list, tuple)):
            seen: list[int] = []
            for c in state["choices"]:
                if isinstance(c, (list, tuple)) and len(c) >= 2 and str(c[0]) == "run":
                    tid = int(c[1])
                    if tid not in seen:
                        seen.append(tid)
            return seen
        if state and all(isinstance(k, int) for k in state):
            return sorted(int(k) for k in state)
    if isinstance(state, (list, tuple)):
        seen = []
        for c in state:
            if isinstance(c, (list, tuple)) and len(c) >= 2 and str(c[0]) == "run":
                tid = int(c[1])
                if tid not in seen:
                    seen.append(tid)
        return seen
    return []


def canonical_thread_key(
    state: object,
    *,
    tid_fields: frozenset[str] = DEFAULT_TID_FIELDS,
    symmetry_groups: Sequence[Sequence[int]] | None = None,
    exact_limit: int = 6,
) -> tuple:
    """Compute a symmetry-canonical hashable key invariant under thread-ID permutations.

    Uses Stateright-style `RewritePlan` renamings. For small symmetry groups (`<= exact_limit`
    threads), selects the exact lexicographically minimal encoding across all group permutations;
    for larger thread counts, uses deterministic signature-sorted / first-appearance canonicalization.
    """
    # Fast path for pure choice lists or ReplayPrefix dicts without per-thread state maps.
    if isinstance(state, (list, tuple)) or (
        isinstance(state, Mapping) and "choices" in state and "threads" not in state
    ):
        choices = state["choices"] if isinstance(state, Mapping) else state
        if symmetry_groups is None:
            plan = RewritePlan.from_choices(choices)
            return _apply_plan_to_state(state, plan, tid_fields=tid_fields)

    tids = _extract_tids(state)
    if not tids:
        return _apply_plan_to_state(state, RewritePlan({}), tid_fields=tid_fields)

    groups: list[list[int]]
    if symmetry_groups is not None:
        groups = [sorted(int(t) for t in g) for g in symmetry_groups if g]
        covered = {t for g in groups for t in g}
        for t in tids:
            if t not in covered:
                groups.append([t])
    else:
        groups = [sorted(tids)]

    can_exact = all(len(g) <= exact_limit for g in groups) and len(groups) <= 3
    if can_exact:
        best: tuple | None = None
        best_repr: str | None = None
        group_perms = [list(itertools.permutations(g)) for g in groups]
        for combo in itertools.product(*group_perms):
            mapping: dict[int, int] = {}
            for orig_group, perm in zip(groups, combo):
                for orig_tid, target_tid in zip(orig_group, perm):
                    mapping[orig_tid] = target_tid
            cand = _apply_plan_to_state(state, RewritePlan(mapping), tid_fields=tid_fields)
            cand_repr = repr(cand)
            if best_repr is None or cand_repr < best_repr:
                best = cand
                best_repr = cand_repr
        assert best is not None
        return best

    # Deterministic O(N log N) fallback for larger thread counts: sort thread IDs inside each
    # symmetry group by their local state signature (independent of tid).
    id_plan = RewritePlan({})
    mapping = {}
    for g in groups:
        if isinstance(state, Mapping) and "threads" in state and isinstance(state["threads"], Mapping):
            ordered = sorted(g, key=lambda t: repr(id_plan.rewrite_value(state["threads"].get(t), tid_fields=frozenset())))
        elif isinstance(state, Mapping) and all(isinstance(k, int) for k in state):
            ordered = sorted(g, key=lambda t: repr(id_plan.rewrite_value(state.get(t), tid_fields=frozenset())))
        else:
            ordered = list(g)
        for orig_tid, canon_tid in zip(ordered, sorted(g)):
            mapping[orig_tid] = canon_tid
    return _apply_plan_to_state(state, RewritePlan(mapping), tid_fields=tid_fields)


def dedup_symmetric_states(
    items: Sequence[object],
    *,
    state_fn: Callable[[object], object] | None = None,
    tid_fields: frozenset[str] = DEFAULT_TID_FIELDS,
    symmetry_groups: Sequence[Sequence[int]] | None = None,
) -> list:
    """Deduplicate states or `(state, replay_prefix)` items under thread-ID permutation symmetry.

    Preserves the FIRST encountered representative and its ORIGINAL un-canonicalized
    `ReplayPrefix` action trace verbatim so Lean replay checks the exact concrete thread IDs.
    """
    seen: set[tuple] = set()
    kept: list = []
    for item in items:
        if state_fn is not None:
            st = state_fn(item)
        elif (
            isinstance(item, tuple)
            and len(item) == 2
            and isinstance(item[1], Mapping)
            and "choices" in item[1]
        ):
            st = item[0]
        else:
            st = item
        key = canonical_thread_key(st, tid_fields=tid_fields, symmetry_groups=symmetry_groups)
        if key not in seen:
            seen.add(key)
            kept.append(item)
    return kept
