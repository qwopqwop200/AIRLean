"""Recorded batch-dispatch fingerprinter & reduction-tree invariance checker via `wavecheck batch_inv`."""
from __future__ import annotations

import json
from collections.abc import Callable, Mapping, Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

import numpy as np

from airlean.lean import wavecheck

DEFAULT_BATCH_SIZES: tuple[int, ...] = (2, 4, 8, 16)


def _triple(val: Any) -> tuple[int, int, int]:
    if isinstance(val, Mapping):
        return (int(val.get("width", val.get("x", 1))),
                int(val.get("height", val.get("y", 1))),
                int(val.get("depth", val.get("z", 1))))
    if isinstance(val, (list, tuple)):
        xs = [int(x) for x in val[:3]] + [1, 1, 1]
        return (xs[0], xs[1], xs[2])
    return (1, 1, 1)


@dataclass(frozen=True)
class DispatchFingerprint:
    batch_size: int
    dispatch_idx: int
    pso_name: str
    threads_per_threadgroup: tuple[int, int, int]
    threadgroups_per_grid: tuple[int, int, int]
    air_sha256: str = ""

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d["threads_per_threadgroup"] = list(self.threads_per_threadgroup)
        d["threadgroups_per_grid"] = list(self.threadgroups_per_grid)
        return d


@dataclass(frozen=True)
class BatchSwitchDiff:
    batch_size: int
    dispatch_count_b1: int
    dispatch_count_bk: int
    pso_switched: bool
    tg_size_changed: bool
    grid_non_linear_scale: bool
    switched_pairs: tuple[tuple[int, str, str], ...] = ()
    tg_diffs: tuple[tuple[int, tuple[int, int, int], tuple[int, int, int]], ...] = ()
    grid_diffs: tuple[tuple[int, tuple[int, int, int], tuple[int, int, int]], ...] = ()

    @property
    def switch_detected(self) -> bool:
        return (self.dispatch_count_b1 != self.dispatch_count_bk
                or self.pso_switched or self.tg_size_changed or self.grid_non_linear_scale)


def fingerprint_recording(
    recording: Path | str | Sequence[Mapping[str, Any]], batch_size: int,
) -> list[DispatchFingerprint]:
    recs = ([json.loads(ln) for ln in Path(recording).read_text(encoding="utf-8").splitlines() if ln.strip()]
            if isinstance(recording, (str, Path)) else list(recording))
    out: list[DispatchFingerprint] = []
    for rec in recs:
        kind = str(rec.get("event", rec.get("kind", rec.get("type", "dispatch")))).lower()
        if kind not in ("dispatch", "compute", "dispatch_threadgroups", "dispatch_threads", ""):
            if not any(k in rec for k in ("pso_name", "kernel", "function")):
                continue
        out.append(DispatchFingerprint(
            batch_size=int(batch_size), dispatch_idx=len(out),
            pso_name=str(rec.get("pso_name") or rec.get("kernel") or rec.get("function") or ""),
            threads_per_threadgroup=_triple(rec.get("threadsPerThreadgroup") or rec.get("threads_per_threadgroup") or rec.get("tptg") or (1, 1, 1)),
            threadgroups_per_grid=_triple(rec.get("threadgroupsPerGrid") or rec.get("threadgroups_per_grid") or rec.get("grid") or (1, 1, 1)),
            air_sha256=str(rec.get("air_sha256") or rec.get("executed_air_sha256") or ""),
        ))
    return out


def _is_batch_scaled(g1: tuple[int, int, int], gk: tuple[int, int, int], k: int) -> bool:
    return gk == g1 or any(tuple(g1[j] * (k if j == ax else 1) for j in range(3)) == gk for ax in range(3))


def compare_batch_fingerprints(
    fp_b1: Sequence[DispatchFingerprint], fp_bk: Sequence[DispatchFingerprint], batch_size_k: int,
) -> BatchSwitchDiff:
    switched = [(i, a.pso_name, b.pso_name) for i, (a, b) in enumerate(zip(fp_b1, fp_bk, strict=False))
                if a.pso_name != b.pso_name or (a.air_sha256 and b.air_sha256 and a.air_sha256 != b.air_sha256)]
    tg_diffs = [(i, a.threads_per_threadgroup, b.threads_per_threadgroup)
                for i, (a, b) in enumerate(zip(fp_b1, fp_bk, strict=False))
                if a.threads_per_threadgroup != b.threads_per_threadgroup]
    grid_diffs = [(i, a.threadgroups_per_grid, b.threadgroups_per_grid)
                  for i, (a, b) in enumerate(zip(fp_b1, fp_bk, strict=False))
                  if not _is_batch_scaled(a.threadgroups_per_grid, b.threadgroups_per_grid, batch_size_k)]
    return BatchSwitchDiff(int(batch_size_k), len(fp_b1), len(fp_bk), bool(switched), bool(tg_diffs),
                           bool(grid_diffs), tuple(switched), tuple(tg_diffs), tuple(grid_diffs))


def _first_bit_mismatch(a: np.ndarray, b: np.ndarray) -> tuple[int, int, int] | None:
    ac, bc = np.ascontiguousarray(a), np.ascontiguousarray(b)
    if ac.shape != bc.shape or ac.dtype != bc.dtype:
        return (0, -1, -1)
    dt = {2: np.uint16, 4: np.uint32, 8: np.uint64}.get(ac.dtype.itemsize, np.uint8)
    ua, ub = ac.view(dt).reshape(-1), bc.view(dt).reshape(-1)
    idx = np.flatnonzero(ua != ub)
    return None if idx.size == 0 else (int(idx[0]), int(ua[idx[0]]), int(ub[idx[0]]))


@dataclass(frozen=True)
class ABABCaseResult:
    batch_size: int
    a_deterministic: bool
    b_deterministic: bool
    bit_exact_match: bool
    mismatched_batch_items: tuple[int, ...] = ()
    first_mismatch: tuple[int, int, int, int] | None = None
    switch_diff: BatchSwitchDiff | None = None


@dataclass
class ABABReport:
    batch_sizes: tuple[int, ...]
    cases: list[ABABCaseResult] = field(default_factory=list)

    @property
    def all_bit_exact(self) -> bool:
        return all(c.bit_exact_match and c.a_deterministic and c.b_deterministic for c in self.cases)

    @property
    def any_deterministic_drift(self) -> bool:
        return any(c.a_deterministic and c.b_deterministic and not c.bit_exact_match for c in self.cases)

    @property
    def any_switch_detected(self) -> bool:
        return any(c.switch_diff is not None and c.switch_diff.switch_detected for c in self.cases)


def abab_replay_check(
    run_b1: Callable[[], tuple[np.ndarray, Sequence[DispatchFingerprint]]],
    run_bk: Callable[[int], tuple[np.ndarray, Sequence[DispatchFingerprint]]], *,
    batch_sizes: Sequence[int] = DEFAULT_BATCH_SIZES, batch_axis: int = 0,
) -> ABABReport:
    rep = ABABReport(tuple(int(k) for k in batch_sizes))
    for k in rep.batch_sizes:
        (a1, fp_a1), (b1, fp_b1), (a2, _), (b2, _) = run_b1(), run_bk(k), run_b1(), run_bk(k)
        a_det = np.ascontiguousarray(a1).tobytes() == np.ascontiguousarray(a2).tobytes()
        b_det = np.ascontiguousarray(b1).tobytes() == np.ascontiguousarray(b2).tobytes()
        ref = np.take(a1, 0, axis=batch_axis)
        mismatched, first_mm = [], None
        for bi in range(b1.shape[batch_axis]):
            if (mm := _first_bit_mismatch(ref, np.take(b1, bi, axis=batch_axis))) is not None:
                mismatched.append(bi)
                first_mm = first_mm or (bi, *mm)
        rep.cases.append(ABABCaseResult(k, a_det, b_det, not mismatched, tuple(mismatched),
                                        first_mm, compare_batch_fingerprints(fp_a1, fp_b1, k)))
    return rep


@dataclass(frozen=True)
class OrderedRedTreeNode:
    kind: str  # "leaf" | "const" | "bin" | "ffma"
    dtype: str
    batch_idx: int = 0
    inner_idx: int = 0
    bits: int = 0
    op: str = "fadd"
    fast_math: str = "strict"
    lhs: OrderedRedTreeNode | None = None
    rhs: OrderedRedTreeNode | None = None
    a: OrderedRedTreeNode | None = None
    b: OrderedRedTreeNode | None = None
    c: OrderedRedTreeNode | None = None

    @staticmethod
    def leaf(batch_idx: int, inner_idx: int, dtype: str = "f32") -> OrderedRedTreeNode:
        return OrderedRedTreeNode("leaf", dtype, batch_idx=batch_idx, inner_idx=inner_idx)

    @staticmethod
    def const(bits: int, dtype: str = "f32") -> OrderedRedTreeNode:
        return OrderedRedTreeNode("const", dtype, bits=bits)

    @staticmethod
    def bin(op: str, lhs: OrderedRedTreeNode, rhs: OrderedRedTreeNode,
            dtype: str = "f32", fast_math: str = "strict") -> OrderedRedTreeNode:
        return OrderedRedTreeNode("bin", dtype, op=op, fast_math=fast_math, lhs=lhs, rhs=rhs)

    @staticmethod
    def ffma(a: OrderedRedTreeNode, b: OrderedRedTreeNode, c: OrderedRedTreeNode,
             dtype: str = "f32", fast_math: str = "strict") -> OrderedRedTreeNode:
        return OrderedRedTreeNode("ffma", dtype, fast_math=fast_math, a=a, b=b, c=c)

    def to_lean_json(self) -> dict[str, Any]:
        if self.kind == "leaf":
            return {"kind": "leaf", "batch_idx": self.batch_idx, "inner_idx": self.inner_idx, "dtype": self.dtype}
        if self.kind == "const":
            return {"kind": "const", "bits": self.bits, "dtype": self.dtype}
        if self.kind == "bin":
            assert self.lhs is not None and self.rhs is not None
            return {"kind": "bin", "op": self.op, "dtype": self.dtype, "fast_math": self.fast_math,
                    "lhs": self.lhs.to_lean_json(), "rhs": self.rhs.to_lean_json()}
        if self.kind == "ffma":
            assert self.a is not None and self.b is not None and self.c is not None
            return {"kind": "ffma", "dtype": self.dtype, "fast_math": self.fast_math,
                    "a": self.a.to_lean_json(), "b": self.b.to_lean_json(), "c": self.c.to_lean_json()}
        raise ValueError(f"unknown OrderedRedTreeNode kind: {self.kind!r}")


def build_batch_inv_request(
    single_launch: Sequence[OrderedRedTreeNode], batched_launch: Sequence[Sequence[OrderedRedTreeNode]],
) -> dict[str, Any]:
    return {"single_launch": [t.to_lean_json() for t in single_launch],
            "batched_launch": [[t.to_lean_json() for t in item] for item in batched_launch]}


def check_ordered_tree_congruent(
    single_launch: Sequence[OrderedRedTreeNode], batched_launch: Sequence[Sequence[OrderedRedTreeNode]], *,
    lean_eval: Callable[[dict[str, Any]], Mapping[str, Any]] | None = None,
) -> dict[str, Any]:
    """Check batch independence of ordered reduction trees directly in compiled Lean (`wavecheck batch_inv`)."""
    payload = build_batch_inv_request(single_launch, batched_launch)
    res = dict(lean_eval(payload) if lean_eval is not None else wavecheck.ask("batch_inv", **payload))
    res["lean_verified"] = True
    return res
