"""Recorded batch-dispatch switch fingerprinter & ordered reduction-tree invariance helper.

Compares `B=1` vs `B in {2, 4, 8, 16}` recorded Metal dispatches (PSO names,
`threadsPerThreadgroup`, `threadgroupsPerGrid`) and runs deterministic A/B/A/B replay checks
to catch batch-size-dependent kernel switches (e.g., GEMV -> GEMM, vector -> full attention)
that break bit-for-bit batch invariance.

Architecture note ("Python searches, Lean decides"):
* Python fingerprints recordings, executes A/B/A/B replays, and builds JSON requests for
  `AIRLean.Prove.BatchInv` (`OrderedRedTree` / `checkBatchIndependent`).
* Only Lean `AIRLean.Prove.BatchInv` confirms bit-exact batch invariance; Python-side
  helpers emit search/evidence metadata and never claim a Lean-confirmed verdict on their own.
"""
from __future__ import annotations

import json
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import numpy as np

DEFAULT_BATCH_SIZES: tuple[int, ...] = (2, 4, 8, 16)


def _triple(val: Any) -> tuple[int, int, int]:
    """Normalize a Metal MTLSize-like dict/sequence to an `(x, y, z)` integer triple."""
    if isinstance(val, Mapping):
        return (int(val.get("width", val.get("x", 1))),
                int(val.get("height", val.get("y", 1))),
                int(val.get("depth", val.get("z", 1))))
    if isinstance(val, (list, tuple)) and len(val) >= 3:
        return (int(val[0]), int(val[1]), int(val[2]))
    if isinstance(val, (list, tuple)) and len(val) == 2:
        return (int(val[0]), int(val[1]), 1)
    if isinstance(val, (list, tuple)) and len(val) == 1:
        return (int(val[0]), 1, 1)
    return (1, 1, 1)


@dataclass(frozen=True)
class DispatchFingerprint:
    """Compact fingerprint of one recorded Metal compute dispatch."""

    batch_size: int
    dispatch_idx: int
    pso_name: str
    threads_per_threadgroup: tuple[int, int, int]
    threadgroups_per_grid: tuple[int, int, int]
    air_sha256: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "batch_size": self.batch_size,
            "dispatch_idx": self.dispatch_idx,
            "pso_name": self.pso_name,
            "threads_per_threadgroup": list(self.threads_per_threadgroup),
            "threadgroups_per_grid": list(self.threadgroups_per_grid),
            "air_sha256": self.air_sha256,
        }


@dataclass(frozen=True)
class BatchSwitchDiff:
    """Comparison between `B=1` and `B=k` dispatch fingerprints."""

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
        return (
            self.dispatch_count_b1 != self.dispatch_count_bk
            or self.pso_switched
            or self.tg_size_changed
            or self.grid_non_linear_scale
        )


def _iter_records(recording: Path | str | Sequence[Mapping[str, Any]]) -> list[Mapping[str, Any]]:
    if isinstance(recording, (str, Path)):
        records: list[Mapping[str, Any]] = []
        with Path(recording).open("r", encoding="utf-8") as fh:
            for line in fh:
                s = line.strip()
                if not s:
                    continue
                obj = json.loads(s)
                if isinstance(obj, Mapping):
                    records.append(obj)
        return records
    return list(recording)


def fingerprint_recording(
    recording: Path | str | Sequence[Mapping[str, Any]],
    batch_size: int,
) -> list[DispatchFingerprint]:
    """Extract ordered compute-dispatch fingerprints from a recording JSONL or record list."""
    out: list[DispatchFingerprint] = []
    idx = 0
    for rec in _iter_records(recording):
        kind = str(rec.get("event", rec.get("kind", rec.get("type", "dispatch")))).lower()
        if kind not in ("dispatch", "compute", "dispatch_threadgroups", "dispatch_threads", ""):
            if "pso_name" not in rec and "kernel" not in rec and "function" not in rec:
                continue
        pso = str(rec.get("pso_name") or rec.get("kernel") or rec.get("function") or "")
        tptg = _triple(
            rec.get("threadsPerThreadgroup")
            or rec.get("threads_per_threadgroup")
            or rec.get("tptg")
            or (1, 1, 1)
        )
        tpg = _triple(
            rec.get("threadgroupsPerGrid")
            or rec.get("threadgroups_per_grid")
            or rec.get("grid")
            or (1, 1, 1)
        )
        air_sha = str(rec.get("air_sha256") or rec.get("executed_air_sha256") or "")
        out.append(
            DispatchFingerprint(
                batch_size=int(batch_size),
                dispatch_idx=idx,
                pso_name=pso,
                threads_per_threadgroup=tptg,
                threadgroups_per_grid=tpg,
                air_sha256=air_sha,
            )
        )
        idx += 1
    return out


def _is_batch_scaled_grid(
    g1: tuple[int, int, int],
    gk: tuple[int, int, int],
    k: int,
) -> bool:
    """True when `gk` equals `g1` or scales exactly one axis by `k` (pure batch tiling)."""
    if gk == g1:
        return True
    for ax in range(3):
        expected = list(g1)
        expected[ax] = g1[ax] * k
        if tuple(expected) == gk:
            return True
    return False


def compare_batch_fingerprints(
    fp_b1: Sequence[DispatchFingerprint],
    fp_bk: Sequence[DispatchFingerprint],
    batch_size_k: int,
) -> BatchSwitchDiff:
    """Detect PSO switches, threadgroup-shape changes, or non-linear grid changes from `B=1` to `B=k`."""
    switched: list[tuple[int, str, str]] = []
    tg_diffs: list[tuple[int, tuple[int, int, int], tuple[int, int, int]]] = []
    grid_diffs: list[tuple[int, tuple[int, int, int], tuple[int, int, int]]] = []

    for i, (a, b) in enumerate(zip(fp_b1, fp_bk, strict=False)):
        if a.pso_name != b.pso_name or (a.air_sha256 and b.air_sha256 and a.air_sha256 != b.air_sha256):
            switched.append((i, a.pso_name, b.pso_name))
        if a.threads_per_threadgroup != b.threads_per_threadgroup:
            tg_diffs.append((i, a.threads_per_threadgroup, b.threads_per_threadgroup))
        if not _is_batch_scaled_grid(a.threadgroups_per_grid, b.threadgroups_per_grid, batch_size_k):
            grid_diffs.append((i, a.threadgroups_per_grid, b.threadgroups_per_grid))

    return BatchSwitchDiff(
        batch_size=int(batch_size_k),
        dispatch_count_b1=len(fp_b1),
        dispatch_count_bk=len(fp_bk),
        pso_switched=bool(switched),
        tg_size_changed=bool(tg_diffs),
        grid_non_linear_scale=bool(grid_diffs),
        switched_pairs=tuple(switched),
        tg_diffs=tuple(tg_diffs),
        grid_diffs=tuple(grid_diffs),
    )


def _raw_bytes(arr: np.ndarray) -> bytes:
    return np.ascontiguousarray(arr).tobytes()


def _first_bit_mismatch(a: np.ndarray, b: np.ndarray) -> tuple[int, int, int] | None:
    """Return `(flat_index, bits_a, bits_b)` for the first bit-differing element, or None."""
    ac = np.ascontiguousarray(a)
    bc = np.ascontiguousarray(b)
    if ac.shape != bc.shape or ac.dtype != bc.dtype:
        return (0, -1, -1)
    item = ac.dtype.itemsize
    if item == 4:
        ua = ac.view(np.uint32).reshape(-1)
        ub = bc.view(np.uint32).reshape(-1)
    elif item == 2:
        ua = ac.view(np.uint16).reshape(-1)
        ub = bc.view(np.uint16).reshape(-1)
    elif item == 8:
        ua = ac.view(np.uint64).reshape(-1)
        ub = bc.view(np.uint64).reshape(-1)
    else:
        ua = ac.view(np.uint8).reshape(-1)
        ub = bc.view(np.uint8).reshape(-1)
    diff_idx = np.flatnonzero(ua != ub)
    if diff_idx.size == 0:
        return None
    i = int(diff_idx[0])
    return (i, int(ua[i]), int(ub[i]))


@dataclass(frozen=True)
class ABABCaseResult:
    """Result of one A/B/A/B replay pair (`B=1` vs `B=k`)."""

    batch_size: int
    a_deterministic: bool
    b_deterministic: bool
    bit_exact_match: bool
    mismatched_batch_items: tuple[int, ...] = ()
    first_mismatch: tuple[int, int, int, int] | None = None  # (batch_item, flat_idx, bits_a, bits_b)
    switch_diff: BatchSwitchDiff | None = None


@dataclass
class ABABReport:
    """Aggregate report across `B in {2, 4, 8, 16}` A/B/A/B replay checks."""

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
    run_bk: Callable[[int], tuple[np.ndarray, Sequence[DispatchFingerprint]]],
    *,
    batch_sizes: Sequence[int] = DEFAULT_BATCH_SIZES,
    batch_axis: int = 0,
) -> ABABReport:
    """Run A/B/A/B replay (`B=1`, `B=k`, `B=1`, `B=k`) for every `k` in `batch_sizes`.

    `run_b1()` returns `(output_array, fingerprints)` where `output_array` has batch size 1 along
    `batch_axis`. `run_bk(k)` returns `(output_array, fingerprints)` with batch size `k` along
    `batch_axis` (every batch item carrying the same logical input as `B=1`, or with slice `0`
    matching `B=1` when checking batch index 0).
    """
    rep = ABABReport(batch_sizes=tuple(int(k) for k in batch_sizes))
    for k in rep.batch_sizes:
        a1, fp_a1 = run_b1()
        b1, fp_b1 = run_bk(k)
        a2, _ = run_b1()
        b2, _ = run_bk(k)

        a_det = _raw_bytes(a1) == _raw_bytes(a2)
        b_det = _raw_bytes(b1) == _raw_bytes(b2)
        sw = compare_batch_fingerprints(fp_a1, fp_b1, k)

        ref_item = np.take(a1, 0, axis=batch_axis)
        mismatched_items: list[int] = []
        first_mm: tuple[int, int, int, int] | None = None
        b_dim = b1.shape[batch_axis]
        for bi in range(b_dim):
            item = np.take(b1, bi, axis=batch_axis)
            mm = _first_bit_mismatch(ref_item, item)
            if mm is not None:
                mismatched_items.append(bi)
                if first_mm is None:
                    first_mm = (bi, mm[0], mm[1], mm[2])

        rep.cases.append(
            ABABCaseResult(
                batch_size=k,
                a_deterministic=a_det,
                b_deterministic=b_det,
                bit_exact_match=len(mismatched_items) == 0,
                mismatched_batch_items=tuple(mismatched_items),
                first_mismatch=first_mm,
                switch_diff=sw,
            )
        )
    return rep


# ---------------------------------------------------------------------------
# Lean `AIRLean.Prove.BatchInv` OrderedRedTree builder & request serializer
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class OrderedRedTreeNode:
    """Python mirror of `AIRLean.Prove.BatchInv.OrderedRedTree` for building Lean requests."""

    kind: str  # "leaf" | "const" | "bin" | "ffma"
    dtype: str  # "f16" | "bf16" | "f32"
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
        return OrderedRedTreeNode(kind="leaf", dtype=dtype, batch_idx=batch_idx, inner_idx=inner_idx)

    @staticmethod
    def const(bits: int, dtype: str = "f32") -> OrderedRedTreeNode:
        return OrderedRedTreeNode(kind="const", dtype=dtype, bits=bits)

    @staticmethod
    def bin(
        op: str,
        lhs: OrderedRedTreeNode,
        rhs: OrderedRedTreeNode,
        dtype: str = "f32",
        fast_math: str = "strict",
    ) -> OrderedRedTreeNode:
        return OrderedRedTreeNode(
            kind="bin", dtype=dtype, op=op, fast_math=fast_math, lhs=lhs, rhs=rhs
        )

    @staticmethod
    def ffma(
        a: OrderedRedTreeNode,
        b: OrderedRedTreeNode,
        c: OrderedRedTreeNode,
        dtype: str = "f32",
        fast_math: str = "strict",
    ) -> OrderedRedTreeNode:
        return OrderedRedTreeNode(
            kind="ffma", dtype=dtype, fast_math=fast_math, a=a, b=b, c=c
        )

    def to_lean_json(self) -> dict[str, Any]:
        if self.kind == "leaf":
            return {
                "kind": "leaf",
                "batch_idx": self.batch_idx,
                "inner_idx": self.inner_idx,
                "dtype": self.dtype,
            }
        if self.kind == "const":
            return {"kind": "const", "bits": self.bits, "dtype": self.dtype}
        if self.kind == "bin":
            assert self.lhs is not None and self.rhs is not None
            return {
                "kind": "bin",
                "op": self.op,
                "dtype": self.dtype,
                "fast_math": self.fast_math,
                "lhs": self.lhs.to_lean_json(),
                "rhs": self.rhs.to_lean_json(),
            }
        if self.kind == "ffma":
            assert self.a is not None and self.b is not None and self.c is not None
            return {
                "kind": "ffma",
                "dtype": self.dtype,
                "fast_math": self.fast_math,
                "a": self.a.to_lean_json(),
                "b": self.b.to_lean_json(),
                "c": self.c.to_lean_json(),
            }
        raise ValueError(f"unknown OrderedRedTreeNode kind: {self.kind!r}")


def build_batch_inv_request(
    single_launch: Sequence[OrderedRedTreeNode],
    batched_launch: Sequence[Sequence[OrderedRedTreeNode]],
) -> dict[str, Any]:
    """Serialize a `B=1` vs `B=k` reduction-tree pair for `AIRLean.Prove.BatchInv.checkBatchIndependentJson`."""
    return {
        "single_launch": [t.to_lean_json() for t in single_launch],
        "batched_launch": [[t.to_lean_json() for t in item] for item in batched_launch],
    }


def _congruent_for(b1: int, b2: int, t1: OrderedRedTreeNode, t2: OrderedRedTreeNode) -> bool:
    if t1.kind != t2.kind or t1.dtype != t2.dtype:
        return False
    if t1.kind == "leaf":
        return t1.batch_idx == b1 and t2.batch_idx == b2 and t1.inner_idx == t2.inner_idx
    if t1.kind == "const":
        return t1.bits == t2.bits
    if t1.kind == "bin":
        return (
            t1.op == t2.op
            and t1.fast_math == t2.fast_math
            and t1.lhs is not None
            and t2.lhs is not None
            and t1.rhs is not None
            and t2.rhs is not None
            and _congruent_for(b1, b2, t1.lhs, t2.lhs)
            and _congruent_for(b1, b2, t1.rhs, t2.rhs)
        )
    if t1.kind == "ffma":
        return (
            t1.fast_math == t2.fast_math
            and t1.a is not None
            and t2.a is not None
            and t1.b is not None
            and t2.b is not None
            and t1.c is not None
            and t2.c is not None
            and _congruent_for(b1, b2, t1.a, t2.a)
            and _congruent_for(b1, b2, t1.b, t2.b)
            and _congruent_for(b1, b2, t1.c, t2.c)
        )
    return False


def check_ordered_tree_congruent(
    single_launch: Sequence[OrderedRedTreeNode],
    batched_launch: Sequence[Sequence[OrderedRedTreeNode]],
    *,
    lean_eval: Callable[[dict[str, Any]], Mapping[str, Any]] | None = None,
) -> dict[str, Any]:
    """Check batch independence of ordered reduction trees via Lean `BatchInv` (or preflight search).

    When `lean_eval` is supplied (wired to `AIRLean.Prove.BatchInv.checkBatchIndependentJson`),
    its Lean-decided result is returned directly. Otherwise returns a preflight search result
    explicitly marked `lean_verified=False` (never a Lean-confirmed verdict).
    """
    payload = build_batch_inv_request(single_launch, batched_launch)
    if lean_eval is not None:
        res = dict(lean_eval(payload))
        res["lean_verified"] = True
        return res

    ok = bool(single_launch) and bool(batched_launch)
    if ok:
        for i, item in enumerate(batched_launch):
            if len(item) != len(single_launch):
                ok = False
                break
            if not all(_congruent_for(0, i, s, b) for s, b in zip(single_launch, item, strict=True)):
                ok = False
                break
    return {
        "ok": ok,
        "status": "preflight_congruent" if ok else "not_congruent",
        "outputs_per_item": len(single_launch),
        "batch_size": len(batched_launch),
        "lean_verified": False,
        "request": payload,
    }
