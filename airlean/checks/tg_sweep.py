"""Stage-B legal threadgroup-size sweep for barrier, race, and partial-SIMD witnesses.

Sweeps legal threadgroup sizes (`{1, 7, 16, 32, 64, 256, 1024}` capped by
`max_total_threads_per_threadgroup`) against Lean's Stage-B evaluator (`airlean.lean.stageb`)
to uncover bugs that only manifest at partial-SIMD (`1`, `7`, `16`), single-SIMD (`32`), or
multi-SIMD (`64`, `256`, `1024`) threadgroup geometries.
"""
from __future__ import annotations

import copy
import math
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from airlean.dispatch import CONFIRMED, DEFINITE, Dispatch, Finding
from airlean.errors import UsageError

DEFAULT_TG_SIZES: tuple[int, ...] = (1, 7, 16, 32, 64, 256, 1024)
APPLE_SIMD_WIDTH: int = 32


@dataclass
class TgSweepPoint:
    """Result of running Stage B at a single legal threadgroup size."""

    threadgroup: tuple[int, int, int]
    grid: tuple[int, int, int]
    partial_simd: bool
    findings: list[Finding] = field(default_factory=list)
    not_analysed: str | None = None


@dataclass
class TgSweepResult:
    """Aggregated result of sweeping legal threadgroup sizes for one kernel launch."""

    kernel: str
    max_total_threads_per_threadgroup: int
    points: list[TgSweepPoint] = field(default_factory=list)

    @property
    def all_findings(self) -> list[Finding]:
        out: list[Finding] = []
        for pt in self.points:
            out.extend(pt.findings)
        return out

    @property
    def definite_findings(self) -> list[Finding]:
        return [f for f in self.all_findings if f.tier in (CONFIRMED, DEFINITE)]

    @property
    def triggered_sizes(self) -> list[tuple[int, int, int]]:
        return [pt.threadgroup for pt in self.points if pt.findings]

    @property
    def partial_simd_only_findings(self) -> list[Finding]:
        """Findings observed only at partial-SIMD threadgroup sizes (`prod(tpt) < 32`)."""
        full_kinds = {
            (f.kind, f.line)
            for pt in self.points
            if not pt.partial_simd
            for f in pt.findings
        }
        return [
            f
            for pt in self.points
            if pt.partial_simd
            for f in pt.findings
            if (f.kind, f.line) not in full_kinds
        ]


def legal_tg_sizes(
    max_total_threads_per_threadgroup: int = 1024,
    *,
    candidates: Sequence[int] = DEFAULT_TG_SIZES,
) -> list[tuple[int, int, int]]:
    """Return sorted legal 1D threadgroup tuples `(t, 1, 1)` capped by device/pipeline limit."""
    if max_total_threads_per_threadgroup < 1:
        raise UsageError(
            f"max_total_threads_per_threadgroup must be >= 1, got {max_total_threads_per_threadgroup}"
        )
    valid = sorted({int(c) for c in candidates if 1 <= int(c) <= max_total_threads_per_threadgroup})
    if not valid:
        valid = [min(1, max_total_threads_per_threadgroup)]
    return [(t, 1, 1) for t in valid]


def _total_threads_1d(d: Dispatch) -> int:
    gx, gy, gz = d.grid
    tx, ty, tz = d.threads_per_threadgroup
    if d.dispatch_kind == "threadgroups":
        return max(1, gx * tx * gy * ty * gz * tz)
    return max(1, gx * gy * gz)


def clone_dispatch_for_tg(base: Dispatch, tg: tuple[int, int, int]) -> Dispatch:
    """Clone `base` with threadgroup geometry `tg`, preserving total thread coverage."""
    d = copy.copy(base)
    d.threads_per_threadgroup = tg
    if d.dispatch_kind == "threadgroups":
        total = _total_threads_1d(base)
        tx = max(1, tg[0])
        d.grid = (max(1, math.ceil(total / tx)), 1, 1)
    return d


def build_tg_sweep_dispatches(
    base_dispatch: Dispatch,
    *,
    max_total_threads_per_threadgroup: int = 1024,
    candidates: Sequence[int] = DEFAULT_TG_SIZES,
) -> list[tuple[tuple[int, int, int], Dispatch]]:
    """Construct `(threadgroup, Dispatch)` pairs across all legal threadgroup sizes."""
    return [
        (tg, clone_dispatch_for_tg(base_dispatch, tg))
        for tg in legal_tg_sizes(max_total_threads_per_threadgroup, candidates=candidates)
    ]


def _default_stageb_runner(dispatch: Dispatch, ll_path: Path, **kwargs: Any) -> list[Finding]:
    from airlean.lean import stageb

    res = stageb.run_dispatch(dispatch, ll_path, **kwargs)
    if isinstance(res, tuple):
        return list(res[0])
    return list(res)


def run_tg_sweep(
    base_dispatch: Dispatch,
    ll_path: str | Path,
    *,
    max_total_threads_per_threadgroup: int = 1024,
    candidates: Sequence[int] = DEFAULT_TG_SIZES,
    runner: Callable[..., Sequence[Finding]] | None = None,
    stop_on_first_bug: bool = False,
    runner_kwargs: dict[str, Any] | None = None,
) -> TgSweepResult:
    """Run Stage B over every legal threadgroup size capped by `max_total_threads_per_threadgroup`."""
    ll = Path(ll_path)
    exec_fn = runner or _default_stageb_runner
    extra = dict(runner_kwargs or {})

    result = TgSweepResult(
        kernel=base_dispatch.kernel,
        max_total_threads_per_threadgroup=max_total_threads_per_threadgroup,
    )

    for tg, disp in build_tg_sweep_dispatches(
        base_dispatch,
        max_total_threads_per_threadgroup=max_total_threads_per_threadgroup,
        candidates=candidates,
    ):
        partial_simd = math.prod(tg) < APPLE_SIMD_WIDTH
        try:
            found = list(exec_fn(disp, ll, **extra))
            tagged: list[Finding] = []
            for f in found:
                f_copy = copy.copy(f)
                f_copy.details = {
                    **dict(f.details),
                    "tg_sweep_size": list(tg),
                    "tg_sweep_partial_simd": partial_simd,
                }
                tagged.append(f_copy)
            result.points.append(
                TgSweepPoint(
                    threadgroup=tg,
                    grid=disp.grid,
                    partial_simd=partial_simd,
                    findings=tagged,
                )
            )
            if stop_on_first_bug and any(f.tier in (CONFIRMED, DEFINITE) for f in tagged):
                break
        except Exception as exc:
            result.points.append(
                TgSweepPoint(
                    threadgroup=tg,
                    grid=disp.grid,
                    partial_simd=partial_simd,
                    not_analysed=f"{type(exc).__name__}: {exc}",
                )
            )
    return result
