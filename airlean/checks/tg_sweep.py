"""Stage-B legal threadgroup-size sweep for barrier, race, and partial-SIMD witnesses."""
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
    threadgroup: tuple[int, int, int]
    grid: tuple[int, int, int]
    partial_simd: bool
    findings: list[Finding] = field(default_factory=list)
    not_analysed: str | None = None


@dataclass
class TgSweepResult:
    kernel: str
    max_total_threads_per_threadgroup: int
    points: list[TgSweepPoint] = field(default_factory=list)

    @property
    def all_findings(self) -> list[Finding]:
        return [f for pt in self.points for f in pt.findings]

    @property
    def definite_findings(self) -> list[Finding]:
        return [f for f in self.all_findings if f.tier in (CONFIRMED, DEFINITE)]

    @property
    def triggered_sizes(self) -> list[tuple[int, int, int]]:
        return [pt.threadgroup for pt in self.points if pt.findings]

    @property
    def partial_simd_only_findings(self) -> list[Finding]:
        full_kinds = {(f.kind, f.line) for pt in self.points if not pt.partial_simd for f in pt.findings}
        return [f for pt in self.points if pt.partial_simd for f in pt.findings if (f.kind, f.line) not in full_kinds]


def legal_tg_sizes(
    max_total_threads_per_threadgroup: int = 1024, *, candidates: Sequence[int] = DEFAULT_TG_SIZES
) -> list[tuple[int, int, int]]:
    if max_total_threads_per_threadgroup < 1:
        raise UsageError(f"max_total_threads_per_threadgroup must be >= 1, got {max_total_threads_per_threadgroup}")
    valid = sorted({int(c) for c in candidates if 1 <= int(c) <= max_total_threads_per_threadgroup}) or [1]
    return [(t, 1, 1) for t in valid]


def _total_threads_1d(d: Dispatch) -> int:
    gx, gy, gz = d.grid
    tx, ty, tz = d.threads_per_threadgroup
    return max(1, gx * tx * gy * ty * gz * tz) if d.dispatch_kind == "threadgroups" else max(1, gx * gy * gz)


def clone_dispatch_for_tg(base: Dispatch, tg: tuple[int, int, int]) -> Dispatch:
    d = copy.copy(base)
    d.threads_per_threadgroup = tg
    if d.dispatch_kind == "threadgroups":
        d.grid = (max(1, math.ceil(_total_threads_1d(base) / max(1, tg[0]))), 1, 1)
    return d


def build_tg_sweep_dispatches(
    base_dispatch: Dispatch,
    *,
    max_total_threads_per_threadgroup: int = 1024,
    candidates: Sequence[int] = DEFAULT_TG_SIZES,
) -> list[tuple[tuple[int, int, int], Dispatch]]:
    return [
        (tg, clone_dispatch_for_tg(base_dispatch, tg))
        for tg in legal_tg_sizes(max_total_threads_per_threadgroup, candidates=candidates)
    ]


def _default_stageb_runner(dispatch: Dispatch, ll_path: Path, **kwargs: Any) -> list[Finding]:
    from airlean.lean import stageb

    res = stageb.run_dispatch(dispatch, ll_path, **kwargs)
    return list(res[0]) if isinstance(res, tuple) else list(res)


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
    ll, exec_fn, extra = Path(ll_path), runner or _default_stageb_runner, dict(runner_kwargs or {})
    result = TgSweepResult(base_dispatch.kernel, max_total_threads_per_threadgroup)
    for tg, disp in build_tg_sweep_dispatches(
        base_dispatch, max_total_threads_per_threadgroup=max_total_threads_per_threadgroup, candidates=candidates
    ):
        partial_simd = math.prod(tg) < APPLE_SIMD_WIDTH
        try:
            tagged = []
            for f in exec_fn(disp, ll, **extra):
                fc = copy.copy(f)
                fc.details = {**dict(f.details), "tg_sweep_size": list(tg), "tg_sweep_partial_simd": partial_simd}
                tagged.append(fc)
            result.points.append(TgSweepPoint(tg, disp.grid, partial_simd, findings=tagged))
            if stop_on_first_bug and any(f.tier in (CONFIRMED, DEFINITE) for f in tagged):
                break
        except Exception as exc:
            result.points.append(TgSweepPoint(tg, disp.grid, partial_simd, not_analysed=f"{type(exc).__name__}: {exc}"))
    return result
