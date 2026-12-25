"""Always-on analyzer telemetry, RSS/solver attribution, and Lean-classified stop reasons."""
from __future__ import annotations

import functools
import gc
import resource
import sys
import time
from collections.abc import Iterator
from contextlib import contextmanager
from dataclasses import dataclass, field
from typing import Any

from airlean.lean import corecmd

CANONICAL_STOP_REASONS: tuple[str, ...] = (
    "ok", "time_limit", "step_limit", "move_limit", "trace_limit", "byte_limit", "oom",
    "unsupported_construct", "no_air", "apple_code", "tensor_ops", "buffer_too_large",
    "interpreter_error", "interrupted", "budget_exceeded", "filtered", "unchanged",
    "unverified_hardware", "solver_timeout", "solver_conflict_limit",
)
_CANONICAL_STOP_REASON_SET = frozenset(CANONICAL_STOP_REASONS)
RESOURCE_LIMIT_STOP_REASONS: frozenset[str] = frozenset({
    "time_limit", "step_limit", "move_limit", "trace_limit", "byte_limit", "oom",
    "budget_exceeded", "solver_timeout", "solver_conflict_limit",
})
CHECK_STAGES: tuple[str, ...] = ("stage_a", "stage_b", "stage_c", "stage_d", "inter_dispatch")
CHECK_STATUSES: tuple[str, ...] = ("passed", "failed", "incomplete", "not_run", "not_requested")
RESOURCE_KINDS: tuple[str, ...] = ("timeout", "oom", "limit")
_CHECK_PRECEDENCE = {"not_requested": 0, "not_run": 1, "passed": 2, "incomplete": 3, "failed": 4}


def peak_rss_bytes() -> int:
    raw = int(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    return 0 if raw <= 0 else (raw if sys.platform == "darwin" else raw * 1024)


def is_resource_limit_stop_reason(code: str) -> bool:
    return code in RESOURCE_LIMIT_STOP_REASONS


@functools.lru_cache(maxsize=512)
def _lean_classify_stop_reason(reason: str) -> str:
    rec = [{"stage": "_", "duration_ms": 0, "stop_reason": reason}]
    return next(iter(corecmd.ask("enginecmd", "telemetry_summary", records=rec)["summary"]["stop_reasons"]),
                "interpreter_error")


def classify_stop_reason(reason: str | None) -> str:
    """Map a legacy stop reason to a canonical code via Lean `StopReason.fromLegacy`."""
    if not reason or not (low := reason.strip().lower()):
        return "ok"
    return low if low in _CANONICAL_STOP_REASON_SET else _lean_classify_stop_reason(reason)


def _make_resource(kind: str, stage: str, stop_reason: str, detail: str) -> dict[str, str]:
    if kind not in RESOURCE_KINDS:
        raise ValueError(f"invalid resource kind {kind!r}; expected one of {RESOURCE_KINDS}")
    return {"kind": kind, "stage": str(stage), "stop_reason": classify_stop_reason(stop_reason), "detail": str(detail)}


def _validate_check(stage: str, status: str) -> None:
    if stage not in CHECK_STAGES:
        raise ValueError(f"invalid check stage {stage!r}; expected one of {CHECK_STAGES}")
    if status not in CHECK_STATUSES:
        raise ValueError(f"invalid check status {status!r}; expected one of {CHECK_STATUSES}")


@dataclass
class StageRecord:
    name: str
    duration_ms: float = 0.0
    start_rss_bytes: int = 0
    end_rss_bytes: int = 0
    peak_rss_bytes: int = 0
    calls: int = 0
    solver: dict[str, int | float] | None = None
    resource: dict[str, str] | None = None
    _owner: RunTelemetry | None = field(default=None, repr=False, compare=False)

    def record_solver(self, *, clauses: int | None = None, bitblast_ms: float | None = None,
                      sat_ms: float | None = None, lrat_ms: float | None = None) -> None:
        s = self.solver = self.solver or {"clauses": 0, "bitblast_ms": 0.0, "sat_ms": 0.0, "lrat_ms": 0.0}
        if clauses is not None:
            s["clauses"] = int(s["clauses"]) + int(clauses)
        for k, v in (("bitblast_ms", bitblast_ms), ("sat_ms", sat_ms), ("lrat_ms", lrat_ms)):
            if v is not None:
                s[k] = round(float(s[k]) + float(v), 3)

    def record_resource(self, kind: str, stop_reason: str, detail: str = "") -> dict[str, str]:
        if self._owner is not None:
            return self._owner.record_resource(kind, self.name, stop_reason, detail)
        self.resource = _make_resource(kind, self.name, stop_reason, detail)
        return dict(self.resource)

    def to_dict(self) -> dict[str, Any]:
        return {
            "duration_ms": round(self.duration_ms, 3), "start_rss_bytes": self.start_rss_bytes,
            "end_rss_bytes": self.end_rss_bytes, "peak_rss_bytes": self.peak_rss_bytes, "calls": self.calls,
            **({"solver": dict(self.solver)} if self.solver is not None else {}),
            **({"resource": dict(self.resource)} if self.resource is not None else {}),
        }


class RunTelemetry:
    def __init__(self, *, auto_gc: bool = True) -> None:
        self._t0, self.auto_gc, self.gc_collections, self.peak_rss = time.monotonic(), auto_gc, 0, peak_rss_bytes()
        self.stages: dict[str, StageRecord] = {}
        self.checks: dict[str, str] = {s: "not_run" for s in CHECK_STAGES}
        self.resources: list[dict[str, str]] = []

    @contextmanager
    def stage(self, name: str, *, gc_after: bool | None = None) -> Iterator[StageRecord]:
        start_rss = peak_rss_bytes()
        rec = self.stages.setdefault(name, StageRecord(name=name, start_rss_bytes=start_rss,
                                                       end_rss_bytes=start_rss, peak_rss_bytes=start_rss))
        rec._owner, t0 = self, time.monotonic()
        try:
            yield rec
        finally:
            end_rss = peak_rss_bytes()
            rec.duration_ms += (time.monotonic() - t0) * 1000.0
            rec.end_rss_bytes, rec.calls = end_rss, rec.calls + 1
            rec.peak_rss_bytes = max(rec.peak_rss_bytes, start_rss, end_rss)
            self.peak_rss = max(self.peak_rss, rec.peak_rss_bytes)
            if self.auto_gc if gc_after is None else gc_after:
                self.maybe_gc()

    def maybe_gc(self) -> int:
        collected = gc.collect()
        self.gc_collections += 1
        self.peak_rss = max(self.peak_rss, peak_rss_bytes())
        return collected

    def set_check(self, stage: str, status: str) -> None:
        _validate_check(stage, status)
        self.checks[stage] = status

    def update_check(self, stage: str, status: str) -> None:
        _validate_check(stage, status)
        if _CHECK_PRECEDENCE[status] >= _CHECK_PRECEDENCE[self.checks.get(stage, "not_run")]:
            self.checks[stage] = status

    def record_resource(self, kind: str, stage: str, stop_reason: str, detail: str = "") -> dict[str, str]:
        entry = _make_resource(kind, stage, stop_reason, detail)
        self.resources.append(entry)
        if (rec := self.stages.get(stage)) is not None:
            rec.resource = entry
        return dict(entry)

    def to_dict(self) -> dict[str, Any]:
        return {
            "stages": {n: r.to_dict() for n, r in self.stages.items()},
            "total_ms": round((time.monotonic() - self._t0) * 1000.0, 3),
            "peak_rss_bytes": max(self.peak_rss, peak_rss_bytes()),
            "checks": dict(self.checks), "resources": [dict(r) for r in self.resources],
            "gc_collections": self.gc_collections,
        }
