"""Always-on analyzer telemetry, RSS/solver attribution, and advisory stop-reason codes.

Every finding tier and coverage claim is decided by Lean (`lean/AIRLean/Verdict/`,
`lean/AIRLean/Coverage/`). This module provides observational telemetry only: wall-clock stage
timings, cross-platform peak RSS tracking, optional SAT/LRAT solver breakdowns, structured
resource-limit attribution (`timeout` / `oom` / `limit`), inter-stage `gc.collect()` hygiene,
and an orthogonal per-stage `checks` matrix mirroring `lean/AIRLean/Verdict/StopReasons.lean`.
"""
from __future__ import annotations

import gc
import re
import resource
import sys
import time
from collections.abc import Iterator
from contextlib import contextmanager
from dataclasses import dataclass, field
from typing import Any

# Mirror of `AIRLean.Verdict.StopReasons.StopReason.code` (20 canonical codes).
CANONICAL_STOP_REASONS: tuple[str, ...] = (
    "ok",
    "time_limit",
    "step_limit",
    "move_limit",
    "trace_limit",
    "byte_limit",
    "oom",
    "unsupported_construct",
    "no_air",
    "apple_code",
    "tensor_ops",
    "buffer_too_large",
    "interpreter_error",
    "interrupted",
    "budget_exceeded",
    "filtered",
    "unchanged",
    "unverified_hardware",
    "solver_timeout",
    "solver_conflict_limit",
)
_CANONICAL_STOP_REASON_SET: frozenset[str] = frozenset(CANONICAL_STOP_REASONS)

# Mirror of `AIRLean.Verdict.StopReasons.StopReason.isResourceLimit`.
RESOURCE_LIMIT_STOP_REASONS: frozenset[str] = frozenset({
    "time_limit",
    "step_limit",
    "move_limit",
    "trace_limit",
    "byte_limit",
    "oom",
    "budget_exceeded",
    "solver_timeout",
    "solver_conflict_limit",
})

# Mirror of `AIRLean.Verdict.StopReasons.ChecksMatrix` fields and `CheckStatus.toString`.
CHECK_STAGES: tuple[str, ...] = (
    "stage_a",
    "stage_b",
    "stage_c",
    "stage_d",
    "inter_dispatch",
)
CHECK_STATUSES: tuple[str, ...] = (
    "passed",
    "failed",
    "incomplete",
    "not_run",
    "not_requested",
)
RESOURCE_KINDS: tuple[str, ...] = ("timeout", "oom", "limit")

_CHECK_STAGE_SET: frozenset[str] = frozenset(CHECK_STAGES)
_CHECK_STATUS_SET: frozenset[str] = frozenset(CHECK_STATUSES)
_RESOURCE_KIND_SET: frozenset[str] = frozenset(RESOURCE_KINDS)

# Precedence for monotonic multi-dispatch aggregation within a single stage.
_CHECK_PRECEDENCE: dict[str, int] = {
    "not_requested": 0,
    "not_run": 1,
    "passed": 2,
    "incomplete": 3,
    "failed": 4,
}


def peak_rss_bytes() -> int:
    """Return the process peak resident set size in bytes (cross-platform).

    macOS (`darwin`) reports `ru_maxrss` in bytes; Linux and other POSIX kernels report KiB.
    """
    raw = int(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    if raw <= 0:
        return 0
    return raw if sys.platform == "darwin" else raw * 1024


def is_resource_limit_stop_reason(code: str) -> bool:
    """Return True iff `code` is a canonical resource-limit stop reason."""
    return code in RESOURCE_LIMIT_STOP_REASONS


_OOM_WORD_RE = re.compile(r"(?<![a-z0-9])oom(?![a-z0-9])")


def classify_stop_reason(reason: str | None) -> str:
    """Map a legacy human-readable stop reason (or canonical code) to a canonical stop code.

    Advisory telemetry classification only; mirrors `StopReason.fromLegacy` in
    `lean/AIRLean/Verdict/StopReasons.lean` and NEVER decides a finding tier or coverage claim.
    """
    if reason is None:
        return "ok"
    low = reason.strip().lower()
    if low in _CANONICAL_STOP_REASON_SET:
        return low
    if not low or low == "ok":
        return "ok"
    if "solver timeout" in low or "sat timeout" in low or "cadical timeout" in low:
        return "solver_timeout"
    if "solver conflict" in low or "conflict limit" in low:
        return "solver_conflict_limit"
    if "buffer too large" in low:
        return "buffer_too_large"
    if "tensor op" in low:
        return "tensor_ops"
    if "apple code" in low:
        return "apple_code"
    if (
        low == "no air"
        or "no air" in low
        or "kernel not found in air index" in low
        or "compile failed" in low
        or "air index is for another version" in low
        or "metallib extract failed" in low
    ):
        return "no_air"
    if "unchanged" in low:
        return "unchanged"
    if low == "filtered" or "filtered" in low:
        return "filtered"
    if "interrupted" in low or "sigint" in low:
        return "interrupted"
    if "unverified hardware" in low or "untested hardware" in low or "untested_hardware" in low:
        return "unverified_hardware"
    if (
        "out of memory" in low
        or "memory limit" in low
        or "sigkill" in low
        or _OOM_WORD_RE.search(low) is not None
    ):
        return "oom"
    if "step limit" in low or "step budget" in low or "out of steps" in low or "max_steps" in low:
        return "step_limit"
    if "move limit" in low or "move budget" in low or "scheduler moves" in low:
        return "move_limit"
    if "trace limit" in low or "trace cap" in low:
        return "trace_limit"
    if "byte limit" in low or "byte budget" in low:
        return "byte_limit"
    if "time limit" in low or "timeout" in low or "timed out" in low or "time_limited" in low:
        return "time_limit"
    if "budget" in low:
        return "budget_exceeded"
    if (
        "unsupported" in low
        or "not modelled" in low
        or "grid not known" in low
        or "linked functions" in low
        or "interpreter off" in low
    ):
        return "unsupported_construct"
    return "interpreter_error"


@dataclass
class StageRecord:
    """Telemetry recorded for one pipeline stage."""

    name: str
    duration_ms: float = 0.0
    start_rss_bytes: int = 0
    end_rss_bytes: int = 0
    peak_rss_bytes: int = 0
    calls: int = 0
    solver: dict[str, int | float] | None = None
    resource: dict[str, str] | None = None
    _owner: RunTelemetry | None = field(default=None, repr=False, compare=False)

    def record_solver(
        self,
        *,
        clauses: int | None = None,
        bitblast_ms: float | None = None,
        sat_ms: float | None = None,
        lrat_ms: float | None = None,
    ) -> None:
        """Record or accumulate SAT/LRAT solver breakdown metrics on this stage."""
        if self.solver is None:
            self.solver = {
                "clauses": 0,
                "bitblast_ms": 0.0,
                "sat_ms": 0.0,
                "lrat_ms": 0.0,
            }
        if clauses is not None:
            self.solver["clauses"] = int(self.solver["clauses"]) + int(clauses)
        if bitblast_ms is not None:
            self.solver["bitblast_ms"] = round(float(self.solver["bitblast_ms"]) + float(bitblast_ms), 3)
        if sat_ms is not None:
            self.solver["sat_ms"] = round(float(self.solver["sat_ms"]) + float(sat_ms), 3)
        if lrat_ms is not None:
            self.solver["lrat_ms"] = round(float(self.solver["lrat_ms"]) + float(lrat_ms), 3)

    def record_resource(self, kind: str, stop_reason: str, detail: str = "") -> dict[str, str]:
        """Attribute a resource limit event (`timeout`, `oom`, `limit`) to this stage."""
        if self._owner is not None:
            return self._owner.record_resource(kind, self.name, stop_reason, detail)
        if kind not in _RESOURCE_KIND_SET:
            raise ValueError(f"invalid resource kind {kind!r}; expected one of {RESOURCE_KINDS}")
        entry = {
            "kind": kind,
            "stage": self.name,
            "stop_reason": classify_stop_reason(stop_reason),
            "detail": str(detail),
        }
        self.resource = entry
        return dict(entry)

    def to_dict(self) -> dict[str, Any]:
        """Return a JSON-serializable representation of this stage's telemetry."""
        out: dict[str, Any] = {
            "duration_ms": round(self.duration_ms, 3),
            "start_rss_bytes": self.start_rss_bytes,
            "end_rss_bytes": self.end_rss_bytes,
            "peak_rss_bytes": self.peak_rss_bytes,
            "calls": self.calls,
        }
        if self.solver is not None:
            out["solver"] = dict(self.solver)
        if self.resource is not None:
            out["resource"] = dict(self.resource)
        return out


class RunTelemetry:
    """Always-on per-run telemetry collector with stage timings, RSS, GC, and checks matrix."""

    def __init__(self, *, auto_gc: bool = True) -> None:
        self._t0: float = time.monotonic()
        self.auto_gc: bool = auto_gc
        self.stages: dict[str, StageRecord] = {}
        self.checks: dict[str, str] = {stage: "not_run" for stage in CHECK_STAGES}
        self.resources: list[dict[str, str]] = []
        self.gc_collections: int = 0
        self.peak_rss: int = peak_rss_bytes()

    @contextmanager
    def stage(self, name: str, *, gc_after: bool | None = None) -> Iterator[StageRecord]:
        """Time a pipeline stage, track peak RSS, and optionally run `gc.collect()` on exit."""
        start_rss = peak_rss_bytes()
        rec = self.stages.get(name)
        if rec is None:
            rec = StageRecord(
                name=name,
                start_rss_bytes=start_rss,
                end_rss_bytes=start_rss,
                peak_rss_bytes=start_rss,
                _owner=self,
            )
            self.stages[name] = rec
        else:
            rec._owner = self
        t0 = time.monotonic()
        try:
            yield rec
        finally:
            elapsed_ms = (time.monotonic() - t0) * 1000.0
            end_rss = peak_rss_bytes()
            rec.duration_ms += elapsed_ms
            rec.end_rss_bytes = end_rss
            rec.peak_rss_bytes = max(rec.peak_rss_bytes, start_rss, end_rss)
            rec.calls += 1
            self.peak_rss = max(self.peak_rss, rec.peak_rss_bytes)
            if self.auto_gc if gc_after is None else gc_after:
                self.maybe_gc()

    def maybe_gc(self) -> int:
        """Run a full GC cycle between stages to bound peak memory and count collections."""
        collected = gc.collect()
        self.gc_collections += 1
        self.peak_rss = max(self.peak_rss, peak_rss_bytes())
        return collected

    def set_check(self, stage: str, status: str) -> None:
        """Set the orthogonal status of a validated analysis stage."""
        if stage not in _CHECK_STAGE_SET:
            raise ValueError(f"invalid check stage {stage!r}; expected one of {CHECK_STAGES}")
        if status not in _CHECK_STATUS_SET:
            raise ValueError(f"invalid check status {status!r}; expected one of {CHECK_STATUSES}")
        self.checks[stage] = status

    def update_check(self, stage: str, status: str) -> None:
        """Monotonically update a stage's status (`failed > incomplete > passed > not_run > not_requested`)."""
        if stage not in _CHECK_STAGE_SET:
            raise ValueError(f"invalid check stage {stage!r}; expected one of {CHECK_STAGES}")
        if status not in _CHECK_STATUS_SET:
            raise ValueError(f"invalid check status {status!r}; expected one of {CHECK_STATUSES}")
        cur = self.checks.get(stage, "not_run")
        if _CHECK_PRECEDENCE[status] >= _CHECK_PRECEDENCE[cur]:
            self.checks[stage] = status

    def record_resource(self, kind: str, stage: str, stop_reason: str, detail: str = "") -> dict[str, str]:
        """Record a structured resource-limit event (`timeout`, `oom`, or `limit`)."""
        if kind not in _RESOURCE_KIND_SET:
            raise ValueError(f"invalid resource kind {kind!r}; expected one of {RESOURCE_KINDS}")
        entry = {
            "kind": kind,
            "stage": str(stage),
            "stop_reason": classify_stop_reason(stop_reason),
            "detail": str(detail),
        }
        self.resources.append(entry)
        rec = self.stages.get(stage)
        if rec is not None:
            rec.resource = entry
        return dict(entry)

    def to_dict(self) -> dict[str, Any]:
        """Return a JSON-serializable telemetry snapshot for the run."""
        return {
            "stages": {name: rec.to_dict() for name, rec in self.stages.items()},
            "total_ms": round((time.monotonic() - self._t0) * 1000.0, 3),
            "peak_rss_bytes": max(self.peak_rss, peak_rss_bytes()),
            "checks": dict(self.checks),
            "resources": [dict(r) for r in self.resources],
            "gc_collections": self.gc_collections,
        }
