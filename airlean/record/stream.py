"""Streaming incremental analysis over rotated recording segments.

Delegates segment completion & backpressure planning to compiled Lean 4 (`airlean-bin reccmd`
`stream_plan`) and accounts for dropped or unreadable segments under `coverage.not_analysed`
and `status.untrusted`.
"""
from __future__ import annotations

import json
import os
import re
import time
from collections import Counter
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path

from airlean import errors
from airlean.analyze import Analysis, Coverage, Options, run_pipeline
from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, load_jsonl
from airlean.engine.findings import group_findings, merge_findings
from airlean.errors import RunStatus
from airlean.lean import corecmd

SIDE_SUFFIXES = (".meta.jsonl", ".events.jsonl", ".after.jsonl", ".gpu.jsonl", ".blobs")
DROPPED_CATEGORY = "streaming segment dropped"
_MAX_STREAM_LINE_BYTES, _NUM_RE = 128 << 20, re.compile(r"(\d+)")
_nat_key = lambda n: tuple((0, int(p)) if p.isdigit() else (1, p) for p in _NUM_RE.split(n.removesuffix(".jsonl")))
_to_ms = lambda sec: max(0, int(round(sec * 1000)))
def _count_nonempty_lines(p: Path) -> int:
    with open(p, encoding="utf-8", errors="ignore") as fh:
        return sum(1 for ln in fh if ln.strip())


@dataclass
class SegmentResult:
    path: Path
    analysed: bool
    launches: int = 0
    findings: list = field(default_factory=list)
    dropped_reason: str = ""
    elapsed_s: float = 0.0


@dataclass
class StreamSummary:
    segments_analysed: int = 0
    segments_dropped: int = 0
    dropped_reasons: list[tuple[str, str]] = field(default_factory=list)
    findings: list = field(default_factory=list)
    coverage: Coverage = field(default_factory=Coverage)
    status: RunStatus = field(default_factory=RunStatus)
    stats: Counter = field(default_factory=Counter)
    not_analysed: list = field(default_factory=list)
    results: list[SegmentResult] = field(default_factory=list)
    elapsed_s: float = 0.0

    def exit_code(self, fail_on: str | frozenset = DEFINITE) -> int:
        tiers = (frozenset({CONFIRMED}) if fail_on == CONFIRMED else
                 frozenset({CONFIRMED, DEFINITE, SUSPECT}) if fail_on == SUSPECT else errors.FAIL_ON
                 ) if isinstance(fail_on, str) else fail_on
        return errors.exit_code(self.findings, self.status, tiers)

    def to_dict(self, fail_on: str = DEFINITE) -> dict:
        from airlean import __version__ as ver
        from airlean.cli import host_environment
        grp = {id(f): i for i, g in enumerate(group_findings(self.findings), 1) for f in g}
        _fb = lambda f: {
            "kind": f.kind, "tier": f.tier, "kernel": f.kernel, "message": f.message, "line": f.line,
            "src": getattr(f, "src", ""), "thread": getattr(f, "thread", None),
            "other_thread": getattr(f, "other_thread", None), "address": getattr(f, "address", ""),
            "dispatch_origin": getattr(f, "dispatch_origin", ""), "details": dict(f.details or {}),
        }
        return {
            "schema": "airlean-findings", "schema_version": 1, "airlean_version": ver,
            "environment": {**host_environment(), "libraries": [], "recorded": []},
            "cwd": os.getcwd(), "exit_code": self.exit_code(fail_on), "notes": self.status.notes(),
            "stats": dict(sorted(self.stats.items())), "coverage": self.coverage.to_dict(),
            "findings": [{**(f.to_dict() if hasattr(f, "to_dict") else _fb(f)), "group": grp.get(id(f), 1)}
                         for f in self.findings],
            "not_analysed": [{"kernel": k, "reason": r} for k, r in sorted(set(self.not_analysed))],
            "segments_analysed": self.segments_analysed, "segments_dropped": self.segments_dropped,
            "dropped_reasons": [{"segment": s, "reason": r} for s, r in self.dropped_reasons],
            "elapsed_s": round(self.elapsed_s, 3),
        }


def is_segment_file(p: Path) -> bool:
    return p.name.endswith(".jsonl") and not any(p.name.endswith(s) for s in SIDE_SUFFIXES)


def _segment_info(p: Path, is_latest: bool, now_ms: int, settle_ms: int) -> dict:
    has_meta = has_exit = False
    try:
        with open(f"{p}.meta.jsonl", encoding="utf-8", errors="ignore") as fh:
            has_meta = True
            while line := fh.readline(_MAX_STREAM_LINE_BYTES):
                try:
                    if (s := line.strip()) and isinstance(o := json.loads(s), dict):
                        if o.get("phase") in ("exit", "crashed"):
                            has_exit = True
                            break
                except ValueError:
                    pass
    except OSError:
        pass
    try:
        mtime_ms = _to_ms(p.stat().st_mtime)
    except OSError:
        mtime_ms = now_ms + settle_ms + 1
    return {"name": p.name if is_segment_file(p) else f"{p.name}.jsonl",
            "has_exit_or_crash_meta": has_exit, "has_meta_file": has_meta, "mtime_ms": mtime_ms, "is_latest": is_latest}


def _segment_closed(p: Path, all_segments: list[Path], settle_s: float, now: float) -> bool:
    """Return True if segment `p` is ready to analyse (decided by compiled Lean `stream_plan`)."""
    now_ms, settle_ms = _to_ms(now), _to_ms(settle_s)
    seg = _segment_info(p, not all_segments or p == all_segments[-1], now_ms, settle_ms)
    return bool(corecmd.ask(
        "reccmd", "stream_plan", max_pending=1, now_ms=now_ms, settle_ms=settle_ms, force_all=False, segments=[seg],
    ).get("to_process"))


def _merge_analysis(summary: StreamSummary, res: Analysis, seg_name: str) -> None:
    dst, src = summary.coverage, res.coverage
    for a in ("launches", "full", "generated", "represented", "from_cache", "apple_replayed"):
        setattr(dst, a, getattr(dst, a) + getattr(src, a))
    for a in ("sampled", "time_limited"):
        getattr(dst, a).extend(getattr(src, a))
    for a in ("not_analysed", "apple_not_replayed", "replay_failed", "lean_cannot_check", "lean_no_checker"):
        getattr(dst, a).update(getattr(src, a))
    dst.crashed |= src.crashed
    for a in ("recording", "recorder"):
        (t := getattr(dst, a)).extend(n for n in getattr(src, a) if n not in t)
    summary.status.interrupted |= res.status.interrupted
    for a in ("tool_failures", "untrusted"):
        t = getattr(summary.status, a)
        t.extend(m for x in getattr(res.status, a) if (m := f"{seg_name}: {x}") not in t)
    summary.findings = merge_findings(summary.findings + res.findings)
    summary.stats.update(res.stats)
    summary.not_analysed.extend(res.not_analysed)


class StreamAnalyzer:
    """Incrementally analyses rotated recording segments and tracks dropped segments."""

    def __init__(
        self, directory: str | Path, *, pattern: str = "*.jsonl", options: Options | None = None,
        max_pending: int = 8, settle_s: float = 0.25, runner: Callable[[list, Path, Options], Analysis] | None = None,
    ) -> None:
        self.directory, self.pattern, self.options = Path(directory), pattern, options or Options()
        self.max_pending, self.settle_s = max(1, int(max_pending)), float(settle_s)
        self._runner, self.summary = runner or run_pipeline, StreamSummary()
        self._tracker = {"processed": [], "max_pending": self.max_pending, "analysed_count": 0, "dropped_count": 0}

    def discover(self) -> list[Path]:
        entries = []
        try:
            for p in (self.directory.glob(self.pattern) if self.directory.exists() else ()):
                try:
                    if is_segment_file(p) and p.is_file():
                        entries.append((p.stat().st_mtime, _nat_key(p.name), p))
                except OSError:
                    pass
        except OSError:
            return []
        return [p for _, _, p in sorted(entries, key=lambda x: (x[0], x[1]))]

    def _record_drop(self, seg: Path, reason: str, count: int | None = None) -> SegmentResult:
        if count is None:
            try:
                count = max(1, _count_nonempty_lines(seg))
            except OSError:
                count = 1
        s, note = self.summary, f"{seg.name}: {reason}"
        s.segments_dropped += 1
        s.dropped_reasons.append((seg.name, reason))
        s.coverage.launches += count
        s.coverage.not_analysed[DROPPED_CATEGORY] += count
        s.coverage.recording.append(note)
        if note not in s.status.untrusted:
            s.status.untrusted.append(note)
        sr = SegmentResult(seg, False, count, dropped_reason=reason)
        s.results.append(sr)
        return sr

    def poll_once(self, *, force_all: bool = False) -> list[SegmentResult]:
        """Scan for newly closed segments via Lean `stream_plan`, enforce `max_pending`, and analyse."""
        if not (all_segs := self.discover()):
            return []
        now_ms, settle_ms = _to_ms(time.time()), _to_ms(self.settle_s)
        by_name = {p.name: p for p in all_segs}
        segs = [_segment_info(p, i == len(all_segs) - 1, now_ms, settle_ms) for i, p in enumerate(all_segs)]
        plan = corecmd.ask("reccmd", "stream_plan", tracker=self._tracker, max_pending=self.max_pending,
                           now_ms=now_ms, settle_ms=settle_ms, force_all=force_all, segments=segs)
        self._tracker = plan["tracker"]
        batch = [self._record_drop(by_name[d["segment"]], d["reason"])
                 for d in plan.get("to_drop", ()) if d["segment"] in by_name]
        for name in plan.get("to_process", ()):
            if (seg := by_name.get(name)) is None:
                continue
            t0 = time.monotonic()
            if not seg.exists():
                batch.append(self._record_drop(seg, "segment removed before analysis", count=1))
                continue
            try:
                eff = raw_lines = _count_nonempty_lines(seg)
                ds = load_jsonl(seg)
                if raw_lines > len(ds):
                    from airlean.record.reader import icb_ranges, ran, read_lines
                    ranges = icb_ranges(seg, [])
                    skip = sum(1 for no, o in read_lines(seg, [])
                               if o.get("icb_range_pending") is not None and not ran(o, ranges, f"{seg}:{no}"))
                    eff = max(0, raw_lines - skip)
                if eff > 0 and not ds:
                    raise ValueError(f"all {eff} line(s) unreadable or corrupt")
                res = self._runner(ds, seg, self.options)
            except Exception as exc:  # noqa: BLE001
                batch.append(self._record_drop(seg, f"unreadable or failed segment: {type(exc).__name__}: {exc}"))
                continue
            self.summary.segments_analysed += 1
            _merge_analysis(self.summary, res, seg.name)
            if (dropped := eff - len(ds)) > 0:
                self.summary.coverage.launches += dropped
                self.summary.coverage.not_analysed[DROPPED_CATEGORY] += dropped
                if (msg := f"{seg.name}: {dropped} unreadable line(s) skipped") not in self.summary.status.untrusted:
                    self.summary.status.untrusted.append(msg)
            sr = SegmentResult(seg, True, len(ds), list(res.findings), elapsed_s=time.monotonic() - t0)
            self.summary.results.append(sr)
            batch.append(sr)
        return batch


def analyze_stream(
    directory: str | Path, *, pattern: str = "*.jsonl", options: Options | None = None, max_pending: int = 8,
    settle_s: float = 0.25, poll_interval_s: float = 0.1, duration_s: float | None = None, once: bool = False,
    stop_fn: Callable[[], bool] | None = None, runner: Callable[[list, Path, Options], Analysis] | None = None,
) -> StreamSummary:
    """Stream-analyse rotated recording segments in `directory`."""
    t0 = time.monotonic()
    sa = StreamAnalyzer(
        directory, pattern=pattern, options=options, max_pending=max_pending, settle_s=settle_s, runner=runner,
    )
    deadline = None if (once or duration_s is None) else t0 + duration_s
    while not once:
        sa.poll_once(force_all=False)
        if (stop_fn and stop_fn()) or (deadline is not None and time.monotonic() >= deadline):
            break
        time.sleep(poll_interval_s)
    sa.poll_once(force_all=True)
    sa.summary.elapsed_s = time.monotonic() - t0
    return sa.summary


__all__ = [
    "CONFIRMED", "DEFINITE", "DROPPED_CATEGORY", "SIDE_SUFFIXES",
    "SegmentResult", "StreamAnalyzer", "StreamSummary", "analyze_stream", "is_segment_file",
]
