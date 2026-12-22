"""Streaming incremental analysis over rotated recording segments.

Watches a directory for rotated recording segments (produced by `mtlrec_rotate`),
analyses each closed segment incrementally, and explicitly counts any dropped,
unreadable, or rotated-away segment under `coverage.not_analysed` and `status.untrusted`
so a streaming run never reports a false clean when segments were missed or failed.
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

SIDE_SUFFIXES = (".meta.jsonl", ".events.jsonl", ".after.jsonl", ".gpu.jsonl", ".blobs")
DROPPED_CATEGORY = "streaming segment dropped"
_MAX_STREAM_LINE_BYTES = 128 << 20
_NUM_RE = re.compile(r"(\d+)")


def _natural_name_key(name: str) -> tuple:
    stem = name[:-6] if name.endswith(".jsonl") else name
    return tuple((0, int(part)) if part.isdigit() else (1, part) for part in _NUM_RE.split(stem))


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
        if isinstance(fail_on, str):
            tiers = (
                frozenset({CONFIRMED}) if fail_on == CONFIRMED else
                frozenset({CONFIRMED, DEFINITE, SUSPECT}) if fail_on == SUSPECT else
                errors.FAIL_ON
            )
        else:
            tiers = fail_on
        return errors.exit_code(self.findings, self.status, tiers)

    def to_dict(self, fail_on: str = DEFINITE) -> dict:
        try:
            from importlib.metadata import version as _pkg_ver
            ver = _pkg_ver("airlean")
        except Exception:  # noqa: BLE001
            from airlean import __version__ as ver
        group = {id(f): i for i, g in enumerate(group_findings(self.findings), 1) for f in g}
        findings_out = []
        for f in self.findings:
            fd = f.to_dict() if hasattr(f, "to_dict") else {
                "kind": f.kind, "tier": f.tier, "kernel": f.kernel, "message": f.message,
                "line": f.line, "src": getattr(f, "src", ""), "thread": getattr(f, "thread", None),
                "other_thread": getattr(f, "other_thread", None), "address": getattr(f, "address", ""),
                "dispatch_origin": getattr(f, "dispatch_origin", ""), "details": dict(f.details or {}),
            }
            fd["group"] = group.get(id(f), 1)
            findings_out.append(fd)
        from airlean.cli import host_environment
        return {
            "schema": "airlean-findings",
            "schema_version": 1,
            "airlean_version": ver,
            "environment": {
                **host_environment(),
                "libraries": [],
                "recorded": [],
            },
            "cwd": os.getcwd(),
            "exit_code": self.exit_code(fail_on),
            "notes": self.status.notes(),
            "stats": dict(sorted(self.stats.items())),
            "coverage": self.coverage.to_dict(),
            "findings": findings_out,
            "not_analysed": [{"kernel": k, "reason": r} for k, r in sorted(set(self.not_analysed))],
            "segments_analysed": self.segments_analysed,
            "segments_dropped": self.segments_dropped,
            "dropped_reasons": [{"segment": s, "reason": r} for s, r in self.dropped_reasons],
            "elapsed_s": round(self.elapsed_s, 3),
        }


def is_segment_file(p: Path) -> bool:
    name = p.name
    if not name.endswith(".jsonl"):
        return False
    return not any(name.endswith(suf) for suf in SIDE_SUFFIXES)


def _segment_closed(p: Path, all_segments: list[Path], settle_s: float, now: float) -> bool:
    """Return True if segment `p` is ready to analyse (has an exit/crashed meta line,
    a newer segment already exists, or—when no `.meta.jsonl` file exists—mtime is older
    than `settle_s`). Streams line-by-line and ignores truncated/half-written meta JSON lines."""
    meta = Path(str(p) + ".meta.jsonl")
    has_meta = False
    try:
        with open(meta, encoding="utf-8", errors="ignore") as fh:
            has_meta = True
            while True:
                line = fh.readline(_MAX_STREAM_LINE_BYTES)
                if not line:
                    break
                s = line.strip()
                if not s:
                    continue
                try:
                    obj = json.loads(s)
                except (json.JSONDecodeError, ValueError):
                    continue
                if isinstance(obj, dict) and obj.get("phase") in ("exit", "crashed"):
                    return True
    except OSError:
        pass
    if all_segments and p != all_segments[-1]:
        return True
    if has_meta:
        return False
    try:
        return (now - p.stat().st_mtime) >= settle_s
    except OSError:
        return False


def _count_nonempty_lines(p: Path) -> int:
    """Count non-empty lines by streaming rather than loading the full segment into RAM."""
    n = 0
    with open(p, encoding="utf-8", errors="ignore") as fh:
        for line in fh:
            if line.strip():
                n += 1
    return n


def _count_icb_filtered(p: Path) -> int:
    """Count valid dispatch lines in `p` intentionally filtered out by `icb_range_pending`."""
    from airlean.record.reader import icb_ranges, ran, read_lines

    ranges = icb_ranges(p, [])
    skipped = 0
    for no, obj in read_lines(p, []):
        if obj.get("icb_range_pending") is not None and not ran(obj, ranges, f"{p}:{no}"):
            skipped += 1
    return skipped


def _count_segment_launches(p: Path) -> int:
    """Best-effort dispatch count for a dropped segment (at least 1 so dropped work is never hidden)."""
    try:
        return max(1, _count_nonempty_lines(p))
    except OSError:
        return 1


def _merge_coverage(dst: Coverage, src: Coverage) -> None:
    dst.launches += src.launches
    dst.full += src.full
    dst.sampled.extend(src.sampled)
    dst.time_limited.extend(src.time_limited)
    dst.generated += src.generated
    dst.represented += src.represented
    dst.from_cache += src.from_cache
    dst.apple_replayed += src.apple_replayed
    dst.not_analysed.update(src.not_analysed)
    dst.apple_not_replayed.update(src.apple_not_replayed)
    dst.replay_failed.update(src.replay_failed)
    dst.lean_cannot_check.update(src.lean_cannot_check)
    dst.lean_no_checker.update(src.lean_no_checker)
    dst.crashed = dst.crashed or src.crashed
    for note in src.recording:
        if note not in dst.recording:
            dst.recording.append(note)
    for note in src.recorder:
        if note not in dst.recorder:
            dst.recorder.append(note)


def _merge_status(dst: RunStatus, src: RunStatus, seg_name: str) -> None:
    dst.interrupted = dst.interrupted or src.interrupted
    for tf in src.tool_failures:
        msg = f"{seg_name}: {tf}"
        if msg not in dst.tool_failures:
            dst.tool_failures.append(msg)
    for u in src.untrusted:
        msg = f"{seg_name}: {u}"
        if msg not in dst.untrusted:
            dst.untrusted.append(msg)


class StreamAnalyzer:
    """Incrementally analyses rotated recording segments and tracks dropped segments."""

    def __init__(
        self,
        directory: str | Path,
        *,
        pattern: str = "*.jsonl",
        options: Options | None = None,
        max_pending: int = 8,
        settle_s: float = 0.25,
        runner: Callable[[list, Path, Options], Analysis] | None = None,
    ) -> None:
        self.directory = Path(directory)
        self.pattern = pattern
        self.options = options or Options()
        self.max_pending = max(1, int(max_pending))
        self.settle_s = float(settle_s)
        self._runner = runner or run_pipeline
        self._seen: set[Path] = set()
        self.summary = StreamSummary()

    def discover(self) -> list[Path]:
        if not self.directory.exists():
            return []
        try:
            candidates = list(self.directory.glob(self.pattern))
        except OSError:
            return []
        entries: list[tuple[float, tuple, Path]] = []
        for p in candidates:
            if not is_segment_file(p):
                continue
            try:
                if not p.is_file():
                    continue
                mtime = p.stat().st_mtime
            except OSError:
                continue
            entries.append((mtime, _natural_name_key(p.name), p))
        entries.sort(key=lambda item: (item[0], item[1]))
        return [p for _, _, p in entries]

    def _record_drop(self, seg: Path, reason: str, count: int | None = None) -> SegmentResult:
        n = count if count is not None else _count_segment_launches(seg)
        self.summary.segments_dropped += 1
        self.summary.dropped_reasons.append((seg.name, reason))
        self.summary.coverage.launches += n
        self.summary.coverage.not_analysed[DROPPED_CATEGORY] += n
        note = f"{seg.name}: {reason}"
        self.summary.coverage.recording.append(note)
        if note not in self.summary.status.untrusted:
            self.summary.status.untrusted.append(note)
        sr = SegmentResult(path=seg, analysed=False, launches=n, dropped_reason=reason)
        self.summary.results.append(sr)
        return sr

    def poll_once(self, *, force_all: bool = False) -> list[SegmentResult]:
        """Scan for newly closed segments, enforce `max_pending`, and analyse ready segments."""
        now = time.time()
        all_segs = self.discover()
        ready = [
            p for p in all_segs
            if p not in self._seen and (force_all or _segment_closed(p, all_segs, self.settle_s, now))
        ]
        batch: list[SegmentResult] = []
        if len(ready) > self.max_pending:
            overflow = ready[: len(ready) - self.max_pending]
            ready = ready[len(ready) - self.max_pending :]
            for seg in overflow:
                self._seen.add(seg)
                batch.append(self._record_drop(seg, f"dropped due to backpressure (max_pending={self.max_pending})"))

        for seg in ready:
            self._seen.add(seg)
            t0 = time.monotonic()
            if not seg.exists():
                batch.append(self._record_drop(seg, "segment removed before analysis", count=1))
                continue
            try:
                raw_lines = _count_nonempty_lines(seg)
                ds = load_jsonl(seg)
                effective_lines = raw_lines
                if raw_lines > len(ds):
                    effective_lines = max(0, raw_lines - _count_icb_filtered(seg))
                if effective_lines > 0 and len(ds) == 0:
                    raise ValueError(f"all {effective_lines} line(s) unreadable or corrupt")
                res = self._runner(ds, seg, self.options)
            except Exception as exc:  # noqa: BLE001
                batch.append(self._record_drop(seg, f"unreadable or failed segment: {type(exc).__name__}: {exc}"))
                continue
            elapsed = time.monotonic() - t0
            self.summary.segments_analysed += 1
            self.summary.findings = merge_findings(self.summary.findings + res.findings)
            _merge_coverage(self.summary.coverage, res.coverage)
            _merge_status(self.summary.status, res.status, seg.name)
            self.summary.stats.update(res.stats)
            self.summary.not_analysed.extend(res.not_analysed)
            if effective_lines > len(ds):
                dropped_lines = effective_lines - len(ds)
                self.summary.coverage.launches += dropped_lines
                self.summary.coverage.not_analysed[DROPPED_CATEGORY] += dropped_lines
                msg = f"{seg.name}: {dropped_lines} unreadable line(s) skipped"
                if msg not in self.summary.status.untrusted:
                    self.summary.status.untrusted.append(msg)
            sr = SegmentResult(
                path=seg,
                analysed=True,
                launches=len(ds),
                findings=list(res.findings),
                elapsed_s=elapsed,
            )
            self.summary.results.append(sr)
            batch.append(sr)
        return batch


def analyze_stream(
    directory: str | Path,
    *,
    pattern: str = "*.jsonl",
    options: Options | None = None,
    max_pending: int = 8,
    settle_s: float = 0.25,
    poll_interval_s: float = 0.1,
    duration_s: float | None = None,
    once: bool = False,
    stop_fn: Callable[[], bool] | None = None,
    runner: Callable[[list, Path, Options], Analysis] | None = None,
) -> StreamSummary:
    """Stream-analyse rotated recording segments in `directory`."""
    t0 = time.monotonic()
    sa = StreamAnalyzer(
        directory,
        pattern=pattern,
        options=options,
        max_pending=max_pending,
        settle_s=settle_s,
        runner=runner,
    )
    if once:
        sa.poll_once(force_all=True)
    else:
        deadline = (t0 + duration_s) if duration_s is not None else None
        while True:
            sa.poll_once(force_all=False)
            if stop_fn is not None and stop_fn():
                sa.poll_once(force_all=True)
                break
            if deadline is not None and time.monotonic() >= deadline:
                sa.poll_once(force_all=True)
                break
            time.sleep(poll_interval_s)
    sa.summary.elapsed_s = time.monotonic() - t0
    return sa.summary


__all__ = [
    "CONFIRMED",
    "DEFINITE",
    "DROPPED_CATEGORY",
    "SIDE_SUFFIXES",
    "SegmentResult",
    "StreamAnalyzer",
    "StreamSummary",
    "analyze_stream",
    "is_segment_file",
]
