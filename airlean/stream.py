"""Streaming incremental analysis over rotated recording segments (H8).

Watches a directory for rotated recording segments (produced by `mtlrec_rotate`),
analyses each closed segment incrementally, and explicitly counts any dropped,
unreadable, or rotated-away segment under `coverage.not_analysed` so a streaming
run never reports a false clean when segments were missed.
"""

from __future__ import annotations

import json
import time
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable, Iterable, Optional

from .analyze import Analysis, Coverage, Options, run_pipeline
from .dispatch import load_jsonl
from .findings import merge_findings

SIDE_SUFFIXES = (".meta.jsonl", ".events.jsonl", ".after.jsonl", ".gpu.jsonl", ".blobs")
DROPPED_CATEGORY = "streaming segment dropped"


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
    results: list[SegmentResult] = field(default_factory=list)
    elapsed_s: float = 0.0

    def to_dict(self) -> dict:
        return {
            "segments_analysed": self.segments_analysed,
            "segments_dropped": self.segments_dropped,
            "dropped_reasons": [{"segment": s, "reason": r} for s, r in self.dropped_reasons],
            "findings": [
                {
                    "kind": f.kind,
                    "tier": f.tier,
                    "kernel": f.kernel,
                    "line": f.line,
                    "message": f.message,
                    "details": dict(f.details or {}),
                }
                for f in self.findings
            ],
            "coverage": self.coverage.to_dict(),
            "elapsed_s": round(self.elapsed_s, 3),
        }


def is_segment_file(p: Path) -> bool:
    name = p.name
    if not name.endswith(".jsonl"):
        return False
    return not any(name.endswith(suf) for suf in SIDE_SUFFIXES)


def _segment_closed(p: Path, all_segments: list[Path], settle_s: float, now: float) -> bool:
    """Return True if segment `p` is ready to analyse (has an exit/crashed meta line,
    a newer segment already exists, or mtime is older than `settle_s`)."""
    meta = Path(str(p) + ".meta.jsonl")
    if meta.exists():
        try:
            for line in meta.read_text(errors="ignore").splitlines():
                if not line.strip():
                    continue
                obj = json.loads(line)
                if obj.get("phase") in ("exit", "crashed"):
                    return True
        except OSError:
            pass
    if all_segments and p != all_segments[-1]:
        return True
    try:
        return (now - p.stat().st_mtime) >= settle_s
    except OSError:
        return False


def _count_segment_launches(p: Path) -> int:
    """Best-effort dispatch count for a dropped segment (at least 1 so dropped work is never hidden)."""
    try:
        n = sum(1 for line in p.read_text(errors="ignore").splitlines() if line.strip())
        return max(1, n)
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


class StreamAnalyzer:
    """Incrementally analyses rotated recording segments and tracks dropped segments."""

    def __init__(
        self,
        directory: str | Path,
        *,
        pattern: str = "*.jsonl",
        options: Optional[Options] = None,
        max_pending: int = 8,
        settle_s: float = 0.25,
        runner: Optional[Callable[[list, Path, Options], Analysis]] = None,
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
        segs = [p for p in self.directory.glob(self.pattern) if p.is_file() and is_segment_file(p)]
        segs.sort(key=lambda p: (p.stat().st_mtime, p.name))
        return segs

    def _record_drop(self, seg: Path, reason: str, count: Optional[int] = None) -> SegmentResult:
        n = count if count is not None else _count_segment_launches(seg)
        self.summary.segments_dropped += 1
        self.summary.dropped_reasons.append((seg.name, reason))
        self.summary.coverage.launches += n
        self.summary.coverage.not_analysed[DROPPED_CATEGORY] += n
        self.summary.coverage.recording.append(f"{seg.name}: {reason}")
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
                raw_lines = sum(1 for ln in seg.read_text(errors="ignore").splitlines() if ln.strip())
                ds = load_jsonl(seg)
                if raw_lines > 0 and len(ds) == 0:
                    raise ValueError(f"all {raw_lines} line(s) unreadable or corrupt")
                res = self._runner(ds, seg, self.options)
            except Exception as exc:  # noqa: BLE001
                batch.append(self._record_drop(seg, f"unreadable or failed segment: {type(exc).__name__}: {exc}"))
                continue
            elapsed = time.monotonic() - t0
            self.summary.segments_analysed += 1
            self.summary.findings = merge_findings(self.summary.findings + res.findings)
            _merge_coverage(self.summary.coverage, res.coverage)
            if raw_lines > len(ds):
                dropped_lines = raw_lines - len(ds)
                self.summary.coverage.launches += dropped_lines
                self.summary.coverage.not_analysed[DROPPED_CATEGORY] += dropped_lines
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
    options: Optional[Options] = None,
    max_pending: int = 8,
    settle_s: float = 0.25,
    poll_interval_s: float = 0.1,
    duration_s: Optional[float] = None,
    once: bool = False,
    stop_fn: Optional[Callable[[], bool]] = None,
    runner: Optional[Callable[[list, Path, Options], Analysis]] = None,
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
