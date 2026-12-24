"""Frame-epoch & triple-buffering ring-buffer slot-reuse extractor and CPU-write byte-diff collector.

Extracts `slot = frame_idx % K` ring-buffer reuse schedules, completion/semaphore/shared-event
ordering edges, and exact pre/post CPU-write byte diffs (`cpu_pre_val != cpu_post_val`) on GPU-read
bytes, matching `lean/AIRLean/Hazard/FrameRing.lean`.

Zero-FP rule ("Python searches, Lean decides"):
  - Synchronized slot reuse (where a verified completion/semaphore/event edge orders `cb_old` before
    `cb_new`) and disjoint byte ranges are suppressed immediately.
  - Unchanged CPU bytes (`cpu_pre_val == cpu_post_val`) are never treated as differing witnesses.
  - `to_suspect_findings` ONLY emits `SUSPECT` findings; Lean `FrameRing.frameRingTier` decides
    promotion to `DEFINITE`.
"""
from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass, field

from airlean.dispatch import SUSPECT, Finding

from .remanence import Interval, Ivs, ivs_from_runs, ivs_inter
from .trace import Trace


@dataclass(frozen=True)
class SyncEdge:
    src_cb: int
    dst_cb: int
    kind: str  # completionHandler | waitUntilCompleted | semaphoreSignalWait | sharedEvent
    verified: bool = True


@dataclass(frozen=True)
class FrameSlotRecord:
    frame_idx: int
    ring_size: int
    cb_id: int
    buf_uid: int
    present_epoch: int
    gpu_read_ranges: Ivs = field(default_factory=list)
    cpu_write_ranges: Ivs = field(default_factory=list)
    is_cpu_write: bool = True

    @property
    def slot(self) -> int:
        if self.ring_size <= 0:
            raise ValueError(f"ring_size must be positive, got {self.ring_size}")
        return self.frame_idx % self.ring_size


@dataclass(frozen=True)
class CpuByteDiff:
    byte_off: int
    cpu_pre_val: int
    cpu_post_val: int
    exact_gpu_read: bool = True

    @property
    def changed(self) -> bool:
        return self.cpu_pre_val != self.cpu_post_val


@dataclass(frozen=True)
class FrameRingObligation:
    old_use: FrameSlotRecord
    new_use: FrameSlotRecord
    overlap_ranges: Ivs
    byte_diffs: list[CpuByteDiff]
    sync_edges: list[SyncEdge]

    @property
    def has_differing_exact_byte(self) -> bool:
        return any(d.exact_gpu_read and d.changed for d in self.byte_diffs)

    def to_lean_payload(self) -> dict:
        """Serialize obligation for `AIRLean.Hazard.FrameRing.frameRingTier` verification."""
        return {
            "old_use": {
                "frame_idx": self.old_use.frame_idx,
                "ring_size": self.old_use.ring_size,
                "slot": self.old_use.slot,
                "cb_id": self.old_use.cb_id,
                "buf_uid": self.old_use.buf_uid,
                "present_epoch": self.old_use.present_epoch,
                "gpu_read_ivs": [list(iv) for iv in self.old_use.gpu_read_ranges],
                "cpu_write_ivs": [list(iv) for iv in self.old_use.cpu_write_ranges],
                "is_cpu_write": self.old_use.is_cpu_write,
            },
            "new_use": {
                "frame_idx": self.new_use.frame_idx,
                "ring_size": self.new_use.ring_size,
                "slot": self.new_use.slot,
                "cb_id": self.new_use.cb_id,
                "buf_uid": self.new_use.buf_uid,
                "present_epoch": self.new_use.present_epoch,
                "gpu_read_ivs": [list(iv) for iv in self.new_use.gpu_read_ranges],
                "cpu_write_ivs": [list(iv) for iv in self.new_use.cpu_write_ranges],
                "is_cpu_write": self.new_use.is_cpu_write,
            },
            "overlap_ranges": [list(iv) for iv in self.overlap_ranges],
            "diffs": [
                {
                    "byte_off": d.byte_off,
                    "cpu_pre_val": d.cpu_pre_val,
                    "cpu_post_val": d.cpu_post_val,
                    "exact_gpu_read": d.exact_gpu_read,
                }
                for d in self.byte_diffs
            ],
            "sync_edges": [
                {
                    "src_cb": e.src_cb,
                    "dst_cb": e.dst_cb,
                    "kind": e.kind,
                    "verified": e.verified,
                }
                for e in self.sync_edges
            ],
        }


def extract_sync_edges(trace: Trace, *, extra_edges: list[SyncEdge] | None = None) -> list[SyncEdge]:
    """Derive verified command-buffer completion/wait/shared-event edges from `trace`."""
    edges: list[SyncEdge] = list(extra_edges or ())

    # 1. Host completion / waitUntilCompleted seen strictly before another CB's commit
    for cb_a, info_a in trace.cbs.items():
        done_times = [t for t in (info_a.get("host"), info_a.get("complete")) if t is not None]
        if not done_times:
            continue
        first_done = min(done_times)
        kind = "waitUntilCompleted" if info_a.get("host") == first_done else "completionHandler"
        for cb_b, info_b in trace.cbs.items():
            if cb_a == cb_b:
                continue
            commit_b = info_b.get("commit")
            if commit_b is not None and first_done < commit_b:
                edges.append(SyncEdge(src_cb=int(cb_a), dst_cb=int(cb_b), kind=kind, verified=True))

    # 2. Shared event signal in cb_a releasing wait in cb_b
    for _ns, cb_a, ev_a, val_a in trace.signals:
        if cb_a is None:
            continue
        for _nw, cb_b, ev_b, val_b in trace.waits:
            if cb_b is None or cb_a == cb_b:
                continue
            if ev_a == ev_b and val_a >= val_b:
                edges.append(SyncEdge(src_cb=int(cb_a), dst_cb=int(cb_b), kind="sharedEvent", verified=True))

    return edges


def is_ordered_before(edges: list[SyncEdge], cb_old: int, cb_new: int) -> bool:
    """Transitive reachability over `verified=True` sync edges (mirrors `FrameRing.orderedBeforeB`)."""
    adj: dict[int, list[int]] = defaultdict(list)
    for e in edges:
        if e.verified:
            adj[e.src_cb].append(e.dst_cb)
    visited: set[int] = set()
    q: deque[int] = deque(adj.get(cb_old, ()))
    while q:
        cur = q.popleft()
        if cur == cb_new:
            return True
        if cur in visited:
            continue
        visited.add(cur)
        for nxt in adj.get(cur, ()):
            if nxt not in visited:
                q.append(nxt)
    return False


def compute_cpu_byte_diffs(
    pre_bytes: bytes | bytearray | memoryview,
    post_bytes: bytes | bytearray | memoryview,
    gpu_read_ranges: list[Interval],
    *,
    cpu_write_ranges: list[Interval] | None = None,
    exact_gpu_read: bool = True,
    max_diffs: int = 64,
) -> list[CpuByteDiff]:
    """Compare pre/post CPU snapshots on overlapping GPU-read bytes.

    Records differing bytes (`cpu_pre_val != cpu_post_val`) first so downstream Lean checks have
    immediate witnesses; if every overlapping byte is identical (`cpu_pre_val == cpu_post_val`),
    returns an empty witness list (or unchanged records if inspected), never forging a diff.
    """
    pre = bytes(pre_bytes)
    post = bytes(post_bytes)
    limit = min(len(pre), len(post))
    read_ivs = ivs_from_runs(gpu_read_ranges)
    target_ivs = (
        ivs_inter(read_ivs, ivs_from_runs(cpu_write_ranges))
        if cpu_write_ranges is not None
        else read_ivs
    )
    diffs: list[CpuByteDiff] = []
    for lo, hi in target_ivs:
        lo_c = max(0, lo)
        hi_c = min(limit, hi)
        for off in range(lo_c, hi_c):
            pv = pre[off]
            qv = post[off]
            if pv != qv:
                diffs.append(
                    CpuByteDiff(
                        byte_off=off,
                        cpu_pre_val=pv,
                        cpu_post_val=qv,
                        exact_gpu_read=exact_gpu_read,
                    )
                )
                if len(diffs) >= max_diffs:
                    return diffs
    return diffs


def extract_frame_ring_obligations(
    trace: Trace,
    slots: list[FrameSlotRecord],
    *,
    extra_edges: list[SyncEdge] | None = None,
    pre_post_bytes: dict[tuple[int, int], tuple[bytes, bytes]] | None = None,
) -> list[FrameRingObligation]:
    """Extract unordered overlapping ring-slot reuse obligations across frames."""
    edges = extract_sync_edges(trace, extra_edges=extra_edges)
    pre_post_bytes = pre_post_bytes or {}

    by_key: dict[tuple[int, int, int], list[FrameSlotRecord]] = defaultdict(list)
    for rec in slots:
        if rec.ring_size <= 0:
            continue
        norm = FrameSlotRecord(
            frame_idx=rec.frame_idx,
            ring_size=rec.ring_size,
            cb_id=rec.cb_id,
            buf_uid=rec.buf_uid,
            present_epoch=rec.present_epoch,
            gpu_read_ranges=ivs_from_runs(rec.gpu_read_ranges),
            cpu_write_ranges=ivs_from_runs(rec.cpu_write_ranges),
            is_cpu_write=rec.is_cpu_write,
        )
        by_key[(norm.buf_uid, norm.ring_size, norm.slot)].append(norm)

    obligations: list[FrameRingObligation] = []
    for _key, recs in sorted(by_key.items()):
        recs.sort(key=lambda r: (r.frame_idx, r.present_epoch, r.cb_id))
        for i, old_use in enumerate(recs):
            for new_use in recs[i + 1 :]:
                if old_use.frame_idx >= new_use.frame_idx:
                    continue
                if old_use.cb_id == new_use.cb_id or not new_use.is_cpu_write:
                    continue
                if is_ordered_before(edges, old_use.cb_id, new_use.cb_id):
                    continue
                overlap = ivs_inter(old_use.gpu_read_ranges, new_use.cpu_write_ranges)
                if not overlap:
                    continue
                diffs: list[CpuByteDiff] = []
                snap = pre_post_bytes.get((new_use.cb_id, new_use.buf_uid))
                if snap is not None:
                    diffs = compute_cpu_byte_diffs(
                        snap[0],
                        snap[1],
                        old_use.gpu_read_ranges,
                        cpu_write_ranges=new_use.cpu_write_ranges,
                        exact_gpu_read=True,
                    )
                obligations.append(
                    FrameRingObligation(
                        old_use=old_use,
                        new_use=new_use,
                        overlap_ranges=overlap,
                        byte_diffs=diffs,
                        sync_edges=edges,
                    )
                )
    return obligations


def to_suspect_findings(
    obligations: list[FrameRingObligation],
    *,
    kernel: str = "<frame-ring>",
) -> list[Finding]:
    """Convert frame-ring reuse obligations into strictly `SUSPECT` findings.

    Zero-FP rule: Python never promotes directly to `DEFINITE`; Lean `FrameRing.frameRingTier`
    decides promotion.
    """
    findings: list[Finding] = []
    for ob in obligations:
        if not ob.overlap_ranges:
            continue
        spans_s = ", ".join(f"[{lo}, {hi})" for lo, hi in ob.overlap_ranges[:8])
        diff_note = (
            f"{len(ob.byte_diffs)} differing CPU-write byte(s)"
            if ob.has_differing_exact_byte
            else "no differing CPU-write byte witness"
        )
        msg = (
            f"frame-ring slot {ob.old_use.slot}/{ob.old_use.ring_size} on buffer uid "
            f"{ob.old_use.buf_uid} reused across frame {ob.old_use.frame_idx} (cb {ob.old_use.cb_id}) "
            f"-> frame {ob.new_use.frame_idx} (cb {ob.new_use.cb_id}) without completion/semaphore "
            f"ordering on overlapping bytes {spans_s} ({diff_note})"
        )
        findings.append(
            Finding(
                kind="frame-ring-reuse",
                tier=SUSPECT,
                kernel=kernel,
                address=f"uid:{ob.old_use.buf_uid} slot:{ob.old_use.slot} {spans_s}",
                message=msg,
                details={
                    "source": "hazard-frame-ring",
                    "buf_uid": ob.old_use.buf_uid,
                    "ring_size": ob.old_use.ring_size,
                    "slot": ob.old_use.slot,
                    "frame_old": ob.old_use.frame_idx,
                    "frame_new": ob.new_use.frame_idx,
                    "cb_old": ob.old_use.cb_id,
                    "cb_new": ob.new_use.cb_id,
                    "has_differing_byte": ob.has_differing_exact_byte,
                },
                obs={"frame_ring": ob.to_lean_payload()},
            )
        )
    return findings
