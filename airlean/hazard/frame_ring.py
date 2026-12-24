"""Frame-epoch & ring-buffer slot-reuse extractor backed by `wavecheck frame_ring`."""
from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass, field
from typing import Any

from airlean.dispatch import SUSPECT, Finding
from airlean.lean import wavecheck

from .remanence import Interval, Ivs, ivs_from_runs, ivs_inter
from .trace import Trace


@dataclass(frozen=True)
class SyncEdge:
    src_cb: int
    dst_cb: int
    kind: str  # completionHandler | waitUntilCompleted | semaphoreSignalWait | sharedEvent
    verified: bool = True

    def to_rpc(self) -> dict[str, Any]:
        return {"src_cb": self.src_cb, "dst_cb": self.dst_cb, "kind": self.kind, "verified": self.verified}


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

    def to_rpc(self) -> dict[str, Any]:
        return {
            "frame_idx": self.frame_idx, "ring_size": self.ring_size, "cb_id": self.cb_id,
            "buf_uid": self.buf_uid, "present_epoch": self.present_epoch,
            "gpu_read_ivs": [list(iv) for iv in self.gpu_read_ranges],
            "cpu_write_ivs": [list(iv) for iv in self.cpu_write_ranges],
            "is_cpu_write": self.is_cpu_write,
        }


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

    def to_lean_payload(self) -> dict[str, Any]:
        return {
            "old_use": self.old_use.to_rpc(), "new_use": self.new_use.to_rpc(),
            "edges": [e.to_rpc() for e in self.sync_edges],
            "diffs": [{"byte_off": d.byte_off, "cpu_pre_val": d.cpu_pre_val,
                       "cpu_post_val": d.cpu_post_val, "exact_gpu_read": d.exact_gpu_read}
                      for d in self.byte_diffs],
        }


def decide_frame_ring_lean(ob: FrameRingObligation) -> dict[str, Any]:
    """Decide frame-ring slot-reuse tier directly in compiled Lean (`wavecheck frame_ring`)."""
    return wavecheck.ask("frame_ring", **ob.to_lean_payload())


def extract_sync_edges(trace: Trace, *, extra_edges: list[SyncEdge] | None = None) -> list[SyncEdge]:
    edges = list(extra_edges or ())
    for cb_a, ia in trace.cbs.items():
        done = [t for t in (ia.get("host"), ia.get("complete")) if t is not None]
        if not done:
            continue
        first_done = min(done)
        kind = "waitUntilCompleted" if ia.get("host") == first_done else "completionHandler"
        for cb_b, ib in trace.cbs.items():
            if cb_a != cb_b and (cb := ib.get("commit")) is not None and first_done < cb:
                edges.append(SyncEdge(int(cb_a), int(cb_b), kind, True))
    for _, cb_a, ev_a, val_a in trace.signals:
        if cb_a is None:
            continue
        for _, cb_b, ev_b, val_b in trace.waits:
            if cb_b is not None and cb_a != cb_b and ev_a == ev_b and val_a >= val_b:
                edges.append(SyncEdge(int(cb_a), int(cb_b), "sharedEvent", True))
    return edges


def compute_cpu_byte_diffs(
    pre_bytes: bytes | bytearray | memoryview, post_bytes: bytes | bytearray | memoryview,
    gpu_read_ranges: list[Interval], *, cpu_write_ranges: list[Interval] | None = None,
    exact_gpu_read: bool = True, max_diffs: int = 64,
) -> list[CpuByteDiff]:
    pre, post = bytes(pre_bytes), bytes(post_bytes)
    lim = min(len(pre), len(post))
    r_ivs = ivs_from_runs(gpu_read_ranges)
    target = ivs_inter(r_ivs, ivs_from_runs(cpu_write_ranges)) if cpu_write_ranges is not None else r_ivs
    diffs: list[CpuByteDiff] = []
    for lo, hi in target:
        for off in range(max(0, lo), min(lim, hi)):
            if pre[off] != post[off]:
                diffs.append(CpuByteDiff(off, pre[off], post[off], exact_gpu_read))
                if len(diffs) >= max_diffs:
                    return diffs
    return diffs


def extract_frame_ring_obligations(
    trace: Trace, slots: list[FrameSlotRecord], *, extra_edges: list[SyncEdge] | None = None,
    pre_post_bytes: dict[tuple[int, int], tuple[bytes, bytes]] | None = None,
) -> list[FrameRingObligation]:
    edges = extract_sync_edges(trace, extra_edges=extra_edges)
    snaps = pre_post_bytes or {}
    by_key: dict[tuple[int, int, int], list[FrameSlotRecord]] = defaultdict(list)
    for rec in slots:
        if rec.ring_size > 0:
            norm = FrameSlotRecord(
                rec.frame_idx, rec.ring_size, rec.cb_id, rec.buf_uid, rec.present_epoch,
                ivs_from_runs(rec.gpu_read_ranges), ivs_from_runs(rec.cpu_write_ranges), rec.is_cpu_write,
            )
            by_key[(norm.buf_uid, norm.ring_size, norm.slot)].append(norm)
    obs: list[FrameRingObligation] = []
    for _, recs in sorted(by_key.items()):
        recs.sort(key=lambda r: (r.frame_idx, r.present_epoch, r.cb_id))
        for i, old_u in enumerate(recs):
            for new_u in recs[i + 1 :]:
                if old_u.frame_idx >= new_u.frame_idx or old_u.cb_id == new_u.cb_id or not new_u.is_cpu_write:
                    continue
                if not (ov := ivs_inter(old_u.gpu_read_ranges, new_u.cpu_write_ranges)):
                    continue
                snap = snaps.get((new_u.cb_id, new_u.buf_uid))
                diffs = compute_cpu_byte_diffs(snap[0], snap[1], old_u.gpu_read_ranges,
                                               cpu_write_ranges=new_u.cpu_write_ranges) if snap else []
                cand = FrameRingObligation(old_u, new_u, ov, diffs, edges)
                if decide_frame_ring_lean(cand).get("ordered"):
                    continue
                obs.append(cand)
    return obs


def to_suspect_findings(obligations: list[FrameRingObligation], *, kernel: str = "<frame-ring>") -> list[Finding]:
    return [
        Finding(
            kind="frame-ring-reuse", tier=SUSPECT, kernel=kernel,
            address=f"uid:{ob.old_use.buf_uid} slot:{ob.old_use.slot} " + ", ".join(f"[{a}, {b})" for a, b in ob.overlap_ranges[:8]),
            message=(f"frame-ring slot {ob.old_use.slot}/{ob.old_use.ring_size} uid {ob.old_use.buf_uid} "
                     f"reused cb {ob.old_use.cb_id} -> {ob.new_use.cb_id}"),
            details={"source": "hazard-frame-ring", "buf_uid": ob.old_use.buf_uid,
                     "ring_size": ob.old_use.ring_size, "slot": ob.old_use.slot,
                     "has_differing_byte": ob.has_differing_exact_byte},
            obs={"frame_ring": ob.to_lean_payload()},
        )
        for ob in obligations if ob.overlap_ranges
    ]
