"""Frame-epoch & ring-buffer slot-reuse extractor backed by `hazardextcmd` & `wavecheck`."""
from __future__ import annotations

import base64
from dataclasses import field, make_dataclass
from typing import Any

from airlean.dispatch import SUSPECT, Finding
from airlean.lean import corecmd, wavecheck

from .remanence import Interval, Ivs, ivs_from_runs, ivs_inter
from .trace import Trace


def _slot_idx(s) -> int:
    if s.ring_size <= 0:
        raise ValueError(f"ring_size must be positive, got {s.ring_size}")
    return s.frame_idx % s.ring_size


SyncEdge = make_dataclass("SyncEdge", ["src_cb", "dst_cb", "kind", ("verified", bool, True)], frozen=True,
                          namespace={"to_rpc": lambda s: dict(s.__dict__)})
CpuByteDiff = make_dataclass("CpuByteDiff", ["byte_off", "cpu_pre_val", "cpu_post_val", ("exact_gpu_read", bool, True)],
                             frozen=True, namespace={"changed": property(lambda s: s.cpu_pre_val != s.cpu_post_val)})
FrameSlotRecord = make_dataclass(
    "FrameSlotRecord", ["frame_idx", "ring_size", "cb_id", "buf_uid", "present_epoch",
                        ("gpu_read_ranges", Ivs, field(default_factory=list)),
                        ("cpu_write_ranges", Ivs, field(default_factory=list)), ("is_cpu_write", bool, True)],
    frozen=True, namespace={"slot": property(_slot_idx), "to_rpc": lambda s: {
        "frame_idx": s.frame_idx, "ring_size": s.ring_size, "cb_id": s.cb_id, "buf_uid": s.buf_uid,
        "present_epoch": s.present_epoch, "gpu_read_ivs": [list(iv) for iv in s.gpu_read_ranges],
        "cpu_write_ivs": [list(iv) for iv in s.cpu_write_ranges], "is_cpu_write": s.is_cpu_write}})
FrameRingObligation = make_dataclass(
    "FrameRingObligation", ["old_use", "new_use", "overlap_ranges", "byte_diffs", "sync_edges"], frozen=True,
    namespace={
        "has_differing_exact_byte": property(lambda s: any(d.exact_gpu_read and d.changed for d in s.byte_diffs)),
        "to_lean_payload": lambda s: {"old_use": s.old_use.to_rpc(), "new_use": s.new_use.to_rpc(),
                                      "edges": [e.to_rpc() for e in s.sync_edges],
                                      "diffs": [dict(d.__dict__) for d in s.byte_diffs]}})
decide_frame_ring_lean = lambda ob: wavecheck.ask("frame_ring", **ob.to_lean_payload())


def _ask_ring(trace: Trace, extra_edges: list[SyncEdge] | None, **kw: Any) -> dict[str, Any]:
    cb_ks = (("commit", "commit"), ("complete", "complete"), ("host", "host_wait"))
    evs = ([{"ev": "cb", "n": int(i.get("n") or 0), "cb": int(cb), "q": int(i.get("q") or 0)}
            for cb, i in trace.cbs.items()]
           + [{"ev": ev, "n": int(i[k]), "cb": int(cb)} for cb, i in trace.cbs.items()
              for k, ev in cb_ks if i.get(k) is not None]
           + [{"ev": ev, "n": int(n), "cb": int(cb), "event": int(e), "value": int(v)}
              for ev, rows in (("signal", trace.signals), ("wait", trace.waits))
              for n, cb, e, v in rows if cb is not None])
    return corecmd.ask("hazardextcmd", "extract_frame_ring", events=evs,
                       extra_edges=[e.to_rpc() for e in (extra_edges or ())], **kw)


def extract_sync_edges(trace: Trace, *, extra_edges: list[SyncEdge] | None = None) -> list[SyncEdge]:
    return [SyncEdge(e["src_cb"], e["dst_cb"], e["kind"], bool(e["verified"]))
            for e in _ask_ring(trace, extra_edges)["sync_edges"]]


def compute_cpu_byte_diffs(pre_bytes, post_bytes, gpu_read_ranges: list[Interval], *,
                           cpu_write_ranges: list[Interval] | None = None,
                           exact_gpu_read: bool = True, max_diffs: int = 64) -> list[CpuByteDiff]:
    pre, post = bytes(pre_bytes), bytes(post_bytes)
    lim, r_ivs = min(len(pre), len(post)), ivs_from_runs(gpu_read_ranges)
    target = ivs_inter(r_ivs, ivs_from_runs(cpu_write_ranges)) if cpu_write_ranges is not None else r_ivs
    return [CpuByteDiff(off, pre[off], post[off], exact_gpu_read)
            for lo, hi in target for off in range(max(0, lo), min(lim, hi)) if pre[off] != post[off]][:max_diffs]


def extract_frame_ring_obligations(trace: Trace, slots: list[FrameSlotRecord], *,
                                   extra_edges: list[SyncEdge] | None = None,
                                   pre_post_bytes: dict[tuple[int, int], tuple[bytes, bytes]] | None = None,
                                   ) -> list[FrameRingObligation]:
    snaps = [{"cb_id": cb, "buf_uid": uid, "pre_b64": base64.b64encode(bytes(pre)).decode("ascii"),
              "post_b64": base64.b64encode(bytes(post)).decode("ascii")}
             for (cb, uid), (pre, post) in (pre_post_bytes or {}).items()]
    ans = _ask_ring(trace, extra_edges, slots=[s.to_rpc() for s in slots], pre_post_bytes=snaps)
    edges = [SyncEdge(e["src_cb"], e["dst_cb"], e["kind"], bool(e["verified"])) for e in ans["sync_edges"]]
    slot = lambda d: FrameSlotRecord(
        d["frame_idx"], d["ring_size"], d["cb_id"], d["buf_uid"], d["present_epoch"],
        [(a, b) for a, b in d["gpu_read_ivs"]], [(a, b) for a, b in d["cpu_write_ivs"]], bool(d["is_cpu_write"]))
    return [FrameRingObligation(
        slot(o["old_use"]), slot(o["new_use"]), ov := [(a, b) for a, b in o["overlap_ranges"]],
        [CpuByteDiff(d["byte_off"], d["cpu_pre_val"], d["cpu_post_val"], bool(d["exact_gpu_read"]))
         for d in o["diffs"] if any(a <= d["byte_off"] < b for a, b in ov)], edges)
        for o in ans["obligations"]]


def to_suspect_findings(obligations: list[FrameRingObligation], *, kernel: str = "<frame-ring>") -> list[Finding]:
    return [Finding(
        kind="frame-ring-reuse", tier=SUSPECT, kernel=kernel,
        address=(f"uid:{ob.old_use.buf_uid} slot:{ob.old_use.slot} "
                 + ", ".join(f"[{a}, {b})" for a, b in ob.overlap_ranges[:8])),
        message=(f"frame-ring slot {ob.old_use.slot}/{ob.old_use.ring_size} uid {ob.old_use.buf_uid} "
                 f"reused cb {ob.old_use.cb_id} -> {ob.new_use.cb_id}"),
        details={"source": "hazard-frame-ring", "buf_uid": ob.old_use.buf_uid, "ring_size": ob.old_use.ring_size,
                 "slot": ob.old_use.slot, "has_differing_byte": ob.has_differing_exact_byte},
        obs={"frame_ring": ob.to_lean_payload()}) for ob in obligations if ob.overlap_ranges]
