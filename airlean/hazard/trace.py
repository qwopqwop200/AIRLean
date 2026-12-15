"""The ordering trace (`<rec>.jsonl.events.jsonl`, written by airlean/record/interpose.m; format
in docs/recording-format.md): one Trace per process image, with its command buffers, encoders,
GPU operations, barriers, fences, events and host synchronisation."""
from __future__ import annotations

import heapq
from collections import defaultdict
from dataclasses import dataclass, field
from itertools import groupby
from pathlib import Path
from typing import Optional

from ..dispatch import Dispatch
from ..errors import ToolError
from ..recording import icb_event_kept, icb_ranges, missing, read_lines

BARRIER_SCOPE_BUFFERS = 1          # MTLBarrierScopeBuffers
STATUS_ERROR = 5                    # MTLCommandBufferStatusError


def events_path(rec: str | Path) -> Path:
    return Path(str(rec) + ".events.jsonl")


@dataclass
class Op:
    """One GPU operation: a compute dispatch or a blit."""
    n: int                     # position in the per-process event order
    pid: int
    enc: int
    cb: int
    kind: str                  # 'dispatch' | 'copy' | 'fill'
    seq: Optional[int] = None  # dispatch sequence number (dispatch line)
    bufs: dict = field(default_factory=dict)    # uid -> buffer_id
    pso: dict = field(default_factory=dict)
    # blits: exact byte ranges
    reads: dict = field(default_factory=dict)   # uid -> [(lo, hi)]
    writes: dict = field(default_factory=dict)  # uid -> [(lo, hi)]
    value: Optional[int] = None
    icb_call: Optional[int] = None   # its executeCommandsInBuffer call (an indirect command)


@dataclass
class Trace:
    pid: int
    epoch: int = 0                                # process image (Dispatch.epoch)
    cbs: dict = field(default_factory=dict)       # cb -> info dict
    encs: dict = field(default_factory=dict)      # enc -> info dict
    ops: list = field(default_factory=list)
    buffers: dict = field(default_factory=dict)   # uid -> info dict
    fence_updates: dict = field(default_factory=lambda: defaultdict(list))  # fence -> [(n, enc)]
    fence_waits: list = field(default_factory=list)   # (n, enc, fence)
    signals: list = field(default_factory=list)       # (n, cb, event, value)
    waits: list = field(default_factory=list)         # (n, cb, event, value)
    host_events: list = field(default_factory=list)   # (n, event, value)
    host_signals: list = field(default_factory=list)  # (n, event, value): setSignaledValue:
    host_accesses: list = field(default_factory=list)  # guard mode traps (host.check_host_races)
    guard_efaults: list = field(default_factory=list)  # n of system calls the guard made fail
    lost: list = field(default_factory=list)          # runs of `n` missing (recording.missing)
    api: list = field(default_factory=list)           # (n, event): release / concurrent (apicheck)
    mtl4: bool = False        # the process created a Metal 4 command queue (its work is not traced)
    rec: Optional[str] = None  # the recording it was read from: hazardcheck reads the trace there

    def untracked(self, uid: int) -> bool:
        b = self.buffers.get(uid)
        return bool(b) and b.get("hazard") == "untracked"

    def queued(self, cb) -> Optional[int]:
        """Position of command buffer cb in its queue: its explicit enqueue, else its commit
        (None: never committed)."""
        c = self.cbs.get(cb) or {}
        return c.get("enqueue") if c.get("enqueue") is not None else c.get("commit")


def load_traces(path: str | Path, notes: Optional[list] = None, imgs: Optional[dict] = None) -> dict:
    """(pid, epoch) -> Trace from an events file (missing file: {}); read by airlean.recording,
    which refuses a corrupt line instead of skipping it (a skipped barrier would order nothing).
    An event without the fields its kind needs is refused the same way (ToolError).
    Trace.lost: the gaps in `n`, counted from 0 in an image with a meta start line (`imgs`:
    recording.meta_images); lines the recorder said it could not write are not gaps here."""
    try:
        return _load_traces(path, notes, imgs)
    except (KeyError, TypeError, ValueError, AttributeError, IndexError) as e:
        raise ToolError(f"corrupt recording: {path}: an event lacks a field or has one of the "
                        f"wrong type: {e!r}") from None


def _load_traces(path: str | Path, notes: Optional[list], imgs: Optional[dict]) -> dict:
    p = Path(path)
    if not p.exists():
        return {}
    rec = str(p)[:-len(".events.jsonl")] if p.name.endswith(".events.jsonl") else None
    evs = [e for _, e in read_lines(p, notes)]
    evs.sort(key=lambda e: (e.get("pid", 0), e.get("epoch", 0), e.get("n", 0)))
    ranges = icb_ranges(rec, notes) if rec else {}
    traces: dict = {}
    for e in evs:
        if not icb_event_kept(e, ranges):
            # a command of a call whose GPU-written range misses it, or not known to (its
            # events are counted in `n` below)
            k = (e.get("pid", 0), e.get("epoch", 0))
            traces.setdefault(k, Trace(*k, rec=rec))
            continue
        pid, k = e.get("pid", 0), (e.get("pid", 0), e.get("epoch", 0))
        t = traces.get(k)
        if t is None:
            t = traces[k] = Trace(*k, rec=rec)
        n, ev = e.get("n", 0), e.get("ev")
        if ev == "cb":
            t.cbs[e["cb"]] = dict(q=e.get("q", 0), unretained=e.get("unretained"), n=n, commit=None,
                                  enqueue=None, complete=None, status=None, error="", host=None,
                                  encs=[])
        elif ev == "enc":
            t.encs[e["enc"]] = dict(cb=e.get("cb", 0), kind=e.get("kind"), n=n, end=None,
                                    concurrent=bool(e.get("concurrent")), barriers=[],
                                    buf_barriers=[], res_barriers=defaultdict(list),
                                    updates=[], waits=[])
            t.cbs.setdefault(e.get("cb", 0), dict(q=0, n=n, commit=None, complete=None, status=None,
                                                 error="", host=None, encs=[]))["encs"].append(e["enc"])
        elif ev == "end":
            if e.get("enc") in t.encs:
                t.encs[e["enc"]]["end"] = n
        elif ev == "buffer":
            t.buffers[e["uid"]] = e
        elif ev == "dispatch":
            bufs = {int(u): bid for bid, u in (e.get("bufs") or []) if u}
            call = e.get("icb_call")
            if call is not None and not (type(call) is int and call >= 0):
                raise ValueError(f"icb_call {call!r}")
            t.ops.append(Op(n, pid, e.get("enc", 0), e.get("cb", 0), "dispatch", seq=e.get("seq"),
                            bufs=bufs, pso=e.get("pso") or {}, icb_call=call))
        elif ev == "blit":
            op = Op(n, pid, e.get("enc", 0), e.get("cb", 0), e.get("op", "copy"))
            dst = e.get("dst") or [None, 0]
            if dst[1]:
                op.bufs[int(dst[1])] = dst[0]
                op.writes[int(dst[1])] = [(e.get("dst_off", 0), e.get("dst_off", 0) + e.get("size", 0))]
            src = e.get("src")
            if src and src[1]:
                op.bufs[int(src[1])] = src[0]
                op.reads[int(src[1])] = [(e.get("src_off", 0), e.get("src_off", 0) + e.get("size", 0))]
            op.value = e.get("value")
            t.ops.append(op)
        elif ev == "barrier":
            enc = t.encs.get(e.get("enc"))
            if enc is not None:
                res = e.get("resources")
                scope = e.get("scope")
                enc["barriers"].append((n, scope,
                                        {int(u) for _b, u in res} if res is not None else None))
                if res is None and scope is not None and scope & BARRIER_SCOPE_BUFFERS:
                    enc["buf_barriers"].append(n)
                for _b, u in (res or ()):
                    enc["res_barriers"][int(u)].append(n)
        elif ev == "fence_update":
            t.fence_updates[e["fence"]].append((n, e.get("enc")))
            if e.get("enc") in t.encs:
                t.encs[e["enc"]]["updates"].append(e["fence"])
        elif ev == "fence_wait":
            t.fence_waits.append((n, e.get("enc"), e["fence"]))
            if e.get("enc") in t.encs:
                t.encs[e["enc"]]["waits"].append((n, e["fence"]))
        elif ev == "signal":
            t.signals.append((n, e.get("cb"), e.get("event"), e.get("value", 0)))
        elif ev == "wait":
            t.waits.append((n, e.get("cb"), e.get("event"), e.get("value", 0)))
        elif ev in ("commit", "enqueue"):
            c = t.cbs.get(e.get("cb"))
            if c is not None and c.get(ev) is None:
                c[ev] = n
        elif ev in ("complete", "host_wait"):
            c = t.cbs.get(e.get("cb"))
            if c is not None:
                if c["status"] is None or e.get("status") == STATUS_ERROR:
                    c["status"] = e.get("status")
                    c["error"] = e.get("error", "") or c["error"]
                    c["domain"] = e.get("domain", "")
                    c["code"] = e.get("code")
                key = "complete" if ev == "complete" else "host"
                if c[key] is None:
                    c[key] = n
        elif ev == "host_event":
            t.host_events.append((n, e.get("event"), e.get("value", 0)))
        elif ev == "host_signal":
            t.host_signals.append((n, e.get("event"), e.get("value", 0)))
        elif ev == "host_access":
            t.host_accesses.append(dict(n=n, uid=int(e["uid"]), off=int(e["off"]),
                                        write=bool(e["write"]), tid=e.get("tid"),
                                        cbs=[(int(cb), st) for cb, st in e.get("cbs") or ()]))
        elif ev == "guard_efault":
            t.guard_efaults.append(n)
        elif ev in ("release", "concurrent"):
            t.api.append((n, e))
        elif ev == "mtl4":
            t.mtl4 = True
    for k, grp in groupby(evs, key=lambda e: (e.get("pid", 0), e.get("epoch", 0))):
        im = (imgs or {}).get(k) or dict(starts=0, lost_n=set())
        traces[k].lost = missing(heapq.merge((e.get("n", 0) for e in grp), sorted(im["lost_n"])),
                                 0 if im["starts"] == 1 else None)
    return traces


def _opname(op: Op, d: Optional[Dispatch]) -> str:
    if op.kind == "dispatch":
        return f"{d.kernel if d else '?'} (seq {op.seq})"
    return f"blit {op.kind}"
