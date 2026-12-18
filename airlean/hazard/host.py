"""host-race findings (preview): the CPU touched the contents of a buffer that a
committed, not yet completed command buffer uses on the GPU, and nothing the program did orders
the two.

Input: the guard mode's events (docs/recording-format.md, "Guard mode"). At each commit the
recorder protects the CPU pages of the command buffer's CPU-visible buffers; the first CPU
access to such a page (per flight) traps and is written as a `host_access` event {uid, off,
write, tid, cbs: [[cb, status], ...]}: the buffer, the byte offset of the faulting address in
it, read or write (ESR WnR), the thread, and the command buffers whose buffers cover that page
with their status read in the signal handler. A system call that failed with EFAULT on a
protected page is a `guard_efault` event: the run's behaviour may have changed.

A trap is checked against every GPU operation of each command buffer it names that binds the
buffer. Lean decides (hazard.lean, HazardRules.hostTier, docs/lean.md "Inter-dispatch rules"):
first which of them may race at all from the trace (the command buffer was committed before
the trap and had not completed by then: status Committed or Scheduled, no completion or host
wait of it, or of a command buffer committed after it to the same queue, before the trap; the
operation is not ordered before the CPU by a shared event the program saw; the buffer is not
the fence word of an MLX fence kernel), then, from the operation's access set, the tier: no
finding when a complete, exact access set misses the trapped byte (CPU write: a GPU read or
write; CPU read: a GPU write; the trap was a neighbour on the same page).

Tiers (zero false positives):
  DEFINITE  a CPU read of a byte a dispatch writes, exactly (untainted), with a written value
            known to differ from the byte before the dispatch: the CPU read either value
            depending on timing. Never when the command buffer waits for or signals an event,
            a command buffer ahead of it in its queue (or of unknown queue) waits for one, the
            kernel may hand data to the CPU through memory (atomics, fences, coherent or
            volatile accesses: a flag the CPU polls, as MLX's fence_update), the process runs
            MLX fast-synch fence kernels, or a system call failed under the guard.
  SUSPECT   every other conflict: a CPU write (the value it wrote is not recorded, so it may
            be the value already there), a blit, an unknown or tainted access set, a status
            the handler could not read.
Only the first access per page per flight is seen, so a run shows a subset of the races.
"""
from __future__ import annotations

import tempfile
from collections import defaultdict
from pathlib import Path
from typing import Optional

from ..dispatch import SUSPECT, Dispatch, Finding
from . import lean
from .bindings import host_sync
from .access import Access, _blit_access, _input_bytes, _lru, access_sets, write_side
from .races import _binding_of, _cached
from .trace import Op, Trace, _opname

IN_FLIGHT = {2: "committed", 3: "scheduled"}    # MTLCommandBufferStatus values before completion


def check_host_races(t: Trace, dmap: dict, *, sem: bool = True, time_limit: float = 60.0,
                     full=None) -> list:
    """host-race candidates for one process: one per (trap, operation) that Lean says may race
    (lean.host_open), with the observations of its tier; Lean keeps the strongest per
    (operation, binding, CPU read or write). full: as for races.check_races."""
    if not t.host_accesses:
        return []
    full = _cached(full)
    sets = _lru(lambda d: access_sets(full(d), time_limit=time_limit), 24) if sem else None
    ops_by_cb = defaultdict(list)
    for op in t.ops:
        ops_by_cb[op.cb].append(op)
    traps = [(h, cb, status, op) for h in t.host_accesses for cb, status in h.get("cbs") or ()
             for op in ops_by_cb.get(cb, ()) if int(h["uid"]) in op.bufs]
    open_ = lean.host_open(t, dmap, [(h["n"], op, cb, status, int(h["uid"]), int(h["off"]), bool(h.get("write")))
                                     for h, cb, status, op in traps])
    out = []
    for (h, cb, status, op), ok in zip(traps, open_):
        if not ok:
            continue
        uid, off, write = int(h["uid"]), int(h["off"]), bool(h["write"])
        d = dmap.get((t.pid, t.epoch, op.seq)) if op.kind == "dispatch" else None
        acc = (_blit_access(op, op.bufs[uid], uid) if op.kind != "dispatch" else
               sets(d) if sets and d is not None else None)
        out.append(_finding(t, h, op, uid, off, write, cb, status, d, acc, full))
    return out


def _finding(t: Trace, h: dict, op: Op, uid: int, off: int, write: bool, cb: int,
             status: Optional[int], d: Optional[Dispatch], acc: Optional[Access], full) -> Finding:
    """The candidate of a trap and an operation, with the observations HazardRules.hostTier
    decides from (their defaults are the values that make no DEFINITE); those of the access set
    at the trapped byte are Lean's (hazardcheck `host_obs`)."""
    bid = op.bufs[uid]
    o = dict(hit=2, exact_set=False, complete=False, fin=0, fin_s=0, inp=0, in_v=0, sync=True)
    x = None
    if acc is not None:
        with tempfile.TemporaryDirectory(prefix="airlean-hz-") as tmp:
            x = lean.host_obs(write_side(Path(tmp) / "s", acc, bid), off, write)
    if x is None:
        why = (acc.error if acc is not None and acc.error else "kernel not analysed")
        return _make(t, h, op, bid, off, write, cb, status, d, "access", f"access set unknown ({why})", o)
    o.update(hit=x["hit"], exact_set=x["exact_set"])
    if not x["hit"]:
        known = (f"{acc.tgs[0]} of {acc.tgs[1]} threadgroups ran" if not acc.complete else
                 "some addresses depend on bytes the recording does not hold")
        return _make(t, h, op, bid, off, write, cb, status, d, "access",
                     f"no conflicting GPU access to byte {off} among those the interpreter saw, "
                     f"but they are not all known ({known})", o)
    if d is not None and not write:
        _values(d, x, bid, off, full, o)
    return _make(t, h, op, bid, off, write, cb, status, d, "write" if x["w"] else "read",
                 "" if x["hit"] == 1 else "the GPU's address depends on unknown data", o)


def _values(d: Dispatch, x: dict, bid: str, off: int, full, o: dict) -> None:
    """o with the value dispatch d wrote to byte off (Lean's `host_obs` x), the byte before it,
    and whether its kernel may hand data to the CPU through memory."""
    o.update(complete=x["complete"], fin=x["fin"], fin_s=x["fin_s"])
    data, valid = _input_bytes(full(d), bid, off + 1)
    if off < len(valid) and valid[off] == 1:
        o.update(inp=int(data[off]), in_v=1)
    o["sync"] = _host_sync(d)


def _host_sync(d: Dispatch) -> bool:
    """The kernel uses atomics, fences, or coherent or volatile memory accesses: it may hand data
    to the CPU through a flag the CPU polls (Lean's AIR fact, bindings.host_sync). Unknown -> True."""
    return host_sync(d)


def _make(t: Trace, h: dict, op: Op, bid: str, off: int, write: bool, cb: int, status, d,
          gpu: str, why: str, o: dict) -> Finding:
    cpu = "write" if write else "read"
    binding = _binding_of(d, bid) or "blit"
    st = IN_FLIGHT.get(status, f"status {status}" if status is not None else "status unknown")
    msg = (f"the CPU {'wrote' if write else 'read'} byte {off} of MTLBuffer {bid}"
           f"{' (thread %s)' % h['tid'] if h.get('tid') is not None else ''} while command buffer "
           f"{cb} ({st}), which {'accesses' if gpu == 'access' else gpu + 's'} it in "
           f"{_opname(op, d)} ({binding}), had not completed; nothing the program did orders them")
    if why:
        msg += f" [{why}]"
    kern = d.kernel if d else "<blit>"
    return Finding(kind="host-race", tier=SUSPECT, kernel=kern, message=msg,
                   dispatch_origin=d.origin if d else "", address=f"{bid} [{off}, {off + 1})",
                   details=dict(source="hazard-host", pid=t.pid, epoch=t.epoch, cb=cb, seq=op.seq,
                                op=op.kind, buffer=bid, binding=binding, offset=off, cpu=cpu,
                                gpu=gpu, status=status, tid=h.get("tid"),
                                code=f"host-race:{kern}:{binding}:{cpu}", rule="host-race"),
                   obs=dict(host=[h["n"], op.n, cb, status, write, op.kind == "dispatch" and d is not None,
                                  o["hit"], o["exact_set"], o["complete"], o["fin"], o["fin_s"],
                                  o["inp"], o["in_v"], o["sync"], int(h["uid"]), off],
                            shape=(_opname(op, d).split(" (")[0], binding, write)))
