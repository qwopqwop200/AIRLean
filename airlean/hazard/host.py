"""host-race findings (preview): guard-mode CPU trap candidates decided by Lean (`hazardcheck`)."""
from __future__ import annotations

import tempfile
from collections import defaultdict
from pathlib import Path

from ..dispatch import SUSPECT, Dispatch, Finding
from . import lean
from .access import Access, _blit_access, _input_bytes, _lru, access_sets, write_side
from .bindings import host_sync
from .races import _binding_of, _cached
from .trace import Op, Trace, _opname

IN_FLIGHT = {2: "committed", 3: "scheduled"}
_host_sync = lambda d: host_sync(d)


def check_host_races(t: Trace, dmap: dict, *, sem: bool = True, time_limit: float = 60.0, full=None) -> list:
    if not t.host_accesses:
        return []
    full, ops_by_cb = _cached(full), defaultdict(list)
    sets = _lru(lambda d: access_sets(full(d), time_limit=time_limit), 24) if sem else None
    for op in t.ops:
        ops_by_cb[op.cb].append(op)
    traps = [(h, cb, st, op) for h in t.host_accesses for cb, st in h.get("cbs") or ()
             for op in ops_by_cb.get(cb, ()) if int(h["uid"]) in op.bufs]
    open_ = lean.host_open(t, dmap, [(h["n"], op, cb, st, int(h["uid"]), int(h["off"]), bool(h.get("write")))
                                     for h, cb, st, op in traps])
    return [_finding(t, h, op, int(h["uid"]), int(h["off"]), bool(h["write"]), cb, st,
                     d := (dmap.get((t.pid, t.epoch, op.seq)) if op.kind == "dispatch" else None),
                     _blit_access(op, op.bufs[int(h["uid"])], int(h["uid"])) if op.kind != "dispatch"
                     else (sets(d) if sets and d is not None else None), full)
            for (h, cb, st, op), ok in zip(traps, open_) if ok]


def _finding(t: Trace, h: dict, op: Op, uid: int, off: int, write: bool, cb: int,
             status: int | None, d: Dispatch | None, acc: Access | None, full) -> Finding:
    bid, x = op.bufs[uid], None
    o = dict(hit=2, exact_set=False, complete=False, fin=0, fin_s=0, inp=0, in_v=0, sync=True)
    if acc is not None:
        with tempfile.TemporaryDirectory(prefix="airlean-hz-") as tmp:
            x = lean.host_obs(write_side(Path(tmp) / "s", acc, bid), off, write)
    if x is None:
        gpu, why = "access", f"access set unknown ({acc.error if acc and acc.error else 'kernel not analysed'})"
    elif not x["hit"]:
        o.update(hit=0, exact_set=x["exact_set"])
        known = (f"{acc.tgs[0]} of {acc.tgs[1]} threadgroups ran" if not acc.complete
                 else "some addresses depend on bytes the recording does not hold")
        gpu, why = "access", (f"no conflicting GPU access to byte {off} among those the interpreter saw, "
                              f"but they are not all known ({known})")
    else:
        o.update(hit=x["hit"], exact_set=x["exact_set"])
        if d is not None and not write:
            o.update(complete=x["complete"], fin=x["fin"], fin_s=x["fin_s"], sync=_host_sync(d))
            data, valid = _input_bytes(full(d), bid, off + 1)
            if off < len(valid) and valid[off] == 1:
                o.update(inp=int(data[off]), in_v=1)
        gpu = "write" if x["w"] else "read"
        why = "" if x["hit"] == 1 else "the GPU's address depends on unknown data"
    cpu, binding, kern = ("write" if write else "read"), (_binding_of(d, bid) or "blit"), (d.kernel if d else "<blit>")
    st = IN_FLIGHT.get(status, f"status {status}" if status is not None else "status unknown")
    msg = (f"the CPU {'wrote' if write else 'read'} byte {off} of MTLBuffer {bid}"
           f"{' (thread %s)' % h['tid'] if h.get('tid') is not None else ''} while command buffer {cb} ({st}), "
           f"which {'accesses' if gpu == 'access' else gpu + 's'} it in {_opname(op, d)} ({binding}), "
           f"had not completed; nothing the program did orders them" + (f" [{why}]" if why else ""))
    return Finding(
        kind="host-race", tier=SUSPECT, kernel=kern, message=msg, dispatch_origin=d.origin if d else "",
        address=f"{bid} [{off}, {off + 1})",
        details=dict(source="hazard-host", pid=t.pid, epoch=t.epoch, cb=cb, seq=op.seq, op=op.kind, buffer=bid,
                     binding=binding, offset=off, cpu=cpu, gpu=gpu, status=status, tid=h.get("tid"),
                     code=f"host-race:{kern}:{binding}:{cpu}", rule="host-race"),
        obs=dict(host=[h["n"], op.n, cb, status, write, op.kind == "dispatch" and d is not None,
                       o["hit"], o["exact_set"], o["complete"], o["fin"], o["fin_s"],
                       o["inp"], o["in_v"], o["sync"], int(h["uid"]), off],
                 shape=(_opname(op, d).split(" (")[0], binding, write)))
