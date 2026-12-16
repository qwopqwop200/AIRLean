"""gpu-error candidates: command buffers that completed with MTLCommandBufferStatusError. Their
tiers are Lean's (hazard.lean.decide, HazardRules.gpuErrorTier)."""
from __future__ import annotations

from collections import defaultdict

from ..dispatch import SUSPECT, Finding
from .trace import STATUS_ERROR, Trace, _opname

# MTLCommandBufferError codes the program itself causes: PageFault (3), InvalidResource (9),
# Memoryless (10), StackOverflow (12) (HazardRules.programCodes). Every other code (Internal,
# Timeout, AccessRevoked, NotPermitted, OutOfMemory, unknown or missing) can come from the
# machine's state or the driver.
_PROGRAM_ERROR_CODES = {3, 9, 10, 12}
# MTLCommandBufferError code -> readable error class (Apple's MTLCommandBuffer.h)
_ERROR_CLASSES = {0: "none", 1: "internal", 2: "timeout", 3: "page fault", 4: "access revoked",
                  7: "not permitted", 8: "out of memory", 9: "invalid resource",
                  10: "memoryless", 11: "device removed", 12: "stack overflow"}


def _error_class(c: dict) -> str:
    """Readable class of a failed command buffer's error, e.g. "page fault"; "unknown class"
    for a code outside MTLCommandBufferErrorDomain or not in Apple's list."""
    if c.get("domain") in ("MTLCommandBufferErrorDomain", "", None):
        cls = _ERROR_CLASSES.get(c.get("code"))
        if cls:
            return cls
    return "unknown class"


_ENCODER_STATES = {0: "unknown", 1: "completed", 2: "faulted", 3: "affected", 4: "pending"}


def _attributed_dispatches(c: dict, ops: list, dmap: dict, pid: int, epoch: int) -> list[dict]:
    """Map Metal `MTLCommandBufferEncoderInfoErrorKey` entries (opt-in
    `MTLREC_GPU_ERROR_STATUS=1`) to the recorded dispatch(es) in `ops`. Evidence only: never
    changes a finding's tier."""
    infos = c.get("encoder_info") or []
    if not infos:
        return []
    dispatch_by_seq = {op.seq: op for op in ops if op.kind == "dispatch"}
    dispatches_by_enc = defaultdict(list)
    for op in ops:
        if op.kind == "dispatch":
            dispatches_by_enc[op.enc].append(op)

    faulted: list[dict] = []
    affected: list[dict] = []
    seen: set[int] = set()
    for info in infos:
        st = info.get("state")
        if st not in (2, 3):  # MTLCommandEncoderErrorStateFaulted (2) or Affected (3)
            continue
        state_name = _ENCODER_STATES.get(st, str(st))
        label = str(info.get("label") or "")
        signposts = info.get("signposts") or []
        matched_seqs: list[int] = []
        for sp in signposts:
            if isinstance(sp, str) and sp.startswith("airlean:seq:"):
                try:
                    s = int(sp.split(":")[-1])
                except ValueError:
                    continue
                if s in dispatch_by_seq:
                    matched_seqs.append(s)
        if not matched_seqs and label.startswith("airlean:enc:"):
            try:
                eid = int(label.split(":")[-1])
            except ValueError:
                eid = None
            if eid is not None:
                matched_seqs = [op.seq for op in dispatches_by_enc.get(eid, ())]
        target = faulted if st == 2 else affected
        for s in matched_seqs:
            if s in seen:
                continue
            seen.add(s)
            d = dmap.get((pid, epoch, s))
            target.append({
                "seq": s,
                "kernel": d.kernel if d is not None else "",
                "encoder": dispatch_by_seq[s].enc,
                "state": state_name,
                "label": label,
            })
    return faulted or affected


def check_gpu_errors(t: Trace, dmap: dict) -> list:
    out = []
    ops_by_cb = defaultdict(list)
    for op in t.ops:
        ops_by_cb[op.cb].append(op)
    for cb, c in t.cbs.items():
        if c.get("status") != STATUS_ERROR:
            continue
        ops = ops_by_cb.get(cb, [])
        uids = {u for op in ops for u in op.bufs}
        fail_n = min(x for x in (c.get("complete"), c.get("host")) if x is not None)
        later = [op for op in t.ops if op.n > fail_n and op.cb != cb and uids & set(op.bufs)]
        ds = [dmap.get((t.pid, t.epoch, op.seq)) for op in ops if op.kind == "dispatch"]
        attrib = _attributed_dispatches(c, ops, dmap, t.pid, t.epoch)
        # name a kernel only when it is the only one in the failed command buffer: with several,
        # the error does not say which one faulted (attributed dispatches are evidence only)
        kerns = sorted({d.kernel for d in ds if d is not None})
        kern = kerns[0] if len(kerns) == 1 else "<command buffer>"
        used = ""
        if attrib:
            names = ", ".join(f"seq {a['seq']} ({a['kernel'] or '?'}, {a['state']})" for a in attrib[:3])
            used += f"; EncoderExecutionStatus attributes failure to {names}"
        if later:
            dl = dmap.get((t.pid, t.epoch, later[0].seq)) if later[0].kind == "dispatch" else None
            used += (f"; the program then encoded {len(later)} more GPU operation(s) on the same "
                     f"buffers, first {_opname(later[0], dl)}")
        # the same number in another error domain means something else
        env = (c.get("code") not in _PROGRAM_ERROR_CODES
               or c.get("domain") not in ("MTLCommandBufferErrorDomain", "", None))
        cls = _error_class(c)
        if env:
            used += "; this error code can be caused by machine load, memory pressure or the driver"
        origin_d = (dmap.get((t.pid, t.epoch, attrib[0]["seq"])) if attrib else None) or next(
            (d for d in ds if d is not None), None)
        det = dict(source="hazard-gpu-error", cb=cb, pid=t.pid, epoch=t.epoch, error=c.get("error"),
                   error_code=c.get("code"), error_class=cls, later_ops=len(later),
                   code=f"cb-error:{kern}:{c.get('code')}", rule="gpu-error")
        if attrib:
            det["attributed_dispatches"] = attrib
        if c.get("encoder_info"):
            det["encoder_info"] = c["encoder_info"]
        out.append(Finding(
            kind="gpu-error", tier=SUSPECT, kernel=kern,
            message=(f"command buffer {cb} failed on the GPU (status Error: {c.get('error') or '?'}, "
                     f"{c.get('domain', '')} code {c.get('code')}, {cls}); it held "
                     f"{len([o for o in ops if o.kind == 'dispatch'])} dispatch(es): "
                     f"{', '.join(sorted({d.kernel for d in ds if d is not None})[:5])}{used}"),
            dispatch_origin=origin_d.origin if origin_d is not None else "",
            details=det,
            obs=dict(gpu_error=[cb, c.get("code") if isinstance(c.get("code"), int) else None,
                                c.get("domain") in ("MTLCommandBufferErrorDomain", "", None)])))
    return out
