"""gpu-error candidates backed by compiled Lean (`hazardextcmd classify_gpu_errors` & `hazardcheck`)."""
from __future__ import annotations

from airlean.lean import corecmd

from ..dispatch import SUSPECT, Finding
from .trace import STATUS_ERROR, Trace, _opname

_PROGRAM_ERROR_CODES = {3, 9, 10, 12}


def _error_class(c: dict) -> str:
    code = c.get("code")
    return str(corecmd.ask("hazardextcmd", "classify_gpu_errors", cb=0,
                           code=code if isinstance(code, int) and code >= 0 else None,
                           domain=str(c.get("domain") or ""), later_ops=0)["error_class"])


def check_gpu_errors(t: Trace, dmap: dict) -> list:
    if not any(c.get("status") == STATUS_ERROR for c in t.cbs.values()):
        return []
    evs = [{"ev": "cb", "n": int(c.get("n") or 0), "cb": int(cb), "q": int(c.get("q") or 0)}
           for cb, c in t.cbs.items()]
    evs += [{"ev": ev, "n": int(c[k]), "cb": int(cb), "status": c.get("status"), "error": str(c.get("error") or ""),
             "domain": str(c.get("domain") or ""), "encoder_info": c.get("encoder_info") or [],
             "code": c.get("code") if isinstance(c.get("code"), int) and c.get("code") >= 0 else None}
            for cb, c in t.cbs.items()
            for k, ev in (("complete", "complete"), ("host", "host_wait")) if c.get(k) is not None]
    evs += [{"ev": "dispatch", "n": o.n, "cb": o.cb, "enc": o.enc, "seq": o.seq,
             "bufs": [[str(b or ""), int(u)] for u, b in o.bufs.items()]} if o.kind == "dispatch" else
            {"ev": "blit", "n": o.n, "cb": o.cb, "enc": o.enc, "op": o.kind,
             **{k: [str(b or ""), int(u)] for k, (u, b) in zip(("dst", "src"), o.bufs.items())}} for o in t.ops]
    kmap = {str(o.seq): d.kernel for o in t.ops
            if o.kind == "dispatch" and o.seq is not None and (d := dmap.get((t.pid, t.epoch, o.seq))) is not None}
    out = []
    for r in corecmd.ask("hazardextcmd", "classify_gpu_errors", events=evs, kernel_by_seq=kmap)["errors"]:
        cb, kern, cls, attrib = r["cb"], r["kernel"], r["error_class"], r["attributed_dispatches"]
        c, ops = t.cbs[cb], [op for op in t.ops if op.cb == cb]
        uids = {u for op in ops for u in op.bufs}
        fail_n = min(x for x in (c.get("complete"), c.get("host")) if x is not None)
        used = ("; EncoderExecutionStatus attributes failure to " + ", ".join(
            f"seq {a['seq']} ({a['kernel'] or '?'}, {a['state']})" for a in attrib[:3]) if attrib else "")
        if r["later_ops"]:
            first = next((op for op in t.ops if op.n > fail_n and op.cb != cb and uids & set(op.bufs)), None)
            dl = dmap.get((t.pid, t.epoch, first.seq)) if first and first.kind == "dispatch" else None
            used += (f"; the program then encoded {r['later_ops']} more GPU operation(s) on the same buffers"
                     + (f", first {_opname(first, dl)}" if first else ""))
        if not r["program_caused"]:
            used += "; this error code can be caused by machine load, memory pressure or the driver"
        ds = [dmap.get((t.pid, t.epoch, op.seq)) for op in ops if op.kind == "dispatch"]
        origin_d = ((dmap.get((t.pid, t.epoch, attrib[0]["seq"])) if attrib else None)
                    or next((d for d in ds if d), None))
        det = dict(source="hazard-gpu-error", cb=cb, pid=t.pid, epoch=t.epoch, error=c.get("error"),
                   error_code=c.get("code"), error_class=cls, later_ops=r["later_ops"],
                   code=f"cb-error:{kern}:{c.get('code')}", rule="gpu-error",
                   **({"attributed_dispatches": attrib} if attrib else {}),
                   **({"encoder_info": c["encoder_info"]} if c.get("encoder_info") else {}))
        out.append(Finding(
            kind="gpu-error", tier=SUSPECT, kernel=kern, dispatch_origin=origin_d.origin if origin_d else "",
            details=det,
            message=(f"command buffer {cb} failed on the GPU (status Error: {c.get('error') or '?'}, "
                     f"{c.get('domain', '')} code {c.get('code')}, {cls}); it held {r['dispatch_count']} "
                     f"dispatch(es): {', '.join(r['kernels'][:5])}{used}"),
            obs=dict(gpu_error=[cb, c.get("code") if isinstance(c.get("code"), int) else None, r["domain_ok"]])))
    return out
