"""launch-limit candidates backed by compiled Lean (`hazardextcmd` & `hazardcheck`)."""
from __future__ import annotations

from airlean.hazard.assumptions import MAX_THREADS_PER_THREADGROUP as DEVICE_MAX_THREADS
from airlean.hazard.assumptions import TG_MEMORY_API_LIMIT as DEVICE_MAX_TG_MEMORY
from airlean.hazard.assumptions import TG_MEMORY_WORKS as M4_TG_MEMORY_WORKS
from airlean.hazard.assumptions import hazard_assumptions
from airlean.lean import corecmd

from ..dispatch import SUSPECT, Dispatch, Finding
from .bindings import declared_tg
from .trace import Trace


def _profile_tg_works(t: Trace) -> int:
    ks, build = ("gpu_family", "macos", "macos_build", "gpu"), None
    if t.rec is not None:
        from airlean.record.reader import iter_meta
        cands = [(m.get("pid", 0) == t.pid and m.get("epoch", 0) == t.epoch,
                  tuple(str(m["env"].get(k) or "") for k in ks))
                 for m in iter_meta(t.rec, [])
                 if m.get("phase") == "start" and isinstance(m.get("env"), dict) and any(m["env"].get(k) for k in ks)]
        build = next((c for exact, c in cands if exact), cands[0][1] if cands else None)
    if build is None:
        from airlean.tools import doctor
        build = doctor.current_build()
    return (int(hazard_assumptions(**dict(zip(ks, build)))["summary"]["tg_memory_works"])
            if build else M4_TG_MEMORY_WORKS)


def check_launch_limits(t: Trace, dmap: dict) -> list:
    tg_works = _profile_tg_works(t)
    by_op = {(op.n, d.seq): (d, launch_row(op, d, tg_works=tg_works)) for op in t.ops
             if op.kind == "dispatch" and (d := dmap.get((t.pid, t.epoch, op.seq))) is not None}
    if not by_op:
        return []
    rows = [{"kernel": d.kernel, "seq": d.seq, "op_n": op_n, "tpt": obs[0], "max_threads": obs[1], "grid": [1, 1, 1],
             "dispatch_kind": d.dispatch_kind, "static_tg": obs[3], "dynamic_tg": obs[4], "tg_limit": tg_works}
            for (op_n, _), (d, obs) in by_op.items()]
    out, seen = [], set()
    for v in corecmd.ask("hazardextcmd", "check_launch_limits", launches=rows, tg_works=tg_works)["violations"]:
        if (rule := v["rule"]) not in ("launch-threads", "launch-tg-memory"):
            continue
        d, obs = by_op[(v["op_n"], v["seq"])]
        tpt, mx, is_grid, static, dyn = obs[:5]
        if rule == "launch-threads":
            key, part, shape = (d.kernel, 0, tuple(tpt), mx, is_grid), 0, (d.kernel, tuple(tpt), mx)
            which = (f"the pipeline's maxTotalThreadsPerThreadgroup ({mx})" if mx and mx <= DEVICE_MAX_THREADS
                     else f"the device limit ({DEVICE_MAX_THREADS})")
            msg = (f"{v['observed']} threads per threadgroup {tuple(tpt)} exceed {which}; MEASURED on validated "
                   f"Apple GPU profiles: such a dispatch is skipped silently (no thread runs, no error)")
            details = dict(source="hazard-launch", rule="launch-threads", seq=d.seq, pid=t.pid, epoch=t.epoch,
                           tpt=tpt, max_threads=mx, what="threads-per-threadgroup")
        else:
            total = static + (dyn or 0)
            key, part, shape = (d.kernel, 1, total), 1, (d.kernel, "tgmem", total)
            msg = (f"threadgroup memory {static} static + {dyn} dynamic = {total} bytes exceeds "
                   f"maxThreadgroupMemoryLength ({DEVICE_MAX_TG_MEMORY}); MEASURED on validated Apple GPU profiles: "
                   f"up to {tg_works // 1024} KiB still works (a portability violation), bytes past it are not kept")
            details = dict(source="hazard-launch", rule="launch-tg-memory", seq=d.seq, pid=t.pid, epoch=t.epoch,
                           static=static, dynamic=dyn, what="threadgroup-memory",
                           **({"tg_limit": tg_works} if tg_works < M4_TG_MEMORY_WORKS else {}))
        if key not in seen:
            seen.add(key)
            out.append(Finding(
                kind="launch-limit", tier=SUSPECT, kernel=d.kernel, dispatch_origin=d.origin, message=msg,
                details=details, obs=dict(launch=obs, part=part, shape=shape)))
    return out


def launch_row(op, d: Dispatch, *, tg_works: int | None = None) -> list:
    static = int(op.pso.get("static_tg") or 0)
    row = [(list(d.threads_per_threadgroup) + [1, 1, 1])[:3], int(op.pso.get("max_threads") or 0),
           d.dispatch_kind in ("threads", "threadgroups"), static, _declared_tg_memory(d, static), op.n]
    return [*row, int(tg_works)] if tg_works is not None and tg_works < M4_TG_MEMORY_WORKS else row


def _declared_tg_memory(d: Dispatch, static: int) -> int | None:
    tm = d.threadgroup_memory or {}
    every = sum(int(v) for v in tm.values())
    return every if static + every <= DEVICE_MAX_TG_MEMORY else (
        None if (idx := declared_tg(d)) is None else sum(int(v) for i, v in tm.items() if int(i) in idx))
