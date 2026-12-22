"""launch-limit candidates from pipeline limits: threads per threadgroup and threadgroup memory.
Their tiers are Lean's (hazard.lean.decide, HazardRules.Launch)."""
from __future__ import annotations

# MEASURED / DOCUMENTED (airlean/hazard/assumptions.py, airlean/hw/profiles/, docs/apple-gpu.md 6):
# threads per threadgroup, the API's threadgroup memory limit, and the measured working ceiling
from airlean.hazard.assumptions import MAX_THREADS_PER_THREADGROUP as DEVICE_MAX_THREADS
from airlean.hazard.assumptions import TG_MEMORY_API_LIMIT as DEVICE_MAX_TG_MEMORY
from airlean.hazard.assumptions import TG_MEMORY_WORKS as M4_TG_MEMORY_WORKS

from ..dispatch import SUSPECT, Dispatch, Finding
from .bindings import declared_tg
from .trace import Trace


def _profile_tg_works(t: Trace) -> int:
    """Working threadgroup memory ceiling for the recording's (or host's) validated hardware
    profile (49152 on M1/M2, 65536 on M4 Pro / M6 / unprofiled builds)."""
    from airlean.hw.registry import profile_for
    build = None
    fallback = None
    if t.rec is not None:
        from airlean.record.reader import iter_meta
        for m in iter_meta(t.rec, []):
            e = m.get("env") if m.get("phase") == "start" else None
            if isinstance(e, dict) and (e.get("gpu_family") or e.get("macos") or e.get("macos_build") or e.get("gpu")):
                cand = (
                    str(e.get("gpu_family") or ""),
                    str(e.get("macos") or ""),
                    str(e.get("macos_build") or ""),
                    str(e.get("gpu") or ""),
                )
                if (m.get("pid", 0), m.get("epoch", 0)) == (t.pid, t.epoch):
                    build = cand
                    break
                if fallback is None:
                    fallback = cand
    if build is None:
        build = fallback
    if build is None:
        from airlean.tools import doctor
        build = doctor.current_build()
    prof = profile_for(*build) if build else None
    if prof is not None and "launch-tg-memory" in prof.verified_rules:
        return int(prof.limits.tg_memory_works)
    return M4_TG_MEMORY_WORKS


def check_launch_limits(t: Trace, dmap: dict) -> list:
    """Two candidates per launch shape (threads per threadgroup, part 0; threadgroup memory,
    part 1, when its dynamic part is known): Lean finds a finding in few of them."""
    tg_works = _profile_tg_works(t)
    out, seen = [], set()
    for op in t.ops:
        if op.kind != "dispatch":
            continue
        d = dmap.get((t.pid, t.epoch, op.seq))
        if d is None:
            continue
        obs = launch_row(op, d, tg_works=tg_works)
        tpt, mx, _grid, static, dyn, _n = obs[:6]
        nthreads = tpt[0] * tpt[1] * tpt[2]
        key = (d.kernel, 0, tuple(tpt), mx, obs[2])
        if key not in seen:
            seen.add(key)
            which = (f"the pipeline's maxTotalThreadsPerThreadgroup ({mx})" if mx and mx <= DEVICE_MAX_THREADS
                     else f"the device limit ({DEVICE_MAX_THREADS})")
            out.append(Finding(
                kind="launch-limit", tier=SUSPECT, kernel=d.kernel,
                message=(f"{nthreads} threads per threadgroup {tuple(tpt)} exceed {which}; MEASURED "
                         f"on validated Apple GPU profiles: such a dispatch is skipped silently "
                         f"(no thread runs, the command buffer completes without error)"),
                dispatch_origin=d.origin,
                details=dict(source="hazard-launch", rule="launch-threads", seq=d.seq, pid=t.pid,
                             epoch=t.epoch, tpt=tpt, max_threads=mx, what="threads-per-threadgroup"),
                obs=dict(launch=obs, part=0, shape=(d.kernel, tuple(tpt), mx))))
        if dyn is None:
            continue
        total = static + dyn
        key = (d.kernel, 1, total)
        if key not in seen:
            seen.add(key)
            det = dict(source="hazard-launch", rule="launch-tg-memory", seq=d.seq, pid=t.pid,
                       epoch=t.epoch, static=static, dynamic=dyn, what="threadgroup-memory")
            if tg_works < M4_TG_MEMORY_WORKS:
                det["tg_limit"] = tg_works
            out.append(Finding(
                kind="launch-limit", tier=SUSPECT, kernel=d.kernel,
                message=(f"threadgroup memory {static} static + {dyn} dynamic = {total} bytes exceeds "
                         f"maxThreadgroupMemoryLength ({DEVICE_MAX_TG_MEMORY}); MEASURED on validated "
                         f"Apple GPU profiles: up to {tg_works // 1024} KiB still works "
                         f"(a portability violation), bytes past it are not kept (wrong results, no error)"),
                dispatch_origin=d.origin,
                details=det,
                obs=dict(launch=obs, part=1, shape=(d.kernel, "tgmem", total))))
    return out


def launch_row(op, d: Dispatch, *, tg_works: int | None = None) -> list:
    """HazardRules.Launch of dispatch d (operation op): threads per threadgroup, the pipeline's
    maximum, a grid dispatch, static and dynamic threadgroup memory; then op's `n`, where Lean
    reads the others from the recording (lean/AIRLean/Rec/Observe.lean, `launchRow`). Optional
    7th element carries the hardware profile's `tg_memory_works` when below 64 KiB."""
    static = int(op.pso.get("static_tg") or 0)
    row = [(list(d.threads_per_threadgroup) + [1, 1, 1])[:3], int(op.pso.get("max_threads") or 0),
           d.dispatch_kind in ("threads", "threadgroups"), static, _declared_tg_memory(d, static), op.n]
    if tg_works is not None and tg_works < M4_TG_MEMORY_WORKS:
        row.append(int(tg_works))
    return row


def _declared_tg_memory(d: Dispatch, static: int) -> int | None:
    """Sum of the dynamic threadgroup memory lengths of the threadgroup arguments the kernel
    declares (Metal keeps lengths set for other indices as encoder state; Lean's AIR fact,
    bindings.declared_tg). None = unknown. The AIR is read only when all the lengths with
    `static` bytes would exceed the limit."""
    tm = d.threadgroup_memory or {}
    every = sum(int(v) for v in tm.values())
    if static + every <= DEVICE_MAX_TG_MEMORY:
        return every
    idx = declared_tg(d)
    if idx is None:
        return None
    return sum(int(v) for i, v in tm.items() if int(i) in idx)
