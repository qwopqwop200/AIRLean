"""Analyse recorded dispatches with both stages and merge the findings.

Stage A (airlean.gpu.check): replay on the real GPU under Metal shader validation, chaining
outputs of earlier dispatches of the same command buffer into later ones; optional repeated runs
to expose nondeterminism.
Stage B (airlean.engine.pipeline.analyze_dispatch on the Lean finder, airlean.lean.stageb): the AIR run
with the taint monitor, fed with the inputs stage A reconstructed (so findings are not
downgraded by generated-data taint).
Launch checks (airlean.engine.pipeline.check_launch) run as part of stage B.

run_pipeline is what every entry point calls: these stages, then the inter-dispatch checks
(airlean.hazard), the Apple cap and the preview gate (findings.gate_preview), optional stage D, the
tier guards, owner labels and the recording's gaps, and the known-bug labels
(findings.label_known). The caps come before the merges that keep the strongest copy of a
finding, so that a capped copy never stands in for an uncapped one.
"""
from __future__ import annotations

import contextlib
import ctypes
import functools
import json
import os
import re
import sys
import tempfile
import time
from collections import Counter
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field, replace
from fnmatch import fnmatchcase
from pathlib import Path
from typing import Any

from airlean.engine.findings import (
    cap_strong,
    cap_untested,
    gate_preview,
    guard_tiers,
    label_known,
    merge_findings,
    merge_new,
)
from airlean.engine.pipeline import (
    APPLE_CODE,
    apple_origin,
    cap_apple,
    code_id,
    label_owners,
    launch_signature,
    of_finding,
    summarize,
)
from airlean.engine.sandbox import untrusted
from airlean.engine.verify import lean_replay, replayed
from airlean.lean import covcheck, seal
from airlean.lean import stageb as leanstageb
from airlean.lean.covcheck import FILTERED, TENSOR_OPS, UNCHANGED  # noqa: F401 - names of the categories
from airlean.lean.exe import Mismatch
from airlean.lean.seal import verify_seals
from airlean.record.reader import gaps as recording_gaps
from airlean.record.reader import meta_images, recorder_counts, recorder_notes, write_failures

from .dispatch import CONFIRMED, DEFINITE, SUSPECT, Dispatch, finding_order
from .errors import Interrupted, RunStatus, ToolError, check_names

__all__ = [
    "Analysis",
    "Coverage",
    "FILTERED",
    "Options",
    "TENSOR_OPS",
    "UNCHANGED",
    "analyze_dispatches",
    "coverage",
    "run_pipeline",
    "selected",
]


@dataclass
class Coverage:
    """What the interpreter covered, per recorded launch. N (`full`) counts only
    launches whose every threadgroup ran with exact inputs; the other launches are counted by
    the first reason that applies. Lean computes these counts (`coverage`, airlean.lean.covcheck)."""
    launches: int = 0          # M: launches recorded
    full: int = 0              # N: every threadgroup analysed, exact inputs
    sampled: list = field(default_factory=list)       # (kernel, pid, seq, run, total): part of the grid
    time_limited: list = field(default_factory=list)  # the same, cut by the time limit
    generated: int = 0         # every threadgroup analysed, but on generated (inexact) inputs
    represented: int = 0       # same launch signature as an analysed launch; contents not checked
    from_cache: int = 0        # launches whose results the result cache served (airlean.engine.cache)
    apple_replayed: int = 0    # Apple code the interpreter did not analyse, replayed by stage A
                               # with exact inputs (validation and sentinel guards)
    not_analysed: Counter = field(default_factory=Counter)  # reason category -> launches
    apple_not_replayed: Counter = field(default_factory=Counter)  # why stage A did not replay
                               # the launches of not_analysed["Apple code"] -> launches
    replay_failed: Counter = field(default_factory=Counter)  # stage A replays that failed or
                               # timed out, by reason -> launches
    lean_cannot_check: Counter = field(default_factory=Counter)  # witness-replay "cannot check" by reason
    lean_no_checker: Counter = field(default_factory=Counter)    # tier-guard "no checker" by reason
    inter_dispatch: str = ""   # set by the command line (hazard checker)
    gpu_validation: str = ""   # set by the command line (stage A and its canaries)
    recording: list = field(default_factory=list)  # parts of the recording found missing, naming
                               # the dispatches affected (recording.gaps, hazard.trace_notes)
    recorder: list = field(default_factory=list)   # what the recorder left out on purpose
                               # (recording.recorder_notes); not a reason for exit 3
    recorder_counts: dict = field(default_factory=dict)  # recording.recorder_counts
    crashed: bool = False      # at least one recorded process ended in phase "crashed"

    def fraction(self) -> float:
        return self.full / self.launches if self.launches else 0.0

    def none_analysed(self) -> bool:
        """No launch was analysed in any way, not even on part of its threadgroups or as a
        launch like an analysed one (Lean proves that this count test means so:
        AIRLean.Coverage.nothing_iff)."""
        return sum(self.not_analysed.values()) + self.apple_replayed == self.launches

    def to_dict(self) -> dict:
        part = ("kernel", "pid", "seq", "threadgroups_run", "threadgroups")
        d = {"launches": self.launches, "full": self.full,
             "sampled": [dict(zip(part, x)) for x in self.sampled],
             "time_limited": [dict(zip(part, x)) for x in self.time_limited],
             "generated_inputs": self.generated, "represented": self.represented,
             "from_cache": self.from_cache, "apple_replayed": self.apple_replayed,
             "not_analysed": dict(sorted(self.not_analysed.items())),
             "apple_not_replayed": dict(sorted(self.apple_not_replayed.items())),
             "replay_failed": dict(sorted(self.replay_failed.items())),
             "lean_cannot_check": dict(sorted(self.lean_cannot_check.items())),
             "lean_no_checker": dict(sorted(self.lean_no_checker.items())),
             "inter_dispatch": self.inter_dispatch, "gpu_validation": self.gpu_validation,
             "recording": self.recording, "recorder": self.recorder,
             "recorder_counts": self.recorder_counts}
        if self.crashed:
            d["crashed"] = True
        return d


@dataclass
class Analysis:
    findings: list = field(default_factory=list)     # deduplicated, most severe first
    stats: Counter = field(default_factory=Counter)
    not_analysed: list = field(default_factory=list)  # (kernel, reason)
    dismissed: list = field(default_factory=list)     # SUSPECTs dropped by triage_suspects
    status: RunStatus = field(default_factory=RunStatus)  # for the exit code (airlean.errors)
    coverage: Coverage = field(default_factory=Coverage)
    certificates: list = field(default_factory=list)  # (finding, witness certificate), --witness
    air: dict = field(default_factory=dict)          # (kernel, code_id) -> .ll path stage B ran
    kernels: list = field(default_factory=list)      # (kernel, cache.code_hash) of the selected launches
    skipped: Counter = field(default_factory=Counter)  # the same -> launches --changed-since left out
    disagreements: list = field(default_factory=list)  # exact-input stage A vs stage B disagreements
    portability: list = field(default_factory=list)    # --target-profile portability reports (wavecheck)

    def by_tier(self, tier: str) -> list:
        return [f for f in self.findings if f.tier == tier]

    def bugs(self) -> list:
        return [f for f in self.findings if f.tier in (CONFIRMED, DEFINITE)]


def _sem_one(args):
    d, tl, symb_budget, tgs, tg_threads, wall_budget = (tuple(args) + (None, None, None, None))[:6]
    from airlean.engine.pipeline import analyze_dispatch, owner
    from airlean.engine.runopts import SemOptions
    t0 = time.time()
    m0 = time.monotonic()
    # Options.threadgroups; by default every threadgroup of the user's own kernels,
    # in priority order under the time limit (Machine.tg_list)
    tgs = tgs or ("all" if owner(d).startswith("your kernel") else "auto")
    run = functools.partial(analyze_dispatch, d, None, tg_sample=tgs,
                            options=SemOptions(time_limit=tl, tg_threads=tg_threads))
    r = run()
    r.elapsed = time.time() - t0
    interp_elapsed = time.monotonic() - m0
    r.symb_findings = []
    run_tgs, total = r.tgs
    if symb_budget is not None and (symb_budget > 0 or wall_budget is not None) \
            and not r.unsupported and not r.error and run_tgs < total:
        # stage C (airlean.symb): all threads of the launch, symbolically, when the interpreter
        # did not run every threadgroup (sampled, or cut by the time limit)
        eff_symb = symb_budget
        if wall_budget is not None:
            rem_symb = wall_budget - interp_elapsed
            if rem_symb < eff_symb:
                eff_symb = rem_symb
                r.budget_clamped = True
        if eff_symb > 0:
            try:
                from airlean.lean.exe import Mismatch

                from .symb import symbolic_stage
                r.symb_findings = symbolic_stage([d], None, budget_s=eff_symb)
            except (ToolError, Mismatch):
                raise
            except Exception as e:  # noqa: BLE001 - optional stage must not stop the batch
                r.symb_error = f"{type(e).__name__}: {e}"
        else:
            r.budget_clamped = True
    r.dispatch = without_snapshots(r.dispatch)     # do not ship snapshots back to the parent
    return r


def without_snapshots(d: Dispatch) -> Dispatch:
    """A copy of `d` whose bindings hold no snapshot bytes (`d` is not changed)."""
    return replace(d, buffers=[replace(b, data=None, data_before=None) for b in d.buffers],
                   resources=[replace(b, data=None, data_before=None) for b in d.resources or ()])


from airlean.lean.covcheck import BUDGET, INTERRUPTED  # noqa: E402 - not-analysed categories for budget/interrupt

interpreting = False            # the interpreter stage runs: an interrupt reports what it found


def _sem_parallel(ds, time_limit, workers, progress, symb_budget=None, status=None,
                  threadgroups=None, served=None, deadline=None, risk_key=None, on_done=None,
                  dep_map=None, rep_of=None):
    """served(d): the stored report of launch d (the result cache), None to analyse it. An
    interrupt (Interrupted) ends the stage: the launches not analysed yet get reports that say
    so, and `status` says the run was interrupted."""
    global interpreting
    out = []
    first = {}
    try:
        interpreting = True
        return _sem_run(ds, time_limit, workers, progress, symb_budget, status, threadgroups,
                        served, first, out, deadline=deadline, risk_key=risk_key, on_done=on_done,
                        dep_map=dep_map, rep_of=rep_of)
    except Interrupted as e:
        done = {(r.dispatch.key(), launch_signature(r.dispatch)) for r in out}
        lost = [d for d in first.values() if (d.key(), launch_signature(d)) not in done]
        if status is not None:
            status.interrupted = True
            status.untrusted.append(f"interrupted ({e}) in the interpreter: {len(first) - len(lost)} "
                                    f"of {len(first)} launch signatures analysed; the findings "
                                    f"are those of the launches analysed")
        return out + [_crashed(d, f"interrupted ({e}) before the interpreter ran it", INTERRUPTED)
                      for d in lost]
    finally:
        interpreting = False


def _est_work(d: Dispatch, tgs) -> int:
    tpg = (list(d.threadgroups_per_grid()) + [1, 1, 1])[:3]
    total = tpg[0] * tpg[1] * tpg[2]
    tpt = (list(d.threads_per_threadgroup) + [1, 1, 1])[:3]
    n_threads = tpt[0] * tpt[1] * tpt[2]
    if total == 0 or n_threads == 0:
        return 0
    from airlean.engine.pipeline import owner
    mode = tgs or ("all" if owner(d).startswith("your kernel") else "auto")
    est_tgs = min(total, leanstageb.MAX_THREADGROUPS) if mode == "all" else min(total, 64)
    return est_tgs * n_threads


def _tg_count(d: Dispatch) -> int:
    tpg = (list(d.threadgroups_per_grid()) + [1, 1, 1])[:3]
    return tpg[0] * tpg[1] * tpg[2]


def _alloc_tg_threads(d: Dispatch, *, in_flight: int, remaining: int, workers: int, cpus: int,
                      used_cores: int) -> int:
    """Cores for one launch's parallel TG runner: single-TG launches get 1 core; multi-TG
    launches inherit spare cores not needed by other active/queued worker slots, capped by
    their TG count and `cpus`."""
    n_tgs = _tg_count(d)
    if n_tgs <= 1 or cpus <= 1:
        return 1
    need_others = max(0, min(workers, remaining) - 1 - in_flight)
    avail = max(1, cpus - used_cores - need_others)
    return min(n_tgs, cpus, avail)


def _data_dep_for_repeated(groups: dict) -> dict:
    """For base signatures with >= 2 launches, ask Lean (`coveragecheck` `data_dep`) which
    buffer slots feed addresses or branches. Returns `base_sig -> tuple[int, ...]`."""
    from airlean.engine.pipeline import linked_ll_for_dispatch, ll_for_dispatch
    from airlean.lean import covcheck

    from .errors import Unsupported
    cand: dict = {}
    ll_cache: dict = {}
    for sig, grp in groups.items():
        if len(grp) < 2:
            continue
        d0 = grp[0]
        ck = (d0.kernel, code_id(d0))
        if ck not in ll_cache:
            try:
                ll, _ = linked_ll_for_dispatch(d0, None)
            except Unsupported:
                ll, _ = ll_for_dispatch(d0, None)
            except (ToolError, Mismatch):
                raise
            except Exception:  # noqa: BLE001 - stage B reports compile errors per launch
                ll = None
            ll_cache[ck] = str(ll) if ll is not None else None
        if ll_cache[ck]:
            cand[sig] = (ll_cache[ck], d0.kernel)
    if not cand:
        return {}
    deps = covcheck.data_dep_buffers(list(cand.values()))
    return {sig: deps.get(pair, ()) for sig, pair in cand.items() if deps.get(pair)}


def _dep_hash(d: Dispatch, slots: tuple[int, ...]) -> tuple | None:
    """Content digest of `d`'s exact bindings in `slots`, or None if any required slot is inexact."""
    import hashlib
    by_idx = {b.index: b for b in d.buffers}
    out = []
    for i in slots:
        b = by_idx.get(i)
        if b is None or not b.exact():
            return None
        out.append((i, hashlib.blake2b(b.data, digest_size=16).digest()))
    return tuple(out)


_SPILL_MIN_BYTES = 64 * 1024
_WORKER_BASE_BYTES = 256 * 1024 * 1024
_DEFAULT_MEM_CAP_BYTES = 8 * 1024 * 1024 * 1024
_MIN_DYNAMIC_FLOOR_BYTES = 2 * 1024 * 1024 * 1024


def _launch_bytes(d: Dispatch) -> int:
    """Total buffer/resource byte footprint of launch `d` without loading LazyBytes."""
    from .dispatch import stored
    return (sum(max(b.alloc_length or 0, b.offset + b.length, len(stored(b) or b"")) for b in d.buffers)
            + sum(max(r.alloc_length or 0, r.offset + r.length, len(stored(r) or b"")) for r in d.resources))


def _launch_mem_bytes(d: Dispatch) -> int:
    """Estimated peak RAM needed by one Stage B worker processing launch `d`."""
    return max(_WORKER_BASE_BYTES, 4 * _launch_bytes(d))


def _available_ram_bytes() -> int | None:
    """Query host available RAM without spawning subprocesses (None if unavailable)."""
    if sys.platform == "darwin":
        try:
            class _VMStat64(ctypes.Structure):
                _fields_ = [
                    ("free_count", ctypes.c_uint32),
                    ("active_count", ctypes.c_uint32),
                    ("inactive_count", ctypes.c_uint32),
                    ("wire_count", ctypes.c_uint32),
                    ("zero_fill_count", ctypes.c_uint64),
                    ("reactivations", ctypes.c_uint64),
                    ("pageins", ctypes.c_uint64),
                    ("pageouts", ctypes.c_uint64),
                    ("faults", ctypes.c_uint64),
                    ("cow_faults", ctypes.c_uint64),
                    ("lookups", ctypes.c_uint64),
                    ("hits", ctypes.c_uint64),
                    ("purges", ctypes.c_uint64),
                    ("purgeable_count", ctypes.c_uint32),
                    ("speculative_count", ctypes.c_uint32),
                    ("decompressions", ctypes.c_uint64),
                    ("compressions", ctypes.c_uint64),
                    ("swapins", ctypes.c_uint64),
                    ("swapouts", ctypes.c_uint64),
                    ("compressor_page_count", ctypes.c_uint32),
                    ("throttled_count", ctypes.c_uint32),
                    ("external_page_count", ctypes.c_uint32),
                    ("internal_page_count", ctypes.c_uint32),
                    ("total_uncompressed_pages_in_compressor", ctypes.c_uint64),
                ]

            lib = ctypes.CDLL("/usr/lib/libSystem.B.dylib")
            lib.mach_host_self.restype = ctypes.c_uint32
            lib.host_statistics64.argtypes = [
                ctypes.c_uint32, ctypes.c_int, ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint32),
            ]
            lib.host_statistics64.restype = ctypes.c_int
            stat = _VMStat64()
            count = ctypes.c_uint32(ctypes.sizeof(stat) // 4)
            if lib.host_statistics64(lib.mach_host_self(), 4, ctypes.byref(stat), ctypes.byref(count)) == 0:
                ps = os.sysconf("SC_PAGE_SIZE")
                avail_pages = (stat.free_count + stat.inactive_count
                               + stat.purgeable_count + stat.speculative_count)
                if ps > 0 and avail_pages > 0:
                    return int(avail_pages * ps)
        except Exception:  # noqa: BLE001 - fall back to total physical RAM
            return None
    elif sys.platform.startswith("linux"):
        try:
            with open("/proc/meminfo") as fh:
                for line in fh:
                    if line.startswith("MemAvailable:"):
                        return int(line.split()[1]) * 1024
        except OSError:
            return None
    return None


def _mem_budget_bytes(*, total_bytes: int | None = None, avail_bytes: int | None = None) -> int:
    """Dynamic memory budget for concurrent Stage B workers (AIRLEAN_MEM_BUDGET_MB overrides).
    Scales with host RAM (up to 50% of physical RAM, bounded by 75% of live available RAM)
    instead of clamping high-memory Apple Silicon machines at a static 8 GiB ceiling."""
    raw = os.environ.get("AIRLEAN_MEM_BUDGET_MB", "").strip()
    if raw:
        try:
            mb = float(raw)
            if mb > 0:
                return int(mb * 1024 * 1024)
        except ValueError:
            pass
    total = total_bytes
    if total is None:
        try:
            total = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")
        except (AttributeError, OSError, ValueError):
            total = 0
    if total and total > 0:
        half = total // 2
        avail = _available_ram_bytes() if avail_bytes is None else avail_bytes
        if avail is not None and avail > 0:
            floor = min(total // 4, _MIN_DYNAMIC_FLOOR_BYTES)
            return max(floor, min(half, int(avail * 0.75)))
        return half
    return _DEFAULT_MEM_CAP_BYTES


def _memory_workers(todo: list, workers: int, budget_bytes: int | None = None) -> int:
    """Upper bound on concurrent Stage B workers that can coexist under the host memory budget
    when paired with dynamic per-submission RAM gating in `_sem_pool`. Always returns at least 1."""
    if workers <= 1 or len(todo) <= 1:
        return max(1, min(workers, len(todo) or 1))
    budget = _mem_budget_bytes() if budget_bytes is None else budget_bytes
    est = sorted(_launch_mem_bytes(d) for d in todo)
    acc, cap = 0, 0
    for need in est[:workers]:
        if cap > 0 and acc + need > budget:
            break
        acc += need
        cap += 1
    return max(1, cap)


def _pick_next_mem(pending, in_flight_mems: list[int], mem_budget: int) -> int | None:
    """Index in `pending` of the next launch allowed under `mem_budget`, or None to wait.
    Allows small launches to backfill idle workers while a large launch is already blocking
    `pending[0]`, without starving `pending[0]` once no single in-flight launch blocks it."""
    if not pending:
        return None
    used_mem = sum(in_flight_mems)
    head_need = _launch_mem_bytes(pending[0])
    if not in_flight_mems or used_mem + head_need <= mem_budget:
        return 0
    max_in_flight = max(in_flight_mems)
    if max_in_flight + head_need <= mem_budget:
        return None
    for idx in range(1, len(pending)):
        if used_mem + _launch_mem_bytes(pending[idx]) <= mem_budget:
            return idx
    return None


def _spill_dispatch(d: Dispatch, store) -> Dispatch:
    """Move large in-memory snapshot bytes on a shallow copy of `d` into `store` (DiskBytes) so
    pickling to spawn workers never copies payload bytes."""
    import copy

    from .dispatch import SharedBytes, stored
    changed = False
    replaced = {}
    for kind in ("buffers", "resources"):
        items = getattr(d, kind)
        out_items = None
        for i, b in enumerate(items):
            b2 = None
            for attr in ("data", "data_before"):
                v = stored(b, attr)
                if isinstance(v, (bytes, bytearray, memoryview, SharedBytes)) and len(v) >= _SPILL_MIN_BYTES:
                    if b2 is None:
                        b2 = copy.copy(b)
                    setattr(b2, attr, store.put(v))
            if b2 is not None:
                if out_items is None:
                    out_items = list(items)
                out_items[i] = b2
                changed = True
        if out_items is not None:
            replaced[kind] = out_items
    if not changed:
        return d
    d2 = copy.copy(d)
    for kind, items in replaced.items():
        setattr(d2, kind, items)
    return d2


def _sem_run(ds, time_limit, workers, progress, symb_budget, status, threadgroups, served,
             first, out, *, deadline=None, risk_key=None, on_done=None, dep_map=None, rep_of=None):
    groups: dict = {}
    for d in ds:
        groups.setdefault(launch_signature(d), []).append(d)
    if dep_map is None:
        dep_map = _data_dep_for_repeated(groups)
    for base_sig, grp in groups.items():
        dep_slots = dep_map.get(base_sig, ())
        if dep_slots:
            by_hash: dict = {}
            hashes: list = []
            for d in grp:
                h = _dep_hash(d, dep_slots)
                hashes.append((d, h))
                if h is not None and (h not in by_hash or (not _inputs_exact(by_hash[h]) and _inputs_exact(d))):
                    by_hash[h] = d
            if len(by_hash) >= 2:
                for h, d in by_hash.items():
                    first[(base_sig, h)] = d
                inexact = [d for d, h in hashes if h is None]
                best_inexact = None
                if inexact:
                    best_inexact = inexact[0]
                    for d in inexact[1:]:
                        if not _inputs_exact(best_inexact) and _inputs_exact(d):
                            best_inexact = d
                    first[base_sig] = best_inexact
                if rep_of is not None:
                    for d, h in hashes:
                        if h is not None:
                            rep_of[d.key()] = by_hash[h].key()
                        elif best_inexact is not None:
                            rep_of[d.key()] = best_inexact.key()
                continue
        best = grp[0]
        for d in grp[1:]:
            if not _inputs_exact(best) and _inputs_exact(d):
                best = d
        first[base_sig] = best
        if rep_of is not None:
            for d in grp:
                rep_of[d.key()] = best.key()
    todo = []
    for d in first.values():
        r = served(d) if served else None
        (todo if r is None else out).append(d if r is None else r)
    n = len(first)
    if len(todo) > 1:
        if risk_key is not None:
            todo.sort(key=lambda d: (risk_key(d), -_est_work(d, threadgroups)))
        elif workers > 1:
            todo.sort(key=lambda d: _est_work(d, threadgroups), reverse=True)
    stage_cb = getattr(progress, "stage", None) if progress is not None else None
    symb_done = 0
    if workers <= 1:
        tg_threads = max(1, os.cpu_count() or 1)
        for i, d in enumerate(todo):
            if deadline is not None and time.monotonic() >= deadline:
                for rem_d in todo[i:]:
                    out.append(_budget_cut(rem_d))
                return out
            eff_tl, clamped = _clamped_limit(time_limit, deadline)
            eff_symb, symb_clamped, rem_wall = _clamped_symb(symb_budget, deadline)
            r = _sem_one((d, eff_tl, eff_symb, threadgroups, tg_threads, rem_wall))
            if clamped or symb_clamped:
                r.budget_clamped = True
            out.append(r)
            if on_done is not None:
                on_done(r)
            if progress:
                progress(len(out) - 1, n, r)
            if stage_cb is not None and symb_budget and getattr(r, "symb_findings", None) is not None:
                symb_done += 1
                stage_cb("symbolic", symb_done, n, "launches")
        return out
    mem_budget = _mem_budget_bytes()
    eff_workers = _memory_workers(todo, workers, budget_bytes=mem_budget)
    # a dead worker (killed, out of memory, a crash in native code) breaks the whole pool and
    # every launch still queued in it: retry those once in a new pool
    for _attempt in range(2):
        todo = _sem_pool(todo, (time_limit, symb_budget, threadgroups), eff_workers, out, n, progress,
                         deadline=deadline, on_done=on_done, mem_budget=mem_budget)
        if not todo:
            return out
    for d in todo:
        out.append(_crashed(d, "the worker pool died twice"))
    if status is not None:
        status.tool_failures.append(f"the interpreter worker pool died twice; {len(todo)} of {n} "
                                    f"launch signatures not analysed")
    return out


def _clamped_limit(time_limit, deadline) -> tuple[float | None, bool]:
    """Effective per-launch time limit under whole-run `deadline` and whether it was tightened."""
    if deadline is None:
        return time_limit, False
    rem = max(0.5, deadline - time.monotonic())
    if time_limit is None or rem < time_limit:
        return rem, True
    return time_limit, False


def _clamped_symb(symb_budget, deadline) -> tuple[float | None, bool, float | None]:
    """Effective symbolic budget under whole-run `deadline`, whether it was tightened,
    and remaining wall-clock seconds before `deadline` (None without a deadline)."""
    if not symb_budget or deadline is None:
        return symb_budget, False, None
    rem = max(0.0, deadline - time.monotonic())
    if rem < symb_budget:
        return rem, True, rem
    return symb_budget, False, rem


def _budget_cut(d: Dispatch):
    """The report of a launch that `--budget` did not reach (not analysed: budget)."""
    return _crashed(without_snapshots(d), "stopped by --budget", BUDGET)


# stage A results cached; not "duplicate": a launch validated in its place need not be in the
# next run that records this one
STORED_STATUS = ("ok", "validation", "not-replayable")


def _stored(r) -> dict:
    """What the result cache keeps of an interpreter report (_served reads it back)."""
    return {"ll": r.ll, "how": r.how, "unsupported": r.unsupported, "steps": r.steps,
            "tgs": list(r.tgs), "time_limited": r.time_limited,
            "findings": [f.to_dict() for f in r.findings],
            "symb_findings": [f.to_dict() for f in getattr(r, "symb_findings", None) or ()]}


def _served(e: dict | None, d: Dispatch):
    """The interpreter report of launch `d` from a result cache entry (_stored); None without."""
    if not e:
        return None
    if e.get("ll") and not Path(e["ll"]).is_file():
        return None
    from airlean.engine.cache import finding
    from airlean.engine.pipeline import DispatchReport
    r = DispatchReport(dispatch=without_snapshots(d), ll=e["ll"], how=e["how"],
                       findings=[finding(x, d) for x in e["findings"]], unsupported=e["unsupported"],
                       steps=e["steps"], tgs=tuple(e["tgs"]), time_limited=e["time_limited"])
    r.symb_findings = [finding(x, d) for x in e["symb_findings"]]
    r.elapsed, r.cached = 0.0, True
    return r


def _crashed(d, why: str, how: str = "worker crashed"):
    """The report of a launch a worker crash (or an interrupt) left unanalysed (not dropped
    silently)."""
    from airlean.engine.pipeline import DispatchReport
    r = DispatchReport(dispatch=d, ll=None, how=how)
    r.error = (f"interpreter worker crashed: {why}" if how == "worker crashed" else why)[:300]
    return r


def _sem_pool(todo, args, workers, out, n, progress, *, deadline=None, on_done=None,
              mem_budget: int | None = None) -> list:
    """Run `todo` in a pool of `workers` processes (_sem_one with `args` and a dynamically
    allocated `tg_threads` per launch), appending reports to `out`; return the launches lost
    because the pool broke."""
    import concurrent.futures as cf
    import multiprocessing as mp
    from concurrent.futures.process import BrokenProcessPool
    time_limit, symb_budget, threadgroups = args
    cpus = max(1, os.cpu_count() or 1)
    budget = _mem_budget_bytes() if mem_budget is None else mem_budget
    pending = list(todo)
    broken = []
    wait = True
    stage_cb = getattr(progress, "stage", None) if progress is not None else None
    symb_done = 0
    ex = cf.ProcessPoolExecutor(workers, mp_context=mp.get_context("spawn"))
    try:
        futs: dict = {}        # Future -> (Dispatch, allocated_cores, clamped, mem_need)
        used_cores = 0

        def _fill():
            nonlocal used_cores
            while pending and len(futs) < workers:
                if deadline is not None and time.monotonic() >= deadline:
                    for rem_d in pending:
                        out.append(_budget_cut(rem_d))
                    pending.clear()
                    return
                idx = _pick_next_mem(pending, [m for _, _, _, m in futs.values()], budget)
                if idx is None:
                    return
                d = pending.pop(idx)
                need = _launch_mem_bytes(d)
                remaining = len(futs) + 1 + len(pending)
                cores = _alloc_tg_threads(d, in_flight=len(futs), remaining=remaining,
                                          workers=workers, cpus=cpus, used_cores=used_cores)
                eff_tl, clamped = _clamped_limit(time_limit, deadline)
                eff_symb, symb_clamped, rem_wall = _clamped_symb(symb_budget, deadline)
                try:
                    fut = ex.submit(_sem_one, (d, eff_tl, eff_symb, threadgroups, cores, rem_wall))
                except BrokenProcessPool:
                    broken.append(d)
                    broken.extend(pending)
                    pending.clear()
                    return
                futs[fut] = (d, cores, clamped or symb_clamped, need)
                used_cores += cores

        _fill()
        while futs:
            done, _ = cf.wait(futs, return_when=cf.FIRST_COMPLETED)
            pool_broken = False
            for f in done:
                d, cores, clamped, _need = futs.pop(f)
                used_cores -= cores
                try:
                    r = f.result()
                except BrokenProcessPool:
                    broken.append(d)
                    pool_broken = True
                    continue
                except (ToolError, Mismatch):
                    raise
                except Exception as e:  # noqa: BLE001 - one launch must not stop the batch
                    r = _crashed(d, f"{type(e).__name__}: {e}")
                if clamped:
                    r.budget_clamped = True
                out.append(r)
                if on_done is not None:
                    on_done(r)
                if progress:
                    progress(len(out) - 1, n, r)
                if stage_cb is not None and symb_budget and getattr(r, "symb_findings", None) is not None:
                    symb_done += 1
                    stage_cb("symbolic", symb_done, n, "launches")
            if pool_broken:
                broken.extend(pending)
                pending.clear()
            else:
                _fill()
    except Interrupted:
        wait = False        # the interrupt stopped the workers
        raise
    finally:
        ex.shutdown(wait=wait, cancel_futures=True)
    return broken


def recording_events(rec) -> dict | None:
    """The events trace of recording `rec` for chained GPU replay (blits and command-buffer
    order between dispatches); None without a recording, and then nothing is chained."""
    if not rec:
        return None
    from .hazard import events_path, load_traces
    return load_traces(events_path(rec))


def analyze_dispatches(ds: list, *, gpu: bool = True, sem: bool = True, repeats: int = 3,
                       sem_time_limit: float | None = 60, progress=None,
                       workers: int = 8, symb: bool = False, symb_budget: float = 30,
                       triage: bool = False, gpu_workers: int | None = None,
                       rec=None, only: set | None = None,
                       threadgroups: str | None = None, witness: bool = False,
                       cache_ctx: str | None = None, cache_ctx_a: str | None = None,
                       cache_ctx_b: str | None = None, unchanged: frozenset = frozenset(),
                       deadline: float | None = None, budget: float | None = None,
                       changed_code: frozenset = frozenset(), journal=None) -> Analysis:
    """rec: the recording path; its events file lets stage A chain outputs into the next
    dispatch's inputs (without it nothing is chained). symb: also run the symbolic all-threads stage (airlean.symb) on launches the interpreter
    did not run whole (sampled, or cut by the time limit). triage: auto-triage SUSPECT findings
    (see triage_suspects). only: Dispatch.key() of the launches to analyse (None: all); stage A
    still replays the dispatches that chain into them (chain_sources), and the others count as
    "not analysed: filtered" (those in `unchanged`: "code unchanged since the baseline").
    threadgroups: Options.threadgroups. witness: write a witness
    certificate (airlean.engine.verify) for each DEFINITE finding into out.certificates. cache_ctx:
    use the result cache (airlean.engine.cache) with this context (cache.context); None: do not."""
    if symb and sem:
        _require_symbcheck()
    out = Analysis()
    found = []
    gres = {}
    from .hazard.bindings import untaint
    if n := untaint(ds, rec):
        out.stats["gpu-copies-untainted"] = n
    sel = ds if only is None else [d for d in ds if d.key() in only]
    apple = {d.key(): why for d in sel if (why := apple_origin(d))}
    from airlean.engine import cache
    from airlean.engine.pipeline import tag_code
    ctx_a = cache_ctx_a if cache_ctx_a is not None else cache_ctx
    ctx_b = cache_ctx_b if cache_ctx_b is not None else cache_ctx
    unique = len({d.key() for d in ds}) == len(ds)   # not so before format 1.1 (an exec)
    keys_a = {d.key(): cache.launch_key(d, ctx_a) for d in sel} if (ctx_a and unique) else {}
    stored_a = {k: cache.get(key) for k, key in keys_a.items() if key}
    def _jkey(d: Dispatch, jctx: str | None) -> tuple:
        lk = cache.launch_key(d, jctx) if jctx else None
        if lk is not None:
            return (*d.key(), "lk", lk)
        return (*d.key(), "ch", cache.code_hash(d))

    jkeys_a: dict = {}
    if journal is not None and unique:
        jctx = getattr(journal, "ctx", None)
        for d in sel:
            dk = d.key()
            jk = _jkey(d, jctx)
            jkeys_a[dk] = jk
            ent = stored_a.setdefault(dk, {})
            if "a" not in ent and (ja := journal.get("a", jk)):
                ent["a"] = ja
    served_a = set()
    replays = []    # stage A results [pid, epoch, seq, status, inputs exact, why] (covcheck.run_claims)
    from .dispatch import ContentStore, use_content_store
    dep_map: dict = {}
    if sem:
        _pre_groups: dict = {}
        for d in sel:
            _pre_groups.setdefault(launch_signature(d), []).append(d)
        dep_map = _data_dep_for_repeated(_pre_groups)
    inputs_tmp = tempfile.TemporaryDirectory(prefix="airlean-inputs-")
    store = ContentStore(Path(inputs_tmp.name))
    store_cm = use_content_store(store)
    store_cm.__enter__()
    try:
        if gpu:
            from airlean.gpu.check import GpuCheck, check_dispatches, with_reconstructed_inputs
            sealed = seal.active() is not None
            for d in sel:
                if e := stored_a.get(d.key(), {}).get("a"):
                    if sealed and any(x.get("tier") in (CONFIRMED, DEFINITE) for x in e.get("findings") or ()):
                        continue
                    if sem and (not _inputs_exact(d) or d.dispatch_kind == "indirect"):
                        continue
                    ie = bool(e.get("inputs_exact", True))
                    served_a.add(d.key())
                    out.stats["gpu:" + e["status"]] += 1
                    replays.append([*d.key(), e["status"], ie, e.get("why", "")])
                    cached_f = tag_code([cache.finding(x, d) for x in e["findings"]], d)
                    found += cached_f
                    gres[d.key()] = GpuCheck(dispatch=d, status=e["status"], inputs_exact=ie,
                                             findings=cached_f,
                                             messages=list(e.get("messages") or ()),
                                             error=e.get("why") or None)
            todo = only if not served_a else {d.key() for d in sel} - served_a
            pos = {id(d): i for i, d in enumerate(ds)}
            pos_key = {d.key(): i for i, d in enumerate(ds)}
            reconstructed = 0

            def keep(chk):
                # Keep reconstructed inputs for every representative Stage B will run: one per
                # (launch_signature, dep_hash) for data-dependent kernels, else one per signature.
                nonlocal reconstructed
                d = chk.dispatch
                if todo is not None and d.key() not in todo:
                    return None if unique else (id(d), 0)
                reconstructed += bool(chk.inputs_exact and chk.inputs)
                if not unique:      # gres below cannot tell such launches apart: all keep them
                    return id(d), 0
                base_sig = launch_signature(d)
                d_rec = with_reconstructed_inputs(d, chk)
                dep_slots = dep_map.get(base_sig, ())
                p = pos.get(id(d), pos_key.get(d.key(), 0))
                if dep_slots:
                    h = _dep_hash(d_rec, dep_slots)
                    if h is not None:
                        return (base_sig, h), (not _inputs_exact(d_rec), p)
                return base_sig, (not _inputs_exact(d_rec), p)
            gpu_kw = {}
            if deadline is not None:
                gpu_kw["deadline"] = deadline
            if getattr(progress, "stage", None) is not None:
                gpu_kw["progress"] = progress
            res = [] if todo == set() else check_dispatches(
                ds if todo is None else chain_sources(ds, todo), repeats=repeats, plain_isolate=False,
                workers=gpu_workers, events=recording_events(rec), only=todo, keep=keep, store=store,
                **gpu_kw)
            if todo is not None:    # the others ran only to chain their outputs
                res = [r for r in res if r.dispatch.key() in todo]
            for r in res:
                out.stats["gpu:" + r.status] += 1
                found += tag_code(r.findings, r.dispatch)
                replays.append([*r.dispatch.key(), r.status, bool(r.inputs_exact), str(r.error or "")])
                if r.status in STORED_STATUS:     # a failed or timed-out replay may pass next time
                    a_entry = {"status": r.status, "inputs_exact": bool(r.inputs_exact),
                               "findings": [f.to_dict() for f in r.findings],
                               "messages": list(r.messages),
                               "why": r.error if r.status == "not-replayable" else ""}
                    if unique:
                        cache.put(keys_a.get(r.dispatch.key()), "a", a_entry)
                        if journal is not None:
                            jk = jkeys_a.get(r.dispatch.key())
                            if jk is not None:
                                journal.record("a", jk, a_entry)
            gres.update({r.dispatch.key(): r for r in res})
            sel = [with_reconstructed_inputs(d, gres[d.key()])
                   if d.key() in gres and (gres[d.key()].inputs or (
                       d.dispatch_kind == "indirect" and gres[d.key()].dispatch.dispatch_kind != "indirect"))
                   else d
                   for d in sel]
            for r in res:
                r.inputs = {}
            out.stats["inputs-reconstructed"] = reconstructed
        reps = []
        rep_of: dict = {}
        if sem:
            if workers > 1:
                sel = [_spill_dispatch(d, store) for d in sel]
            # Compute stage B keys after stage A chaining so reconstructed exact-input launches
            # participate in the result cache too.
            if not unique:
                keys_b, stored_b = {}, {}
            elif ctx_b and ctx_b == ctx_a and not gpu:
                keys_b, stored_b = keys_a, stored_a
            else:
                keys_b = {d.key(): cache.launch_key(d, ctx_b) for d in sel} if ctx_b else {}
                stored_b = {k: cache.get(key) for k, key in keys_b.items() if key}
            jkeys_b: dict = {}
            if journal is not None and unique:
                jctx = getattr(journal, "ctx", None)
                for d in sel:
                    dk = d.key()
                    jk = _jkey(d, jctx)
                    jkeys_b[dk] = jk
                    ent = stored_b.setdefault(dk, {})
                    if "b" not in ent and (jb := journal.get("b", jk)):
                        ent["b"] = jb
            exact = {d.key(): _inputs_exact(d) for d in sel}
            cached_truncated: set = set()

            def _serve_b(d: Dispatch):
                e = stored_b.get(d.key(), {}).get("b")
                if not e:
                    return None
                if seal.active() is not None and any(
                    x.get("tier") in (CONFIRMED, DEFINITE)
                    for x in (*(e.get("findings") or ()), *(e.get("symb_findings") or ()))
                ):
                    return None
                if e.get("time_limited") and (deadline is not None or changed_code):
                    # Under --budget / risk ordering, re-queue truncated cached results at tier 1
                    # rather than serving a stale cut result as done.
                    cached_truncated.add(d.key())
                    return None
                return _served(e, d)

            code_hashes = {d.key(): (d.kernel, cache.code_hash(d)) for d in sel} if changed_code else {}
            risk_key = (
                (lambda d: 0 if code_hashes.get(d.key()) in changed_code
                 else 1 if d.key() in cached_truncated else 2)
                if (deadline is not None or changed_code or cached_truncated) else None
            )
            def _budget_incomplete(r) -> bool:
                if not getattr(r, "budget_clamped", False):
                    return False
                return bool(r.time_limited or (symb and r.tgs[0] < r.tgs[1]))

            def _on_sem_done(r):
                if journal is None or not unique:
                    return
                if not (getattr(r, "cached", False) or r.error or getattr(r, "symb_error", None)
                        or r.how in (BUDGET, INTERRUPTED)
                        or _budget_incomplete(r)):
                    jk = jkeys_b.get(r.dispatch.key())
                    if jk is not None:
                        journal.record("b", jk, _stored(r))

            # workers finish in any order; recording order keeps stats and findings deterministic
            reps = sorted(_sem_parallel(sel, sem_time_limit, workers, progress,
                                        symb_budget if symb else None, out.status, threadgroups,
                                        _serve_b, deadline=deadline, risk_key=risk_key,
                                        on_done=_on_sem_done, dep_map=dep_map, rep_of=rep_of),
                          key=lambda r: r.dispatch.key())
            for r in reps:
                tag_code(r.findings, r.dispatch)
                tag_code(getattr(r, "symb_findings", None) or [], r.dispatch)
                if r.ll:
                    out.air[(r.dispatch.kernel, code_id(r.dispatch))] = r.ll
                    anchor([*r.findings, *(getattr(r, "symb_findings", None) or ())], lambda f, p=r.ll: p)
                # Never pollute the cache with budget-skipped or budget-clamped truncated results
                if unique and not (getattr(r, "cached", False) or r.error or getattr(r, "symb_error", None)
                                   or r.how == BUDGET or _budget_incomplete(r)):
                    cache.put(keys_b.get(r.dispatch.key()), "b", _stored(r))
                # per launch, before findings merge: a capped copy must not stand in for the finding
                # of another launch of the same code (stage A gives no DEFINITE to cap)
                cap_apple([*r.findings, *(getattr(r, "symb_findings", None) or ())], apple)
            s = summarize(reps)
            for k, v in s["counts"].items():
                out.stats["sem:" + k] += v
            found += s["findings"]
            for r in reps:
                r.inputs_exact = exact.get(r.dispatch.key(), False)
                if r.unsupported or r.error:
                    out.not_analysed.append((r.dispatch.kernel, r.unsupported or r.error))
                for f in getattr(r, "symb_findings", None) or []:
                    found.append(f)
                    out.stats["symb:" + f.tier] += 1
            failed = [r.symb_error for r in reps if getattr(r, "symb_error", None)]
            if failed:
                # symbolic_stage skips kernels it cannot check by itself: an error here means the
                # stage could not run at all
                out.status.tool_failures.append(f"the symbolic stage failed on {len(failed)} launch "
                                                f"signatures ({failed[0]})")
        out.coverage = coverage(ds, reps if sem else None, only, replays, unchanged, rec,
                                rep_of=rep_of if sem and unique else None)
        if unique and (ctx_a or ctx_b):
            cached_reps = {r.dispatch.key() for r in reps if getattr(r, "cached", False)}
            out.coverage.from_cache = sum(
                1 for d in sel
                if (not gpu or d.key() in served_a)
                and (not sem or rep_of.get(d.key()) in cached_reps)
            )
        out.findings += merge_findings(found, key=lambda f: (f.key(), _stage(f)))
        budget_hit = (any(r.how == BUDGET for r in reps)
                      or (deadline is not None and time.monotonic() >= deadline))
        if budget_hit:
            label = f" ({budget:g} s)" if budget is not None else ""
            out.status.untrusted.append(f"stopped at --budget{label}; analysis incomplete")
        # after an interrupt or budget exhaustion: the findings so far, without the passes that take time
        whole = not out.status.interrupted and not budget_hit
        if witness and sem and whole:
            out.certificates = certificates(out.findings, sel, ds, reps, rec)
        if sem and whole:
            dismiss_benign_races(out, sel, reps)
        if triage and sem and whole:
            triage_suspects(out, sel, reps, gres, gpu=gpu, deadline=deadline)
        if gpu and sem and whole:
            confirm_by_fill(out, sel, {r.dispatch.key(): r for r in reps}, deadline=deadline)
        if fs := [f for f in out.findings if replayed(f)] if sem else []:
            with launches_file(rec, ds, {f.witness for f in fs}) as path:
                lean_replay(fs, certificates(fs, sel, ds, reps, path, keep=replayed), out.stats,
                            out.status.tool_failures)
        cap_apple(out.findings, apple)      # again: triage and the fill may promote
        out.findings = guard_tiers(out.findings, out.stats)
        if sem and whole:
            from airlean.checks import controllability
            controllability.label_oob(out.findings, sel, reps)
        _fill_lean_reason_counts(out.coverage, out.stats)
        if gpu and sem:
            out.disagreements = cross_oracle_disagreements(gres, reps)
            if out.disagreements:
                out.stats["cross-oracle-disagreements"] = len(out.disagreements)
        return out
    finally:
        store_cm.__exit__(None, None, None)
        inputs_tmp.cleanup()


_STAGE_A_CHECKED = ("ok", "validation", "nondeterministic")
_OOB_KINDS = ("oob-read", "oob-write")


def cross_oracle_disagreements(gres: dict, reps: list) -> list[dict]:
    """Exact-input launches where stage A (GPU validation / repeats) and stage B (Lean finder)
    disagree: stage B DEFINITE OOB with stage A validation clean, or stage A CONFIRMED with
    stage B clean."""
    out = []
    for r in reps:
        if r.unsupported or r.error or not getattr(r, "inputs_exact", False):
            continue
        chk = gres.get(r.dispatch.key())
        if chk is None or not chk.inputs_exact or chk.status not in _STAGE_A_CHECKED:
            continue
        a_conf = [f for f in chk.findings if f.tier == CONFIRMED]
        a_oob = [f for f in chk.findings if f.kind in _OOB_KINDS]
        b_def = [f for f in r.findings if f.tier == DEFINITE]
        b_oob = [f for f in b_def if f.kind in _OOB_KINDS]
        if b_oob and not a_oob:
            out.append({
                "direction": "stage_b_oob_stage_a_clean",
                "kernel": r.dispatch.kernel,
                "seq": r.dispatch.seq,
                "stage_a_status": chk.status,
                "stage_a_confirmed": sorted({f.kind for f in a_conf}),
                "stage_b_definite": sorted({f.kind for f in b_def}),
                "stage_b_tgs": list(getattr(r, "tgs", (0, 0))),
            })
        if a_conf and not b_def:
            out.append({
                "direction": "stage_a_confirmed_stage_b_clean",
                "kernel": r.dispatch.kernel,
                "seq": r.dispatch.seq,
                "stage_a_status": chk.status,
                "stage_a_confirmed": sorted({f.kind for f in a_conf}),
                "stage_b_definite": [],
                "stage_b_tgs": list(getattr(r, "tgs", (0, 0))),
            })
    return out


def _fill_lean_reason_counts(cov: Coverage, stats) -> None:
    cov.lean_cannot_check = Counter(
        {k.removeprefix("lean:cannot check:"): v for k, v in stats.items() if k.startswith("lean:cannot check:") and v})
    cov.lean_no_checker = Counter(
        {k.removeprefix("lean:no checker:"): v for k, v in stats.items() if k.startswith("lean:no checker:") and v})


@contextlib.contextmanager
def launches_file(rec, ds: list, keys: set):
    """The recording `rec`, or, for launches given in memory (no recording), a temporary one
    that holds the launches `keys` of ds: what Lean's witness replay reads."""
    if rec:
        yield rec
        return
    with tempfile.TemporaryDirectory(prefix="airlean-launches-") as tmp:
        path = Path(tmp) / "launches.jsonl"
        with open(path, "w") as fh:
            fh.writelines(d.to_json() + "\n" for d in ds if d.key() in keys)
        yield path


def certificates(findings, sel: list, ds: list, reps: list, rec, keep=None) -> list:
    """(finding, certificate) for each finding `keep` accepts (default verify.certifiable), from
    the launch as the interpreter got it (`sel`), as recorded (`ds`) and its AIR (the reports
    `reps`)."""
    from airlean.engine.verify import certifiable, certificate, dispatch_lines
    got = {d.key(): d for d in sel}
    recorded = {d.key(): d for d in ds}
    ll = {r.dispatch.key(): r.ll for r in reps}
    fs = [f for f in findings if (keep or certifiable)(f) and f.witness in got]
    lines = dispatch_lines(rec, {f.witness for f in fs}) if rec and fs else {}
    return [(f, certificate(f, got[f.witness], recorded.get(f.witness), ll.get(f.witness), rec,
                            lines.get(f.witness))) for f in fs]


def _replay_late_findings(res: Analysis, ds: list, rec, *, witness: bool = False) -> None:
    """Replay late DEFINITE/CONFIRMED findings (hazard-sem races, promoted api-residency
    non-resident accesses) through `airlean-check` before the final tier guard."""
    from airlean.engine.pipeline import code_id
    from airlean.engine.verify import certificate, dispatch_lines
    by_key = {d.key(): d for d in ds}
    late = [f for f in res.findings if replayed(f)
            and (f.details or {}).get("source") in ("hazard-sem", "api-residency")
            and not str((f.details or {}).get("lean", "")).startswith(("verified", "refuted", "cannot check"))
            and (d := by_key.get(f.witness)) is not None and (d.source or d.library_path)]
    if not late:
        return
    with launches_file(rec, ds, {f.witness for f in late}) as path:
        lines = dispatch_lines(path, {f.witness for f in late}) if path else {}
        certs = []
        for f in late:
            d = by_key[f.witness]
            ll = res.air.get((d.kernel, code_id(d)))
            if not ll:
                try:
                    from airlean.engine.pipeline import linked_ll_for_dispatch
                    p_ll, _ = linked_ll_for_dispatch(d, None)
                    ll = str(p_ll) if p_ll else None
                except (ToolError, Mismatch):
                    raise
                except Exception:  # noqa: BLE001
                    ll = None
            if ll:
                certs.append((f, certificate(f, d, d, ll, path, lines.get(f.witness))))
        lean_replay(late, certs, res.stats, res.status.tool_failures)
        if witness and certs:
            res.certificates.extend(certs)


def chain_sources(ds: list, only: set) -> list:
    """The launches `only` and the earlier dispatches of their command buffers: what stage A
    replays so that chaining (which stays inside a command buffer) still carries outputs into
    the selected launches."""
    last: dict = {}
    for d in ds:
        if d.key() in only:
            cb = (*d.key()[:2], d.command_buffer)
            last[cb] = max(last.get(cb, -1), d.seq)
    return [d for d in ds if d.seq <= last.get((*d.key()[:2], d.command_buffer), -1)]


def _silent(_line: str) -> None:
    pass


@dataclass(kw_only=True)
class Options:
    """What run_pipeline runs; the command-line options of the same names (docs/usage.md)."""
    gpu: bool = True                  # stage A (also off when AIRLEAN_NO_GPU is set)
    sem: bool = True                  # stage B
    hazard: bool = True               # inter-dispatch checks
    symb: bool = False                # stage C
    triage: bool = False
    diffexec: bool = False            # stage D (full run on up to diffexec_max launches)
    diffexec_max: int = 50
    diffexec_time_limit: float = 60.0
    diffexec_sample: int = 4          # default budgeted stage D on risk-ordered sample (0: off)
    diffexec_budget: float = 15.0     # wall-clock budget (s) for the default stage D sample
    precision: bool = False           # the shadow-precision mode (airlean.checks.precision)
    repeats: int = 3
    workers: int = 8
    gpu_workers: int | None = None
    sem_time_limit: float | None = 60   # interpreter seconds per launch signature
    budget: float | None = None    # whole-run wall-clock budget in seconds (--budget)
    threadgroups: str | None = None  # "all" | "auto"; None: all for your own kernels (owner)
    max_per_kernel: int = 0           # analyse at most N launch signatures per kernel (0: all)
    canaries: bool = False            # per-run canaries (airlean.gpu.canary): check and analyze only
    # launch filters (selected()): which launches are validated and reported
    kernels: tuple = ()               # --kernel GLOB
    skip_kernels: tuple = ()          # --skip-kernel GLOB
    after_mark: str | None = None  # --after-mark LABEL
    before_mark: str | None = None  # --before-mark LABEL
    only: set | None = None        # Dispatch.key() the caller chose (the targets)
    shard: tuple[int, int] | None = None  # optional (index, total) shard identity (--shard I/N)
    preview: bool = False             # preview checkers keep their tier (findings.gate_preview)
    witness: bool = False             # witness certificates of DEFINITE findings (airlean.engine.verify)
    allow_gpu: bool = False           # stage A also with --untrusted (airlean.engine.sandbox)
    cache: bool = False               # the result cache (airlean.engine.cache); never with witness
    resume: object | None = None   # True (default journal path) or path to per-run journal (--resume)
    unchanged: frozenset = frozenset()  # --changed-since: (kernel, cache.code_hash) not analysed
    changed_code: frozenset = frozenset()  # risk-ordering priority tier 0: (kernel, code_hash) changed since baseline
    live: object | None = None     # --live-validation: the second run (airlean.gpu.live.LiveRun)
    target_profile: str | None = None  # --target-profile SLUG|"all" (wavecheck portability_check)
    progress: Callable | None = None   # the interpreter's progress callback
    log: Callable = _silent           # one line per stage (print, for the command line)


def _run_builds(rec, gpu: bool) -> list[tuple[str, str, str, str]]:
    """Hardware builds `(gpu_family, macos, macos_build, chip)` that executed this recording/analysis."""
    from airlean.record.reader import iter_meta
    from airlean.tools import doctor
    rec_builds = []
    if rec:
        for m in iter_meta(rec, []):
            e = m.get("env") if m.get("phase") == "start" else None
            if isinstance(e, dict) and (e.get("gpu_family") or e.get("macos") or e.get("macos_build") or e.get("gpu")):
                rec_builds.append((
                    str(e.get("gpu_family") or ""),
                    str(e.get("macos") or ""),
                    str(e.get("macos_build") or ""),
                    str(e.get("gpu") or ""),
                ))
    builds = (rec_builds + ([doctor.current_build()] if gpu else [])) if rec_builds else [doctor.current_build()]
    return list(dict.fromkeys(builds))


def _foreign_recording_build(rec) -> bool:
    """True when `rec` recorded hardware/OS build metadata that differs from this host's GPU/OS,
    so host-measured math/reciprocal tables must not be used during Stage B/C/D."""
    if not rec:
        return False
    from airlean.record.reader import iter_meta
    from airlean.tools import doctor
    cur_fam, cur_mac, cur_bld, cur_chip = doctor.current_build()

    def _norm_mac(s: str) -> str:
        parts = s.split(".")
        return f"{parts[0]}.{parts[1]}" if len(parts) >= 2 else s

    for m in iter_meta(rec, []):
        e = m.get("env") if m.get("phase") == "start" else None
        if not isinstance(e, dict):
            continue
        fam = str(e.get("gpu_family") or "").strip().lower()
        mac = _norm_mac(str(e.get("macos") or "").strip())
        bld = str(e.get("macos_build") or "").strip().upper()
        chip = str(e.get("gpu") or "").strip()
        if fam and cur_fam and fam != cur_fam.lower():
            return True
        if chip and cur_chip and chip != cur_chip:
            return True
        if bld and cur_bld and bld != cur_bld.upper():
            return True
        if mac and cur_mac and mac != _norm_mac(cur_mac):
            return True
    return False


def _cap_untested_builds(findings, builds: list[tuple[str, str, str, str]]) -> None:
    for build in builds:
        cap_untested(findings, build=build)


def run_pipeline(ds: list, rec=None, opts: Options | None = None) -> Analysis:
    """Every analysis of the recorded dispatches `ds` of recording `rec` (None: dispatches
    without a recording, so nothing is chained and the inter-dispatch checks do not run). The
    one pipeline of every entry point; it prints nothing but opts.log lines."""
    prev_no_tables = os.environ.get("AIRLEAN_NO_HOST_TABLES")
    foreign = _foreign_recording_build(rec)
    if foreign:
        os.environ["AIRLEAN_NO_HOST_TABLES"] = "1"
    try:
        with seal.session() as seal_log:
            return _run_pipeline(ds, rec, opts, seal_log)
    finally:
        if foreign:
            if prev_no_tables is None:
                os.environ.pop("AIRLEAN_NO_HOST_TABLES", None)
            else:
                os.environ["AIRLEAN_NO_HOST_TABLES"] = prev_no_tables


def _run_pipeline(ds: list, rec, opts: Options | None, seal_log) -> Analysis:
    o = opts or Options()
    no_gpu = ("--no-gpu" if not o.gpu else
              "AIRLEAN_NO_GPU is set" if os.environ.get("AIRLEAN_NO_GPU") else
              "--untrusted without --allow-gpu" if untrusted() and not o.allow_gpu else "")
    gpu = not no_gpu
    only = selected(ds, rec, o)
    if only is not None:
        o.log(f"filters: {len(only)} of {len(ds)} launches selected")
    from airlean.engine.cache import code_hash
    code = {d.key(): (d.kernel, code_hash(d)) for d in ds if only is None or d.key() in only}
    skipped = Counter(c for c in code.values() if c[1] and c in o.unchanged)
    unchanged: frozenset[Any] = frozenset()
    if skipped:
        unchanged = frozenset(k for k, c in code.items() if c in skipped)
        only = {k for k, c in code.items() if c not in skipped}
        o.log(f"--changed-since: {sum(skipped.values())} launches of {len(skipped)} kernels whose code "
              f"is unchanged are not analysed")
    canaries = None
    if o.canaries and gpu:
        # they overlap the analysis; the racy pair needs the ordering checker's DEFINITE path
        # (interpreter access sets)
        from airlean.gpu import canary
        canaries = canary.start(ordering=o.sem and o.hazard)
    if o.sem:
        leanstageb.ready()
    if o.symb and o.sem:
        _require_symbcheck()
    t0 = time.time()
    deadline = (time.monotonic() + o.budget) if o.budget is not None else None
    changed_code = o.changed_code
    if not changed_code and o.unchanged:
        changed_code = frozenset(c for c in code.values() if c[1] and c not in o.unchanged)
    ctx = None
    ctx_a = None
    ctx_b = None
    # a certificate needs the AIR file of this run
    ctx_opts = {"gpu": gpu, "sem": o.sem, "repeats": o.repeats, "symb": o.symb,
                "sem_time_limit": o.sem_time_limit, "threadgroups": o.threadgroups}
    if o.cache and not o.witness:
        from airlean.engine.cache import context, context_a, context_b
        ctx = context(ctx_opts)
        ctx_a = context_a(repeats=o.repeats)
        ctx_b = context_b(sem_time_limit=o.sem_time_limit, symb=o.symb, threadgroups=o.threadgroups)
    run_journal = None
    if o.resume and not o.witness:
        from airlean.engine.cache import context
        from airlean.engine.journal import RunJournal, default_journal_path, recording_stamp
        jctx = ctx or context(ctx_opts)
        if isinstance(o.resume, (str, Path)):
            jpath = Path(o.resume)
        elif rec and (o.shard is not None or only is None or only):
            jpath = default_journal_path(rec, shard=o.shard, only=only)
        else:
            jpath = None
        if jpath is not None:
            run_journal = RunJournal(jpath, jctx, recording_stamp(rec, ds=ds))
            if run_journal.resumed_count:
                o.log(f"--resume: loaded {run_journal.resumed_count} completed launch result(s) from {jpath}")
    crashed_imgs: set = set()
    if rec:
        pre_imgs = meta_images(rec)
        crashed_imgs = {k for k, im in pre_imgs.items() if im.get("crashed")}
        if crashed_imgs:
            from airlean.record.reader import completed_command_buffers
            done_cbs = completed_command_buffers(rec)
            for d in ds:
                if (d.pid, d.epoch) in crashed_imgs and (d.pid, d.epoch, d.command_buffer) not in done_cbs:
                    for b in d.buffers:
                        b.data_valid = False
                    for r in d.resources:
                        r.data_valid = False
                    d.extra["uncompleted_crash"] = True
    res = analyze_dispatches(ds, gpu=gpu, sem=o.sem, repeats=o.repeats,
                             sem_time_limit=o.sem_time_limit, progress=o.progress,
                             workers=o.workers, symb=o.symb, triage=o.triage,
                             gpu_workers=o.gpu_workers, rec=rec, only=only,
                             threadgroups=o.threadgroups, witness=o.witness, cache_ctx=ctx,
                             cache_ctx_a=ctx_a, cache_ctx_b=ctx_b,
                             unchanged=unchanged, deadline=deadline, budget=o.budget,
                             changed_code=changed_code, journal=run_journal)
    n = len(ds) if only is None else len(only)
    o.log(f"analysed {n} launches in {time.time() - t0:.1f} s"
          + (f"; the result cache served {res.coverage.from_cache} of them" if ctx else ""))
    res.coverage.inter_dispatch = _hazard(rec, o, gpu, res, deadline=deadline)
    if only is not None:
        # the inter-dispatch checks saw every dispatch; report what concerns the selected ones
        cbs = {(*d.key()[:2], d.command_buffer) for d in ds if d.key() in only}
        res.findings = [f for f in res.findings if _reported(f, only, cbs)]
    # the caps, before stage D merges its findings in: on the hazard findings merged above, and
    # on the preview checkers' findings of every stage (Apple code first)
    builds = _run_builds(rec, gpu)
    cap_apple(res.findings, {d.key(): why for d in ds if (why := apple_origin(d))})
    _cap_untested_builds(res.findings, builds)
    gate_preview(res.findings, o.preview)
    budget_hit = (deadline is not None and time.monotonic() >= deadline) or any(
        "stopped at --budget" in u for u in res.status.untrusted)
    if budget_hit and not any("stopped at --budget" in u for u in res.status.untrusted):
        label = f" ({o.budget:g} s)" if o.budget is not None else ""
        res.status.untrusted.append(f"stopped at --budget{label}; analysis incomplete")
    whole = not res.status.interrupted and not budget_hit     # else: report the findings so far, at once
    if o.diffexec and gpu and whole:
        # ds retains its (lazy) snapshots throughout analyze_dispatches; avoid re-parsing the JSONL
        run_diffexec(ds, o, res, rec, only, deadline=deadline, builds=builds)
    elif not o.diffexec and o.sem and o.diffexec_sample > 0 and gpu and whole:
        _run_diffexec_sample(ds, o, res, rec, only, deadline=deadline, builds=builds)
    if o.precision and whole:
        run_precision(ds, o, res, rec, only)
    if o.target_profile and whole:
        _run_portability(ds, o, res, only)
    from airlean.hazard.apicheck import promote_residency
    promote_residency(res.findings, {d.key(): d for d in ds}, meta_images(rec) if rec else {},
                      rec if rec and Path(rec).is_file() else None)
    if o.sem:
        _replay_late_findings(res, ds, rec, witness=o.witness)
    live_note = ""
    if o.live is not None and whole:
        from airlean.gpu import live
        found, live_note = live.findings(o.live, ds)
        res.findings += found
    if rec:
        from airlean.checks import buildfail, kernelid
        from airlean.gpu import opcheck
        res.findings += buildfail.findings(rec)
        kid_fs = kernelid.findings(rec, ds)
        if only is not None:
            cbs = {(*d.key()[:2], d.command_buffer) for d in ds if d.key() in only}
            kid_fs = [f for f in kid_fs if _reported(f, only, cbs)]
        res.findings += kid_fs
        if whole:
            op_fs = opcheck.findings(rec, ds, fresh_replay=gpu)
            if only is not None:
                cbs = {(*d.key()[:2], d.command_buffer) for d in ds if d.key() in only}
                op_fs = [f for f in op_fs if _reported(f, only, cbs)]
            res.findings += op_fs
    # again on what stage D and the later passes added (all are idempotent)
    cap_apple(res.findings, {d.key(): why for d in ds if (why := apple_origin(d))})
    _cap_untested_builds(res.findings, builds)
    gate_preview(res.findings, o.preview)
    res.findings = guard_tiers(sorted(res.findings, key=finding_order), res.stats)
    verify_seals(res.findings, seal_log)
    _fill_lean_reason_counts(res.coverage, res.stats)
    label_owners(res.findings, {d.key(): d for d in ds})
    label_known(res.findings)
    # findings of the other stages on code stage B ran (inter-dispatch, stage D, stage A)
    anchor(res.findings, lambda f: res.air.get((f.kernel, (f.details or {}).get("code"))))
    kept = {id(f) for f in res.findings if f.tier in (CONFIRMED, DEFINITE)}
    res.certificates = [(f, c) for f, c in res.certificates if id(f) in kept]
    c = res.coverage
    res.kernels = sorted({x for k, x in code.items() if only is None or k in only}, key=str)
    res.skipped = skipped
    if canaries is not None and not whole:
        c.gpu_validation = f"ran; self-check not finished ({INTERRUPTED})"
    elif canaries is not None:
        from airlean.gpu import canary
        missed = canary.failures(canaries)
        res.status.tool_failures += missed
        c.gpu_validation = ("ran; self-check FAILED (a planted bug was not reported)" if missed
                            else "ran; self-check passed")
    elif not gpu:
        c.gpu_validation = f"not run ({no_gpu})"
    if live_note:
        c.gpu_validation = "; ".join(x for x in (c.gpu_validation, live_note) if x)
    # --no-sem leaves every launch "not analysed" on purpose: stage A is then the analysis, and
    # nothing was analysed when no replay of it completed (--no-gpu as well: on purpose)
    replayed = res.stats["gpu:ok"] + res.stats["gpu:validation"]
    empty_shard = (
        o.shard is not None
        and o.only is not None
        and len(o.only) == 0
        and not (o.kernels or o.skip_kernels or o.after_mark or o.before_mark)
    )
    if c.launches and not empty_shard and (c.none_analysed() if o.sem else gpu and not replayed):
        hint = (_filter_hint(ds, o) if c.not_analysed.get(FILTERED) == c.launches else
                "; no kernel code changed since the baseline (--changed-since)"
                if c.not_analysed.get(UNCHANGED) == c.launches else
                "; the interpreter is off (--no-sem) and no GPU replay completed" if not o.sem else
                "; most are Apple code, analysed only with --apple-air"
                + (f" (the GPU replay checked {c.apple_replayed})" if c.apple_replayed else "")
                if (c.not_analysed.get(APPLE_CODE, 0) + c.apple_replayed) * 2 > c.launches else "")
        res.status.untrusted.append(f"none of the {c.launches} recorded launches was analysed{hint}")
    if rec:         # lost lines, crashed processes, unrecorded children, late load
        imgs = meta_images(rec)
        if any(im.get("crashed") for im in imgs.values()):
            c.crashed = True
        gaps = recording_gaps(rec, ds, imgs)
        res.status.untrusted += gaps
        c.recording += gaps
        c.recorder_counts = recorder_counts(ds, imgs)
        c.recorder += recorder_notes(imgs, c.recorder_counts)
    c.recorder += validation_blind_spots(ds)
    if run_journal is not None and whole and not res.status.tool_failures:
        run_journal.mark_complete()
    return res


def validation_blind_spots(ds: list) -> list[str]:
    """Coverage notes for documented Metal shader-validation blind spots: pipelines loaded from
    Metal binary archives, and launches using sparse resources / sparse residency."""
    def _fmt(hits: list) -> str:
        ks = sorted({d.kernel for d in hits})
        ex = ", ".join(ks[:3]) + (", ..." if len(ks) > 3 else "")
        return f"{len(hits)} launches of {len(ks)} kernels ({ex})"

    archives = [d for d in ds if (d.extra or {}).get("binary_archives")]
    sparse = [d for d in ds if (d.extra or {}).get("sparse") or (d.extra or {}).get("sparse_resources")
              or any(isinstance(t, dict) and t.get("sparse") for t in (d.extra or {}).get("textures") or ())
              or any((b.extra or {}).get("sparse") for b in d.buffers)]
    out = []
    if archives:
        out.append(f"shader validation does not instrument pipelines from binary archives: {_fmt(archives)}")
    if sparse:
        out.append(f"shader validation does not check sparse resource residency: {_fmt(sparse)}")
    return out


def _filter_hint(ds: list, o: Options) -> str:
    """Why the filters chose no launch: a --kernel glob that matches no recorded kernel is named
    with up to 5 recorded kernels that contain its longest literal part (all of them if none do)."""
    names = sorted({d.kernel for d in ds})
    globs = [g for g in o.kernels if not any(fnmatchcase(n, g) for n in names)]
    if not globs:
        return "; the filters chose none"
    g = globs[0]
    text = max(re.split(r"[*?\[\]]", g), key=len)
    near = [n for n in names if text and text in n]
    listed = ", ".join((near or names)[:5]) + (", ..." if len(near or names) > 5 else "")
    return (f"; no recorded kernel matches --kernel {g!r} ("
            + (f"recorded kernels with {text!r}: " if near else "recorded kernels: ") + listed + ")")


def selected(ds: list, rec, o: Options) -> set | None:
    """Dispatch.key() of the launches the filters of `o` choose; None without filters. Marks
    (recorder.marks) choose launches of the process image that set them: --after-mark from
    the first launch after the mark on, --before-mark those before it."""
    if not (o.kernels or o.skip_kernels or o.after_mark or o.before_mark or o.only is not None
            or o.max_per_kernel):
        return None
    keep = [d for d in ds if (o.only is None or d.key() in o.only)
            and (not o.kernels or any(fnmatchcase(d.kernel, g) for g in o.kernels))
            and not any(fnmatchcase(d.kernel, g) for g in o.skip_kernels)]
    if o.after_mark or o.before_mark:
        from .record.recorder import marks
        mk = marks(rec) if rec else {}
        check_names("mark", [m for m in (o.after_mark, o.before_mark) if m], mk)
        for label, after in ((o.after_mark, True), (o.before_mark, False)):
            if label:
                m = mk[label]
                keep = [d for d in keep if d.key()[:2] == m[:2] and (d.seq >= m[2]) == after]
    if o.max_per_kernel:
        keep = per_kernel(keep, o.max_per_kernel)
    return {d.key() for d in keep}


def per_kernel(ds: list, n: int) -> list:
    """The launches of at most `n` launch signatures per kernel and code (--max-per-kernel):
    the first, the last and evenly spaced ones between, in recording order. A launch that
    shares a kept signature is kept too (the interpreter runs the signature once)."""
    sig = {d.key(): launch_signature(d) for d in ds}
    by_code: dict = {}
    for d in ds:
        by_code.setdefault((d.kernel, code_id(d)), {}).setdefault(sig[d.key()])
    kept = set()
    for sigs in by_code.values():
        sigs = list(sigs)
        if len(sigs) > n:
            step = (len(sigs) - 1) / (n - 1) if n > 1 else 0
            sigs = [sigs[round(i * step)] for i in range(n)]
        kept.update(sigs)
    return [d for d in ds if sig[d.key()] in kept]


def _reported(f, only: set, cbs: set) -> bool:
    """Whether a finding of a filtered run is reported: it names a selected launch (an
    inter-dispatch finding: either of its two), its failed command buffer held one, or it names
    no launch."""
    det = f.details or {}
    if of_finding(f, dict.fromkeys(only, True)):
        return True
    if det.get("cb") is not None:
        return any(k in cbs for k in ((det.get("pid"), det.get("epoch", 0), det["cb"]), (0, 0, det["cb"])))
    return f.witness is None and all(det.get(s) is None for s in ("seq", "seq_a", "seq_b", "seq_p", "seq_q"))


def _hazard(rec, o: Options, gpu: bool, res: Analysis, *, deadline=None) -> str:
    """Run the inter-dispatch checks (airlean.hazard) on the recording's ordering trace and
    say what they covered."""
    if not rec:
        return ""
    if not o.hazard:
        return "not checked (--no-hazard)"
    if res.status.interrupted:
        return f"not checked ({INTERRUPTED})"
    if deadline is not None and time.monotonic() >= deadline:
        return f"not checked ({BUDGET})"
    from .hazard import events_path, merge_into
    if not events_path(rec).exists():
        return "not checked (no events file)"
    t1 = time.time()
    n = len(res.not_analysed)
    stage_cb = getattr(o.progress, "stage", None) if o.progress is not None else None
    hz_progress = ((lambda i, total, _p, _v: stage_cb("inter-dispatch", i + 1, total, "pairs"))
                   if stage_cb is not None else None)
    eff_tl = o.sem_time_limit
    if deadline is not None:
        eff_tl = min(eff_tl or 60.0, max(0.5, deadline - time.monotonic()))
    # the access-set runs are interpreter runs: the same time limit (--quick, --sem-time-limit);
    # a cut run cannot clear a pair (hazard.access.decide: SUSPECT without an observed conflict)
    hz = merge_into(res, rec, sem=o.sem, gpu=gpu, time_limit=eff_tl,
                    workers=o.workers, progress=hz_progress)
    o.log(f"inter-dispatch checks: {len(hz)} finding(s) in {time.time() - t1:.1f} s")
    if any(" events file" in w for w in write_failures(rec)):
        # a lost events line can be a lost barrier: no ordering verdict above SUSPECT
        for f, tier in zip(hz, cap_strong(hz, [True] * len(hz))):
            if tier != f.tier:
                res.stats["hazard:" + f.tier] -= 1
                res.stats["hazard:" + tier] += 1
                f.details["lost_events"] = True
                f.message += f" [{tier.upper()}: the recorder lost events lines; {f.tier.upper()} otherwise]"
                f.tier = tier
        return "partly checked (the recorder lost events lines; findings capped at SUSPECT)"
    if any(k == "<inter-dispatch>" for k, _ in res.not_analysed[n:]):
        return "not checked (the checker failed, see the report)"
    return "checked"


def _run_diffexec_sample(ds, o: Options, res: Analysis, rec=None, only: set | None = None,
                         *, deadline: float | None = None,
                         builds: list[tuple[str, str, str, str]] | None = None) -> None:
    """Default budget-limited Stage D: score already-disassembled AIR files by compiler-miscompile
    risk (bfloat conversions, SIMD-group ops, emulated 64-bit ops) and compare up to
    `o.diffexec_sample` highest-risk launches within `o.diffexec_budget` seconds."""
    if not res.air or o.diffexec_sample <= 0 or o.diffexec_budget <= 0:
        return
    if deadline is not None and time.monotonic() >= deadline:
        return
    from airlean.gpu.diffexec import dispatch_risk_bonus, risk_score
    air_info: dict = {}
    for ck, ll_path in res.air.items():
        air_info[ck] = risk_score(ll_path)
    # Pick candidate (kernel, code_id) keys ordered by (-risk_score, first appearance),
    # combining AIR patterns with dispatch-level risk (linked pipelines, buffers_before, relaxed-math).
    scores: dict = {}
    first_pos: dict = {}
    by_ck: dict = {}
    for pos, d in enumerate(ds):
        if only is not None and d.key() not in only:
            continue
        if apple_origin(d):
            continue
        ck = (d.kernel, code_id(d))
        if ck not in air_info:
            continue
        sc, air_tags = air_info[ck]
        d_sc, _tags = dispatch_risk_bonus(d, air_tags)
        tot = sc + d_sc
        if tot <= 0:
            continue
        if tot > scores.get(ck, 0):
            scores[ck] = tot
        first_pos.setdefault(ck, pos)
        by_ck.setdefault(ck, []).append(d.key())
    if not by_ck:
        return
    ranked = sorted(by_ck, key=lambda ck: (-scores[ck], first_pos[ck]))
    # Keep up to 2x sample distinct kernels as candidates in case a higher-ranked one is skipped.
    cand_keys = {k for ck in ranked[:max(o.diffexec_sample * 2, o.diffexec_sample)] for k in by_ck[ck]}
    stage_deadline = time.monotonic() + o.diffexec_budget
    if deadline is not None:
        stage_deadline = min(stage_deadline, deadline)
    tl = min(o.diffexec_time_limit, o.diffexec_budget)
    run_diffexec(ds, o, res, rec, cand_keys,
                 max_n=o.diffexec_sample, time_limit=tl, deadline=stage_deadline,
                 priority=scores, tag="diffexec (risk sample)",
                 **({"builds": builds} if builds is not None else {}))


def run_diffexec(ds, o: Options, res: Analysis, rec=None, only: set | None = None,
                 *, max_n: int | None = None, time_limit: float | None = None,
                 deadline: float | None = None, priority: dict | None = None,
                 tag: str = "diffexec",
                 builds: list[tuple[str, str, str, str]] | None = None) -> None:
    """Stage D (airlean.gpu.diffexec): compare the GPU with the interpreter on launches whose inputs
    are exact (of `only`, when given); findings (kind gpu-interp-mismatch) are merged into `res`."""
    from airlean.gpu.diffexec import DiffOptions, diff_dispatches
    t0 = time.time()
    eff_tl = o.diffexec_time_limit if time_limit is None else time_limit
    dopts, chain = DiffOptions(time_limit=eff_tl), True
    apple = {d.key(): why for d in ds if (why := apple_origin(d))}
    if only is not None:
        # chain here, so that stage D compares the selected launches only (and only they keep
        # their reconstructed inputs)
        from airlean.gpu.check import check_dispatches, with_reconstructed_inputs
        chks = check_dispatches(chain_sources(ds, only), validate=False, plain_isolate=dopts.isolate,
                                dedupe=False, events=recording_events(rec),
                                keep=lambda c: (id(c), 0) if c.dispatch.key() in only else None)
        ds, chain = [with_reconstructed_inputs(c.dispatch, c) for c in chks if c.dispatch.key() in only], False
    if priority:
        ds = [d for _, d in sorted(enumerate(ds),
                                   key=lambda t: (-priority.get((t[1].kernel, code_id(t[1])), 0), t[0]))]
    rs = diff_dispatches(ds, max_n=o.diffexec_max if max_n is None else max_n, per_kernel=1,
                         opts=dopts, chain=chain, rec=rec, deadline=deadline)
    n = sum(r.status == "compared" for r in rs)
    new = [f for r in rs for f in r.findings]
    res.stats["diffexec_compared"] = n
    # Cap stage D findings before merging so a later-capped copy never replaces an uncapped finding.
    cap_apple(new, apple)
    if builds is not None:
        _cap_untested_builds(new, builds)
    gate_preview(new, o.preview)
    # one finding per key, the stronger tier wins: a finding stage D observed on the GPU (e.g. a
    # misaligned load, CONFIRMED) replaces the interpreter's weaker copies, but a weaker stage-D
    # copy never replaces a stronger one. The findings already in the list are not merged with
    # each other: inter-dispatch findings of different launches can share a key.
    # (findings.merge_new, decided by verdictcheck)
    kept, won = merge_new(list(res.findings), new)
    res.findings = guard_tiers(sorted(kept + won, key=finding_order), res.stats)
    kinds = ", ".join(f"{k} {sum(f.kind == k for f in new)}" for k in sorted({f.kind for f in new}))
    o.log(f"{tag}: compared {n} launches in {time.time() - t0:.1f}s, "
          f"{len(new)} finding(s){' (' + kinds + ')' if kinds else ''}")


def run_precision(ds, o: Options, res: Analysis, rec=None, only: set | None = None) -> None:
    """The shadow-precision mode (airlean.checks.precision) on the launches with exact inputs (of `only`,
    when given): one per kernel and code, at most precision.MAX_LAUNCHES; its SUSPECT
    precision-loss findings are merged into `res`."""
    from airlean.checks import precision
    from airlean.engine.pipeline import linked_ll_for_dispatch, place_in_source, tag_code
    from airlean.lean.exe import Mismatch
    from airlean.record.reader import read_dispatches

    from .errors import Unsupported
    t0, n, new, seen = time.time(), 0, [], set()
    for d in (ds if ds else (read_dispatches(rec) if rec else ())):
        if n >= precision.MAX_LAUNCHES:
            break
        key = (d.kernel, code_id(d))
        if (only is not None and d.key() not in only) or key in seen or apple_origin(d) \
                or not _inputs_exact(d):
            continue
        try:
            ll, _how = linked_ll_for_dispatch(d, None)
        except Unsupported:
            continue
        if ll is None:
            continue
        seen.add(key)
        n += 1
        try:
            fs, _notes = precision.shadow_run(ll, d)
        except (Mismatch, ToolError):      # Lean failed or refutes: exit 4
            raise
        except Exception as e:  # noqa: BLE001 - an optional stage must not stop the analysis
            o.log(f"precision: {d.kernel} not run ({type(e).__name__}: {e})")
            continue
        place_in_source(fs, d, ll)
        new += tag_code(fs, d)
        res.air.setdefault(key, str(ll))
    res.stats["precision_runs"] = n
    kept, won = merge_new(list(res.findings), new)
    res.findings = sorted(kept + won, key=finding_order)
    o.log(f"precision: {n} launches in {time.time() - t0:.1f}s, {len(new)} precision-loss finding(s)")


def _run_portability(ds, o: Options, res: Analysis, only: set | None = None) -> None:
    """Run Lean `wavecheck portability_check` on selected launches when `--target-profile` is set."""
    from airlean.lean import wavecheck

    target = str(o.target_profile or "").strip()
    if not target:
        return
    seen: set[tuple[str, str, int, int]] = set()
    reports: list[dict[str, Any]] = []
    for d in ds:
        if only is not None and d.key() not in only:
            continue
        tg_dyn = sum(int(v) for v in (d.threadgroup_memory or {}).values() if isinstance(v, int))
        tpt = (list(d.threads_per_threadgroup) + [1, 1, 1])[:3]
        max_threads = max(1, int(tpt[0]) * int(tpt[1]) * int(tpt[2]))
        ck = code_id(d)
        sig = (d.kernel, ck, tg_dyn, max_threads)
        if sig in seen:
            continue
        seen.add(sig)
        air_text = ""
        if (ll_path := res.air.get((d.kernel, ck))) and Path(ll_path).is_file():
            with contextlib.suppress(OSError, UnicodeDecodeError):
                air_text = Path(ll_path).read_text(encoding="utf-8")
        ans = wavecheck.ask(
            "portability_check",
            static_tg_bytes=0,
            dynamic_tg_bytes=tg_dyn,
            uses_bfloat16=("bfloat" in air_text),
            uses_f32_subnormal_sensitive=False,
            uses_tg_lockstep=False,
            uses_relaxed_mp=("atomicrmw" in air_text),
            uses_nax=("air.nax" in air_text or "mpp_tensor" in air_text),
            max_threads_per_tg=max_threads,
            source_ftz=("fast_math_enable" in air_text),
        )
        results = list(ans.get("results") or [])
        if target.lower() != "all":
            tl = target.lower()
            results = [
                r for r in results
                if str(r.get("profile_id", "")).lower() == tl
                or str(r.get("chip", "")).lower() == tl
                or str(r.get("family", "")).lower() == tl
            ]
        incompat = [str(r.get("profile_id")) for r in results if not r.get("compatible", True)]
        reports.append({
            "kernel": d.kernel,
            "seq": d.seq,
            "target_profile": target,
            "all_compatible": len(incompat) == 0,
            "incompatible_profiles": incompat,
            "results": results,
        })
    res.portability = reports
    o.log(f"portability ({target}): checked {len(reports)} unique launch profile(s), "
          f"{sum(not r['all_compatible'] for r in reports)} with incompatibilities")


def _require_symbcheck() -> None:
    """--symbolic needs a current `leaneval` and CaDiCaL (its search and its DEFINITE): stop
    before any work rather than after it (ToolError, exit 4)."""
    from .symb import lean
    lean.require()


def _tensor_ops(r) -> bool:
    """The interpreter stopped on a tensor operation."""
    return "tensor" in (r.unsupported or r.error or "")


def coverage(ds: list[Dispatch], reps: list[Any] | None, only: set[Any] | None = None,
             replays: Sequence[Any] = (), unchanged: frozenset[Any] = frozenset(),
             rec: Any = None, rep_of: dict | None = None) -> Coverage:
    """The coverage of recorded launches `ds` by the interpreter reports `reps` (one per launch
    signature, _sem_parallel); reps None: the interpreter did not run. only: the launches the
    filters chose (None: all); unchanged: those --changed-since left out. replays: the stage A
    results [pid, epoch, seq, status, inputs exact, why not replayable], in the order they came.
    Lean computes the block from these and the recording `ds` was read from
    (airlean.lean.covcheck.run_claims): the launches, their grids, signatures and Apple code are its
    read of the recording. rec None or missing: `ds` written to a temporary recording."""
    keys = [d.key() for d in ds]
    n = Counter(keys)
    reports = [(without_snapshots(r.dispatch).to_dict() if n[r.dispatch.key()] > 1 else None, r)
               for r in reps or ()]
    with contextlib.ExitStack() as stack:
        if rec is None or not Path(rec).is_file():
            tmp = Path(stack.enter_context(tempfile.TemporaryDirectory(prefix="airlean-cov-")))
            rec = tmp / "launches.jsonl"
            with open(rec, "w") as f:
                for d in ds:
                    f.write(without_snapshots(d).to_json() + "\n")
        cl = covcheck.run_claims(reps is not None, keys, only, sorted(unchanged), reports,
                                 list(replays), rec, rep_of=rep_of)

    def part(x):
        d = ds[x[0]]
        return (d.kernel, d.pid, d.seq, x[1], x[2])
    return Coverage(launches=cl["launches"], full=cl["full"], sampled=[part(x) for x in cl["sampled"]],
                    time_limited=[part(x) for x in cl["time_limited"]], generated=cl["generated"],
                    represented=cl["represented"], apple_replayed=cl["apple_replayed"],
                    not_analysed=Counter(cl["not_analysed"]),
                    apple_not_replayed=Counter(cl["apple_not_replayed"]),
                    replay_failed=Counter(cl["replay_failed"]))


def anchor(findings, ll_of: Callable) -> None:
    """Set details["air_anchor"] (output.air_anchor, part of the fingerprint) of the findings
    with an AIR line and no source line, from the .ll file ll_of(finding) names (None: none)."""
    from airlean.report.output import air_anchor
    texts: dict = {}
    for f in findings:
        det = f.details or {}
        if not f.line or f.src or det.get("air_anchor") or not (p := ll_of(f)):
            continue
        if p not in texts:
            try:
                texts[p] = Path(p).read_text()
            except (OSError, UnicodeDecodeError):
                texts[p] = ""
        if a := air_anchor(texts[p], f.line):
            f.details = dict(det, air_anchor=a)


def _stage(f) -> str:
    """The stage that found f. A GPU finding and the interpreter's finding at the same place
    are both kept; the symbolic stage counts as the interpreter (the same finding seen in the
    sampled threadgroups)."""
    src = (f.details or {}).get("source", "sem")
    return "sem" if src == "symb" else src


# --------------------------------------------------------------------------- SUSPECT triage

def _inputs_exact(d: Dispatch) -> bool:
    """Every bound buffer carries the bytes the real run saw (snapshot or chained replay), and
    every bound texture is a 2D texture made from one of them (the interpreter knows no other
    texture's contents, tests/sem_ref/texture.py)."""
    ids = ({b.buffer_id for b in d.buffers if b.exact()}
           | {r.buffer_id for r in (getattr(d, "resources", None) or ()) if r.exact()})
    return all(b.exact() for b in d.buffers) and all(r.exact() for r in d.pointer_targets()) and \
        all(t.get("type") == 2 and t.get("buffer") in ids for t in (d.extra or {}).get("textures") or ())


def _is_benign(f) -> bool:
    det = f.details or {}
    return f.kind == "race" and bool(det.get("benign"))


def dismiss_benign_races(out: Analysis, ds: list, reps: list) -> None:
    """Dismiss proved-benign SUSPECT stage B races by default (same-value writes, identical
    last values, test-and-set flags; lean/AIRLean/Model/BenignRaces.lean). Dismissed findings move
    to `out.dismissed` (reason in `details["triage"]`). Never touches CONFIRMED or DEFINITE."""
    from .dispatch import not_interpreted
    by_key = {d.key(): d for d in ds}
    rep_of = {id(f): r for r in reps for f in r.findings}
    keep = []
    for f in out.findings:
        if f.tier == SUSPECT and (f.details or {}).get("source", "sem") in ("sem", "symb") and _is_benign(f):
            r = rep_of.get(id(f))
            d = by_key.get(r.dispatch.key()) if r is not None else None
            if d is not None and not not_interpreted(d.origin, d) and not _tensor_ops(r):
                f.details = dict(f.details or {}, triage="dismissed: benign race (result does not depend on the order)")
                out.dismissed.append(f)
                out.stats["triage:dismissed-benign"] += 1
                continue
        keep.append(f)
    out.findings = keep


def triage_suspects(out: Analysis, ds: list, reps: list, gres: dict, *, gpu: bool = True,
                    deadline: float | None = None) -> None:
    """Try to promote or dismiss SUSPECT interpreter findings automatically. Promotion needs
    the same evidence as the target tier; dismissed findings move to out.dismissed (reason in
    details["triage"]) and leave the report.

      (a) taint from unknown inputs: handled before stage B -- stage A's chained replay
          reconstructs inputs, and of the launches sharing a signature the interpreter runs one
          whose inputs are all exact (_sem_parallel), so a finding that the real data makes
          DEFINITE already is;
      (b) benign races (same-value writes, every writer's last value equal): also dismissed by
          default (dismiss_benign_races);
      (c) out-of-bounds SUSPECTs on a device buffer of a dispatch with exact inputs: the GPU
          validation replay of that dispatch (stage A's, or a new one) decides. An invalid
          access of the same kind at the same offset of the same binding, in the device or
          constant address space, at an offset no other buffer of the launch is past (the
          report names no buffer) -> CONFIRMED; a clean replay of all threads dismisses a write
          when the claimed access lies outside the whole MTLBuffer (what validation checks),
          and keeps a read with a note (validation misses some reads).
    Dispatches recorded as "(unsupported)" (e.g. MPS pipelines with linked functions) are not
    analysed and their findings are left alone, and so are the findings of launches with
    tensor operations, whose out-of-bounds accesses GPU validation does not see."""
    from .dispatch import not_interpreted
    by_key = {d.key(): d for d in ds}
    rep_of = {}
    for r in reps:
        for f in r.findings:
            rep_of[id(f)] = r
    before = sum(1 for f in out.findings if f.tier == SUSPECT)
    keep = []
    for f in out.findings:
        if f.tier != SUSPECT or (f.details or {}).get("source", "sem") not in ("sem", "symb"):
            keep.append(f)
            continue
        r = rep_of.get(id(f))
        d = by_key.get(r.dispatch.key()) if r is not None else None
        if d is None or not_interpreted(d.origin, d) or _tensor_ops(r):
            keep.append(f)
            continue
        # (b)
        if _is_benign(f):
            f.details = dict(f.details or {}, triage="dismissed: benign race (result does not depend on the order)")
            out.dismissed.append(f)
            out.stats["triage:dismissed-benign"] += 1
            continue
        # (c)
        if gpu and "(unsupported)" not in (d.origin or "") and (deadline is None or time.monotonic() < deadline):
            v = _validation_verdict(f, d, gres.get(d.key()))
            if v == "confirmed":
                f.tier = CONFIRMED
                f.details = dict(
                    f.details or {},
                    observed="gpu-validation",
                    inputs_exact=True,
                    triage=("promoted: the GPU validation replay with exact inputs "
                            "reports an invalid access at the same offset"),
                )
                out.stats["triage:promoted-gpu"] += 1
                keep.append(f)
                continue
            if v == "clean" and f.kind == "oob-read":
                # validation misses some reads past a buffer
                f.details = dict(
                    f.details or {},
                    triage=("kept: the GPU validation replay with exact inputs saw no "
                            "invalid access there, but validation misses some reads"),
                )
                out.stats["triage:kept-gpu-silent"] += 1
            elif v == "clean":
                f.details = dict(
                    f.details or {},
                    triage=("dismissed: the GPU validation replay of every thread "
                            "with exact inputs saw no invalid access there"),
                )
                out.dismissed.append(f)
                out.stats["triage:dismissed-gpu"] += 1
                continue
        keep.append(f)
    keep.sort(key=finding_order)
    out.findings = keep
    out.stats["triage:suspect-before"] += before
    out.stats["triage:suspect-after"] += sum(1 for f in keep if f.tier == SUSPECT)


FILL_MAX = 8        # findings checked by neighbour fill per run (four GPU runs each)


def confirm_by_fill(out: Analysis, ds: list, reps: dict, *, deadline: float | None = None) -> None:
    """Neighbour-fill confirmation (gpucheck.neighbour_fill): a DEFINITE
    interpreter oob-read/oob-write past the end of a device buffer of a launch with exact inputs
    becomes CONFIRMED when the GPU, replayed with sentinels in the bytes after the buffer, reads
    (the outputs follow the sentinel) or writes the claimed bytes. A preview producer
    (findings.gate_preview): without --preview the finding stays DEFINITE (details.promoted_from)."""
    if os.environ.get("AIRLEAN_NO_GPU"):
        return
    from airlean.gpu.check import fill_applies, neighbour_fill
    from airlean.lean import verdict
    by_key = {d.key(): d for d in ds}
    n = 0
    for f in out.findings:
        if deadline is not None and time.monotonic() >= deadline:
            break
        det = f.details or {}
        d = by_key.get(f.witness)
        r = reps.get(f.witness)
        if (f.tier != DEFINITE or det.get("source", "sem") != "sem" or det.get("dead") or d is None
                or r is None or _tensor_ops(r) or "(unsupported)" in (d.origin or "") or n >= FILL_MAX
                or not isinstance(det.get("offset"), int) or det["offset"] < 0):
            continue
        # an out-of-bounds finding on a bound buffer of a launch with exact inputs (Verdict.triageApplies);
        # neighbour_fill asks whether the bytes lie past the buffer (Verdict.fillApplies)
        a = verdict.decide("whether the neighbour fill can check a finding", _triage_request(f, d))
        nbytes = int(det.get("bytes") or 1)
        if not a["applies"] or not fill_applies(d, a["binding"], det["offset"], nbytes):
            continue
        rem_t = 60.0 if deadline is None else min(60.0, max(0.5, deadline - time.monotonic()))
        fill = neighbour_fill(d, a["binding"], det["offset"], nbytes, f.kind == "oob-write",
                              timeout_s=rem_t, line=f.line, rule=str(det.get("rule") or ""))
        n += 1
        out.stats["fill:" + ("observed" if fill and fill["observed"] else "not-observed")] += 1
        if fill and fill["observed"]:
            f.tier = CONFIRMED
            f.details = dict(det, observed="neighbour-fill", inputs_exact=True, fill=fill,
                             promoted_from=DEFINITE)
            what = "wrote" if f.kind == "oob-write" else "read"
            f.message += f" (neighbour fill: the GPU {what} those bytes past the buffer)"
    out.findings.sort(key=finding_order)


def _triage_request(f, d: Dispatch) -> dict:
    """verdictcheck's `triage` request for an interpreter finding on dispatch d (Verdict.triage),
    without the validation replay's status and messages."""
    det = f.details or {}

    def buf(b):
        return [b.index, b.offset, b.length, b.alloc_length or 0, b.buffer_id or "", b.exact()]
    return {"op": "triage", "kind": f.kind, "alloc": str(det.get("alloc", "")), "offset": det.get("offset"),
            "bytes": det.get("bytes"), "size": det.get("size"), "kernel": d.kernel,
            "line": f.line, "rule": str(det.get("rule") or ""),
            "buffers": [buf(b) for b in d.buffers], "targets": [buf(b) for b in d.pointer_targets()],
            "textures": [[t.get("type"), t.get("buffer")] for t in (d.extra or {}).get("textures") or ()],
            "status": "", "messages": [], "sure": False}


def _validation_verdict(f, d: Dispatch, chk) -> str | None:
    """'confirmed' | 'clean' | None for an interpreter finding on dispatch d, decided by
    verdictcheck (`triage`, Verdict.triage) from the validation replay's status and messages
    (stage A's, or a new one) and the launch's bindings; None without a replay when verdictcheck
    says the replay cannot triage it (Verdict.triageApplies)."""
    from airlean.lean import verdict
    req = _triage_request(f, d)
    if not verdict.decide("whether the validation replay triages a SUSPECT", req)["applies"]:
        return None
    from airlean.gpu.check import replay_view
    rd, sure = replay_view(d)
    if chk is None or chk.status in ("duplicate", "duplicate-exact", "not-replayable", "error", "timeout") \
            or not chk.inputs_exact:
        from .gpu.runner import run_on_gpu
        val = run_on_gpu(rd, validation=True, timeout_s=120)
        status, msgs = val.status, val.validation_messages
    else:
        status, msgs = chk.status, chk.messages
    req.update(status=status, messages=list(msgs), sure=sure)
    return verdict.decide("the triage of an out-of-bounds SUSPECT", req)["verdict"]


def write_findings(path: Path, a: Analysis) -> None:
    with open(path, "w") as fh:
        for f in a.findings:
            fh.write(json.dumps(f.to_dict()) + "\n")
