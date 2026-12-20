"""Inter-dispatch / host-side Metal API checker (finding kinds `dispatch-race`, `host-race`,
`unwritten-read`, `launch-limit`, `gpu-error`; host-race is described in host.py, unwritten-read
in unwritten.py).

Modules: trace (the events model), order (the pair type), lean (hazardcheck: the candidate
pairs, the binding facts, the comparisons of access sets and snapshots, the caps and every
tier), access (access sets, sent to Lean as files), bindings (each kernel's AIR for Lean, the GPU
copies Lean makes exact), races (dispatch-race), host (host-race, preview), unwritten (unwritten-read, preview), launch
(launch-limit), gpu_error (gpu-error), replay (GPU confirmation in a worker process). This
module runs them on a recording and re-exports the names other modules and tests use; a test
that patches a constant or function patches it in the module that uses it (races.decide).

Input: a recording (`<rec>.jsonl`, airlean.dispatch) and its ordering trace
(`<rec>.jsonl.events.jsonl`, written by airlean/record/interpose.m; format in docs/usage.md).

dispatch-race
  Two GPU operations (compute dispatches, blit copies / fills) touch the same MTLBuffer, at
  least one of them writes, and nothing the program did orders them:
    * same compute encoder, MTLDispatchTypeConcurrent: no memory barrier between them whose
      scope includes buffers (`memoryBarrierWithScope:` with MTLBarrierScopeBuffers) or whose
      resource list contains the buffer (`memoryBarrierWithResources:count:`), and no
      indirect command with `setBarrier` (the recorder writes it as a barrier event);
    * same serial compute encoder: two indirect commands of one `executeCommandsInBuffer` call
      (the dispatch events' `icb_call`) without a `setBarrier` between them (relation
      `icb-call`; MEASURED to overlap, `hazards.ordering_icb`);
    * different encoders / command buffers / queues: for *untracked* buffers
      (MTLResourceHazardTrackingModeUntracked, or a heap's default), and for tracked buffers
      across queues, when no chain of fences (updateFence -> a waitForFence after it in the
      call order or in the queue: committed or enqueued first), MLX fast-synch
      fence kernels (the encoder of fence_update(F, v) -> the encoder of fence_wait(F, w) on
      the same fence buffer, v >= w; the fence word itself is never a pair), events
      (encodeSignalEvent or setSignaledValue: -> encodeWaitForEvent with value >= the waited
      value), host synchronisation (the program saw a command buffer complete, or a shared
      event reach the signalled value, before a later commit or setSignaledValue:) or
      tracked-resource dependencies orders them, in either direction (the later-encoded
      operation may run first). Two encoders of one queue that bind the same tracked MTLBuffer
      (object identity, never overlapping memory), one of them at an argument not declared
      read-only, are ordered as a whole, in queue order (MEASURED, `hazards.tracked_pass_edge`).
      These rules are lean/AIRLean/Hazard/CmdOrder.lean's: `airlean-bin hazardcheck` enumerates the
      candidate pairs (every one, HazardPairs.pairs_complete) and decides the ordering of
      every pair reported (hazard.lean).
  Serial compute encoders order their dispatches otherwise; blit commands of one encoder are
  taken as ordered. Every "ordered" decision errs towards ordered (generous), so missing a sync object
  can only hide a race, never invent one.

  Tiers (the tiers of every kind here are decided in Lean, hazard.lean,
  lean/AIRLean/Hazard/HazardRules.lean, the comparisons behind them too, HazardConflict.lean,
  HazardUnwritten.lean, HazardCaps.lean; the checkers only gather the observations):
    DEFINITE   byte-exact access sets from the Lean finder (access.run_access, `Finder.Hz`: every
               device byte each dispatch reads, writes or accesses atomically, and whether the
               address or the path depended on unknown data) show a
               write of one operation overlapping a read or write of the other on untainted
               accesses, the written value is known and differs from the value the other side
               would see otherwise (same-value writes are SUSPECT, as inside a dispatch), and
               the pair is unordered by the rules above *and* that kind of pair was observed to
               run unordered on validated hardware profiles (`airlean/hw/profiles/`) in the direction
               of a differing byte (read after
               write, write after read, write after write; docs/apple-gpu.md 6,
               `hazards.ordering*`; Lean's `HazardRules.measured`, a copy of
               `OBSERVED_UNORDERED`). Never for
               tracked buffers across queues (stale 1 in 50 runs), command buffers / queues of
               a process that runs MLX fast-synch fence kernels (`HazardBind.fenceKernels`: their edges
               are modelled, but MLX's CPU stream releases and polls the same word, which the
               recording cannot show), or of a process with a Metal 4 queue (its events are
               not traced), a command buffer whose queue is unknown (created outside the
               recorder's queue hooks: a tracked buffer may order it), a blit in a command
               buffer ahead of the dispatch's in one queue or two blits (never observed to
               overlap, `hazards.ordering_blits`), or a pair in a concurrent encoder whose
               earlier operation is an ordinary dispatch followed by an indirect command
               buffer command up to the later one (never overlapped,
               `hazards.ordering_icb`).
    CONFIRMED  DEFINITE, and a replay of just the pair on the GPU (inputs from the recorded
               snapshots, both in one concurrent encoder) gives a different result without a
               barrier than with one in some run, while the serialised result is stable
               (`replay_pair`).
    SUSPECT    buffer-level overlap only (kernel not analysable, accesses depend on unknown
               data, the run ran out of time, Lean could not take the launch, or the grid has
               more than 65,536 threadgroups and the threadgroups it ran showed no overlap),
               same-value writes,
               or an unordered kind of pair (relation and direction) that was never observed
               to overlap on validated hardware profiles.
  Access sets come from running every threadgroup in the Lean finder (the interpreter's usual
  sample first, then the others, `access._threadgroups`) within the time limit; a launch it
  cannot take has unknown access sets (SUSPECT); only complete, untainted sets can show
  disjoint bytes. The `race` findings of those runs are reported too (source
  "hazard-sem", preview): stage B's rules over every threadgroup run instead of
  a sample, SUSPECT when the run read generated bytes, dropped when stage B already has the
  same (kind, kernel, line) at that tier.
  Never reported: read/read (decided from the AIR before any access-set run: read-only
  arguments, constant address space, and stale bindings the kernel does not declare or that
  sit at a [[function_constant]] argument whose constant is false), buffers a dispatch reaches
  only through a GPU address stored in its bound bytes (the recorder's pointer scan) or a
  useResource call when the kernel's AIR cannot form a pointer from data (no load of a
  pointer-typed value, no inttoptr, no call outside the module and AIR / LLVM intrinsics:
  `HazardAir.formsPointers`), atomic/atomic, pairs on disjoint bytes when both access sets are
  complete and exact, and operations of a command buffer that was never committed (it never
  ran; a recording cut short by a killed or crashed process also lacks the fence waits MLX
  encodes at endEncoding).
  When one command buffer had already completed before the other was committed, or before a
  host step that leads to it (the recorder's completion handler ran, the program never looked),
  in either encoding order, the relation gets the suffix "-serialized" and stays SUSPECT: the
  program may have synchronised in a way the recorder does not see (a semaphore in a
  completion handler, another thread).

launch-limit
  threads per threadgroup above the pipeline's maxTotalThreadsPerThreadgroup or above 1024:
  DEFINITE (MEASURED on validated hardware profiles: the dispatch is skipped silently, no error);
  CONFIRMED when a sentinel replay of the recorded launch shows that no byte of any bound buffer
  changes, while a control launch of the same kernel within the limit on the same bytes changes
  some. Threadgroup memory (static + dynamic of the threadgroup arguments the kernel declares)
  above 32 KiB: SUSPECT up to 64 KiB (MEASURED: correct results on validated profiles), DEFINITE
  above 64 KiB (MEASURED: the bytes past 64 KiB are not kept, no error).

gpu-error
  A command buffer completed with MTLCommandBufferStatusError (page fault, timeout, invalid
  resource, ...). CONFIRMED (observed on the GPU) when the program afterwards submitted work
  that binds buffers the failed command buffer used; SUSPECT otherwise (the program may have
  handled the error).
"""
from __future__ import annotations

import argparse
import json
from collections import defaultdict
from pathlib import Path

from airlean.hazard import apicheck
from airlean.record.reader import fmt_runs, meta_images, read_without_snapshots, runs

from ..dispatch import CONFIRMED, DEFINITE, finding_order, tier_rank
from ..errors import ToolError
from ..lean.exe import Mismatch
from . import lean
from .access import Access, Verdict, access_sets, decide
from .gpu_error import _PROGRAM_ERROR_CODES, check_gpu_errors
from .host import check_host_races
from .launch import DEVICE_MAX_THREADS, M4_TG_MEMORY_WORKS, check_launch_limits
from .order import _uncommitted
from .races import OBSERVED_UNORDERED, check_races
from .replay import confirm_launch_limits, confirm_races
from .trace import STATUS_ERROR, Op, Trace, events_path, load_traces
from .unwritten import check_unwritten

__all__ = [
    "DEVICE_MAX_THREADS", "M4_TG_MEMORY_WORKS", "OBSERVED_UNORDERED",
    "_PROGRAM_ERROR_CODES", "Access", "Op", "Trace", "Verdict",
    "_dispatch_index", "access_sets", "check_races", "check_recording", "decide",
    "events_path", "load_traces", "main", "merge_into",
    "summary", "trace_notes",
]


def _dispatch_index(ds: list) -> dict:
    """Dispatch.key() -> Dispatch."""
    return {d.key(): d for d in ds}


def _dispatch_map(ds: list, traces: dict) -> dict:
    """(pid, epoch, seq) -> Dispatch of the operations of `traces` (lean/AIRLean/Rec/Observe.lean
    reads it so too): lines without a pid belong to the only process image of the events."""
    dmap = _dispatch_index(ds)
    if len(traces) == 1 and not any(k[0] for k in dmap):
        pid, epoch = next(iter(traces))
        dmap = {(pid, epoch, s): d for (_p, _e, s), d in dmap.items()}
    return dmap


def check_recording(rec: str | Path, ds: list | None = None, *, sem: bool = True,
                    gpu: bool = True, time_limit: float = 60.0, max_pairs: int = 200,
                    progress=None, notes: list | None = None, workers: int = 1) -> list:
    """All inter-dispatch findings of a recording (empty when it has no events file). `notes`
    receives (reason, untrusted) for every part of the trace that is missing (trace_notes) and
    for the work the unwritten-read caps skip.
    workers > 1: the access-set runs of the race pairs use a pool of that many processes.
    The candidate pairs and the tiers are Lean's (hazard.lean; ToolError without hazardcheck).
    No ordering verdict is drawn across a gap in a process's events: its dispatch-race, host-race
    and unwritten-read findings are capped at SUSPECT. Without `ds` (the recording's dispatches with their snapshots) the
    dispatches are read without snapshots, and only those of the pairs checked are read whole."""
    if not events_path(rec).exists():
        return []
    imgs = meta_images(rec)
    traces = load_traces(events_path(rec), imgs=imgs)
    full = None
    if ds is None:
        ds, full = read_without_snapshots(rec)
    dmap = _dispatch_map(ds, traces)
    out, lean_notes = [], []
    for t in traces.values():
        fs = check_races(t, dmap, sem=sem, time_limit=time_limit, max_pairs=max_pairs,
                         progress=progress, full=full, workers=workers, notes=lean_notes)
        fs += check_host_races(t, dmap, sem=sem, time_limit=time_limit, full=full)
        if sem:
            fs += check_unwritten(t, dmap, time_limit=time_limit, full=full, notes=notes)
        fs += check_launch_limits(t, dmap) + check_gpu_errors(t, dmap)
        fs = lean.decide(t, dmap, fs, lean_notes)
        api_fs = apicheck.check(t, dmap, imgs.get((t.pid, t.epoch)))
        # Lean's cap (HazardCaps.capTier): no ordering verdict across a gap in the events
        # (api-lifetime rests on complete/host_wait/signal events; api-concurrent and
        # api-validation are direct observations and are not capped).
        to_cap = list(fs) + [f for f in api_fs if (f.details or {}).get("source") == "api-lifetime"]
        capped = lean.cap([(f.kind, f.tier, False, True) for f in to_cap]) if t.lost else ()
        for f, tier in zip(to_cap, capped):
            if tier != f.tier:
                f.tier = tier
                f.details["events_gap"] = fmt_runs(t.lost)
                f.message += (f" [events of this process are missing (n {fmt_runs(t.lost)}): "
                              f"no ordering verdict across them]")
        out += fs + api_fs
    if notes is not None:
        notes += lean_notes + trace_notes(traces, dmap, imgs)
    if gpu:
        confirm_launch_limits(out, dmap)
        confirm_races(out, dmap, full=full)
    out.sort(key=lambda f: tier_rank(f.tier))
    return out


def trace_notes(traces: dict, dmap: dict, imgs: dict) -> list:
    """(reason, untrusted) for each loss in the ordering trace of each process image: gaps in
    its events, dispatches the events name whose lines are missing (and the reverse: the events
    file was cut), and operations not checked because their command buffer was never committed.
    Those are a loss only in an image with a start line and no exit line (it crashed, was
    killed or its recording was cut, so they may have run); otherwise the program abandoned
    them, or nothing is known (no meta lines: a fork child, a hand-made recording)."""
    out = []
    lines: dict = defaultdict(set)
    for p, e, s in dmap:
        lines[(p, e)].add(s)
    for k in sorted(traces.keys() | lines.keys()):
        t = traces.get(k) or Trace(*k)
        im = imgs.get(k) or dict(starts=0, exited=False, lost=set())
        who = f"process {k[0]} (epoch {k[1]})"
        if t.guard_efaults:
            out.append((f"{len(t.guard_efaults)} system call(s) of {who} failed with EFAULT on a "
                        f"page the guard mode protected; the program may have run differently "
                        f"than it would without the guard", True))
        if t.lost:
            n = sum(b - a + 1 for a, b in t.lost)
            out.append((f"{n} events line(s) of {who} are missing (n {fmt_runs(t.lost)}); its "
                        f"dispatch races are capped at SUSPECT", True))
        named = {op.seq for op in t.ops if op.kind == "dispatch" and op.seq is not None}
        gone = sorted(named - lines[k] - im["lost"])
        if gone:
            out.append((f"the events of {who} name {len(gone)} dispatch(es) whose lines are "
                        f"missing (seq {fmt_runs(runs(gone))}); they were not analysed", True))
        if t.lost:
            continue    # the gap note covers the events below
        silent = sorted(lines[k] - named)
        # Metal 4 dispatches write no events on purpose (interpose.m, "Metal 4")
        m4 = [q for q in silent if "mtl4" in (getattr(dmap.get((*k, q)), "origin", "") or "").split()]
        if m4:
            out.append((f"{len(m4)} Metal 4 dispatch(es) of {who} (seq {fmt_runs(runs(m4))}) were "
                        f"not checked against other GPU operations: Metal 4 ordering is not "
                        f"modelled", False))
            silent = sorted(set(silent) - set(m4))
        if silent:
            out.append((f"{len(silent)} dispatch(es) of {who} have no events (seq "
                        f"{fmt_runs(runs(silent))}); they were not checked against other GPU "
                        f"operations", True))
        dropped = [op for op in t.ops if _uncommitted(t, op)]
        if dropped:
            seqs = sorted(op.seq for op in dropped if op.kind == "dispatch")
            what = f"dispatch seq {fmt_runs(runs(seqs))}" if seqs else "blits only"
            cut = im["starts"] and not im["exited"]
            out.append((f"{len(dropped)} GPU operation(s) of {who} in command buffers never "
                        f"committed were not checked ({what})" + (
                            "; the process has no exit line (it crashed, was killed or its "
                            "recording was cut), so they may have run" if cut else ""), bool(cut)))
    return out


def merge_into(analysis, rec: str | Path, *, sem: bool = True, gpu: bool = True,
               time_limit: float = 60.0, workers: int = 1, progress=None) -> list:
    """Run the checker on recording `rec` and add its findings to an analyze.Analysis (stats
    "hazard:<tier>") and its notes on lost parts of the trace to the coverage block (the
    untrusted ones also to the run status, exit 3). Returns the new findings."""
    notes: list = []
    try:
        fs = check_recording(rec, sem=sem, gpu=gpu, time_limit=time_limit, notes=notes,
                             workers=workers, progress=progress)
    except (ToolError, Mismatch):
        raise       # a damaged recording or Lean failure/mismatch (exit 4), not a failure of this stage
    except Exception as e:  # noqa: BLE001 - an optional stage must not lose the other results
        why = f"hazard check failed: {type(e).__name__}: {e}"[:300]
        analysis.not_analysed.append(("<inter-dispatch>", why))
        analysis.status.tool_failures.append(f"the inter-dispatch checker failed ({why})")
        return []
    for why, untrusted in notes:
        analysis.coverage.recording.append(why)
        if untrusted:
            analysis.status.untrusted.append(why)
    # races of the access-set runs that stage B already reported at the same or a stronger
    # tier add nothing
    have = {}
    for f in analysis.findings:
        k = (f.kind, f.kernel, f.line)
        have[k] = min(have.get(k, 9), tier_rank(f.tier))
    fs = [f for f in fs if (f.details or {}).get("source") != "hazard-sem"
          or tier_rank(f.tier) < have.get((f.kind, f.kernel, f.line), 9)]
    for f in fs:
        analysis.stats["hazard:" + f.tier] += 1
    # no merge by Finding.key(): launch-limit findings of different launches share one key
    analysis.findings = sorted(list(analysis.findings) + fs, key=finding_order)
    return fs


def summary(rec: str | Path) -> dict:
    """Counts of what the ordering trace holds (for reports and tests)."""
    traces = load_traces(events_path(rec))
    s = defaultdict(int)
    for t in traces.values():
        s["processes"] += 1
        s["command_buffers"] += len(t.cbs)
        s["encoders"] += len(t.encs)
        s["concurrent_encoders"] += sum(1 for e in t.encs.values() if e["concurrent"])
        s["dispatches"] += sum(1 for o in t.ops if o.kind == "dispatch")
        s["blits"] += sum(1 for o in t.ops if o.kind != "dispatch")
        s["barriers"] += sum(len(e["barriers"]) for e in t.encs.values())
        s["fence_waits"] += len(t.fence_waits)
        s["signals"] += len(t.signals)
        s["waits"] += len(t.waits)
        s["untracked_buffers"] += sum(1 for b in t.buffers.values() if b.get("hazard") == "untracked")
        s["failed_command_buffers"] += sum(1 for c in t.cbs.values() if c.get("status") == STATUS_ERROR)
    return dict(s)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="python -m airlean.hazard",
                                 description="inter-dispatch ordering / launch-limit / GPU-error checker")
    ap.add_argument("recording", nargs="?")
    ap.add_argument("--no-sem", action="store_true", help="buffer-level only (no interpreter)")
    ap.add_argument("--no-gpu", action="store_true", help="no GPU confirmation replays")
    ap.add_argument("--all", action="store_true", help="also print SUSPECT findings")
    ap.add_argument("--json", help="write findings as JSONL")
    a = ap.parse_args(argv)
    if not a.recording:
        ap.error("recording required")
    import sys

    from ..errors import TOOL, ToolError
    try:
        print("trace:", summary(a.recording))
        fs = check_recording(a.recording, sem=not a.no_sem, gpu=not a.no_gpu)
    except ToolError as e:
        print(f"airlean.hazard: tool failure: {e}", file=sys.stderr)
        return TOOL
    for f in fs:
        if f.tier in (CONFIRMED, DEFINITE) or a.all:
            print(f"[{f.tier.upper()}] {f.kind} in {f.kernel}: {f.message}")
    if a.json:
        Path(a.json).parent.mkdir(parents=True, exist_ok=True)
        with open(a.json, "w") as fh:
            for f in fs:
                fh.write(json.dumps(f.to_dict()) + "\n")
    return 1 if any(f.tier in (CONFIRMED, DEFINITE) for f in fs) else 0
