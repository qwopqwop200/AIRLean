"""dispatch-race candidates of one process: the pairs hazardcheck enumerates, the AIR prefilter
and the access-set evaluation. Their tiers are Lean's (hazard.lean.decide, HazardRules.raceTier,
from the conflicting bytes of the access sets)."""
from __future__ import annotations

import time
from collections import defaultdict

from airlean.engine.findings import keep_strongest

from ..dispatch import DEFINITE, SUSPECT, Dispatch, Finding
from . import lean
from .access import (
    Access,
    Verdict,
    _blit_access,
    _fmt_ranges,
    _input_bytes,
    _input_bytes_slice,
    _lru,
    access_sets,
    decide,
    refine_for_pair,
    slice_access,
)
from .order import Pair
from .trace import Op, Trace, _opname

# Which (relation, direction) pairs were observed to overlap on validated Apple GPU profiles
# (`airlean/hw/profiles/`, eval/research/probes/hazards.py `ordering`, docs/apple-gpu.md 6;
# Lean's HazardRules.measured holds the same facts
# and decides with them). Direction, for operation a encoded before b: RAW (a writes, b
# reads: b may see the old value), WAR (a reads, b writes: a may see b's value), WAW (both
# write: the final value depends on the order). Each direction was run with a slow first
# operation and a fast second one (`ordering`, `ordering_war`, `ordering_waw`);
# the same relations overlapped in all three.
_OVERLAP = {
    "concurrent-encoder": True,         # tracked or untracked: 49-50/50 runs in each direction
    "concurrent-encoder-partial-barrier": False,  # texture-scope barrier, or a barrier on
                                        # other resources only: 0/50 (all were full)
    "icb-call": True,                   # two commands of one executeCommandsInBuffer call in a
                                        # serial encoder, no setBarrier: 50/50 (ordering_icb)
    "cross-encoder": False,             # two encoders of one command buffer, no fence: 0/50
    "cross-encoder-mtl4": True,         # two Metal 4 encoders of one CB, no barrier/fence: 50/50
    "cross-command-buffer": True,       # one queue, untracked, no sync: 49-50/50
    "cross-queue": True,                # untracked, no sync: 50/50
    "cross-queue-tracked": False,       # tracked, no sync: 0-1/50 (too rare to replay)
}
OBSERVED_UNORDERED = {(rel, d): v for rel, v in _OVERLAP.items() for d in ("RAW", "WAR", "WAW")}


def _binding_of(d: Dispatch | None, bid: str) -> str:
    if d is None:
        return ""
    idx = [str(b.index) for b in d.buffers if b.buffer_id == bid]
    if idx:
        return f"buffer({','.join(idx)})"
    tidx = [str(t["index"]) for t in (d.extra or {}).get("textures") or ()
            if t.get("buffer") == bid or t.get("tex_id") == bid]
    return f"texture({','.join(tidx)})" if tidx else "a resource"


def _shape(p: Pair, da: Dispatch | None, db: Dispatch | None, bid: str, bid2: str | None = None) -> tuple:
    """(kernel, kernel, relation, binding, binding) of a pair: findings are kept per shape."""
    base = (_opname(p.a, da).split(" (")[0], _opname(p.b, db).split(" (")[0], p.relation,
            _binding_of(da, bid), _binding_of(db, bid2 or bid))
    return (*base, "alias") if p.uid2 is not None else base


def check_races(t: Trace, dmap: dict, *, sem: bool = True, time_limit: float = 60.0,
                max_pairs: int = 200, per_key: int = 3, progress=None, full=None,
                workers: int = 1, notes: list | None = None) -> list:
    """dispatch-race candidates for one process: the pairs hazardcheck enumerates (bindings both
    read-only in the AIR are no pair), at most `per_key` of one (kernel, kernel, relation,
    binding, binding) shape and `max_pairs` in all evaluated with the interpreter; a shape's
    later pairs are skipped once one shows conflicting bytes Lean can decide on (an exact
    conflict with known values). Lean keeps the strongest of a shape (hazard.lean.decide). These
    limits only bound the work: a pair not evaluated gives no finding (not checked), never a
    tier. The races of the access-set runs keep the strongest per (kernel, line)
    (findings.keep_strongest, Lean's).
    full(d): dispatch d of dmap with its snapshots, when dmap holds them without
    (recording.read_without_snapshots). workers > 1: the access-set runs go ahead of the
    evaluation in a pool of that many processes. notes: (reason, untrusted) about the pairing."""
    full = _cached(full)
    pairs = []

    def dsp(op):
        return dmap.get((t.pid, t.epoch, op.seq)) if op.kind == "dispatch" else None
    cands = lean.pairs(t, dmap, [] if notes is None else notes)
    shapes: dict = defaultdict(int)
    for p in cands:
        if p.uid2 is not None:
            bid1 = p.a.bufs.get(p.uid) or ""
            bid2 = p.b.bufs.get(p.uid2) or ""
            da, db = dsp(p.a), dsp(p.b)
            k = _shape(p, da, db, bid1, bid2)
            if shapes[k] < per_key:
                shapes[k] += 1
                pairs.append((p, da, db, (bid1, bid2), k))
        else:
            bid = p.b.bufs.get(p.uid) or p.a.bufs.get(p.uid)
            da, db = dsp(p.a), dsp(p.b)
            k = _shape(p, da, db, bid)
            if shapes[k] < per_key:         # only the first per_key of a shape are evaluated
                shapes[k] += 1
                pairs.append((p, da, db, bid, k))
    shown: set = set()          # shapes with a pair whose bytes may make it DEFINITE
    out = []
    races: list = []            # the races of the access-set runs: the strongest per (kernel, line) kept
    # the dispatches whose access sets the loop below asks for, in that order (unless a shape
    # is already DEFINITE): run ahead in the pool
    todo = list({id(d): d for p, da, db, *_ in pairs[:max_pairs] if sem
                 for d in (da, db) if d is not None}.values())
    import os
    pool_tg_threads = max(1, (os.cpu_count() or 1) // max(1, workers))
    ahead = _Ahead(todo, lambda d: (_access_job, (full(d), time_limit, pool_tg_threads)),
                   lambda d: access_sets(full(d), time_limit=time_limit), workers)

    def run(d: Dispatch):
        acc = ahead.get(d)
        races.extend(acc.races)
        return acc
    sets = _lru(run, 24)            # bounded: access sets of big buffers are large

    def acc_of(op: Op, bid: str, uid: int):
        if op.kind != "dispatch":
            return _blit_access(op, bid, uid)
        d = dmap.get((t.pid, t.epoch, op.seq))
        return sets(d) if d is not None and sem else None
    evaluated = 0
    probe_cache: dict = {}
    try:
        for i, (p, da, db, bid, key0) in enumerate(pairs):
            if evaluated >= max_pairs:
                break
            if key0 in shown:
                continue
            evaluated += 1
            if p.uid2 is not None:
                bid1, bid2 = bid
                if p.exact_alias:
                    aa, ab = acc_of(p.a, bid1, p.uid), acc_of(p.b, bid2, p.uid2)
                    sa = slice_access(aa, bid1, p.off_a, p.span, "__alias__")
                    sb = slice_access(ab, bid2, p.off_b, p.span, "__alias__")
                    v = decide(
                        sa, sb, "__alias__",
                        lambda n, _da=da, _db=db, _b1=bid1, _b2=bid2, _oa=p.off_a, _ob=p.off_b, _sp=p.span: (
                            _input_bytes_slice(full(_da), _b1, _oa, min(n, _sp)) if _da else None,
                            _input_bytes_slice(full(_db), _b2, _ob, min(n, _sp)) if _db else None,
                        ),
                    )
                else:
                    v = Verdict(SUSPECT, what="alias", reason="aliasing heap offsets are unknown")
                if progress:
                    progress(i, len(pairs), p, v)
                if v.tier is None:
                    continue
                out.append(_alias_finding(t, p, v, da, db, bid1, bid2, key0))
                if v.tier == DEFINITE:
                    shown.add(key0)
                continue
            if bool((t.buffers.get(p.uid) or {}).get("tex")):
                v = Verdict(SUSPECT, what="texture access", reason="texture contents not snapshotted")
                if progress:
                    progress(i, len(pairs), p, v)
                out.append(_finding(t, p, v, da, db, bid, key0))
                continue
            aa, ab = acc_of(p.a, bid, p.uid), acc_of(p.b, bid, p.uid)
            v = decide(aa, ab, bid, lambda n: (_input_bytes(full(da), bid, n) if da else None,
                                               _input_bytes(full(db), bid, n) if db else None))
            if (v.tier == SUSPECT and not v.bytes_ and sem
                    and ((da is not None and aa is not None and not aa.complete and not aa.error)
                         or (db is not None and ab is not None and not ab.complete and not ab.error))):
                aa2, ab2 = refine_for_pair(full(da) if da is not None else None,
                                           full(db) if db is not None else None,
                                           aa, ab, bid, time_limit=time_limit, probe_cache=probe_cache)
                if aa2 is not aa or ab2 is not ab:
                    v = decide(aa2, ab2, bid, lambda n: (_input_bytes(full(da), bid, n) if da else None,
                                                         _input_bytes(full(db), bid, n) if db else None))
                    if aa2 is not aa and aa2 is not None:
                        races.extend(aa2.races[len(aa.races) if aa is not None else 0:])
                    if ab2 is not ab and ab2 is not None:
                        races.extend(ab2.races[len(ab.races) if ab is not None else 0:])
            if progress:
                progress(i, len(pairs), p, v)
            if v.tier is None:
                continue
            out.append(_finding(t, p, v, da, db, bid, key0))
            if v.tier == DEFINITE:
                shown.add(key0)
    finally:
        ahead.close()
    return out + keep_strongest(races, key=lambda f: (f.kernel, f.line), order=None)


def _op_binding(op: Op, d: Dispatch | None, bid: str) -> str:
    if d is not None:
        return _binding_of(d, bid)
    if op.kind == "indirect_args":
        return "indirect-args"
    if op.kind == "icb_range":
        return "icb-range"
    if op.kind == "icb_exec":
        return "icb-exec"
    return "blit"


def _finding(t: Trace, p: Pair, v: Verdict, da: Dispatch | None, db: Dispatch | None,
             bid: str, key0: tuple) -> Finding:
    """The candidate of pair p with conflict v; its tier is Lean's (obs "race": the
    conflicting bytes, v.witness)."""
    kern = db.kernel if db else (da.kernel if da else "<blit>")
    is_tex = bool((t.buffers.get(p.uid) or {}).get("tex"))
    res_kind = "MTLTexture" if is_tex else "MTLBuffer"
    msg = (f"{_opname(p.a, da)} and {_opname(p.b, db)} both access {res_kind} {bid} "
           f"({_op_binding(p.a, da, bid)} / {_op_binding(p.b, db, bid)}) and are not "
           f"ordered: {p.why}")
    if v.bytes_:
        msg += f"; {v.what} conflict on bytes {_fmt_ranges(v.bytes_)}"
    if v.reason:
        msg += f" [{v.reason}]"
    return Finding(kind="dispatch-race", tier=SUSPECT, kernel=kern, message=msg,
                   dispatch_origin=(db or da).origin if (db or da) else "",
                   address=f"{bid} {_fmt_ranges(v.bytes_)}" if v.bytes_ else bid,
                   details=dict(source="hazard", relation=p.relation, seq_a=p.a.seq, seq_b=p.b.seq,
                                kernel_a=da.kernel if da else p.a.kind, kernel_b=kern,
                                op_a=p.a.kind, op_b=p.b.kind, buffer=bid, pid=t.pid, epoch=t.epoch,
                                conflict=v.what, directions=v.directions, bytes=v.bytes_[:16],
                                code=f"hazard:{key0[0]}->{key0[1]}:{p.relation}:{key0[3]}:{key0[4]}",
                                rule="dispatch-race" if "RAW" in v.directions else "dispatch-race-war-waw"),
                   obs=dict(race=[p.a.n, p.b.n, p.uid, v.witness], shape=key0))


def _alias_finding(t: Trace, p: Pair, v: Verdict, da: Dispatch | None, db: Dispatch | None,
                   bid1: str, bid2: str, key0: tuple) -> Finding:
    """Candidate of an aliased heap-buffer pair (two distinct MTLBuffer uids sharing memory)."""
    kern = db.kernel if db else (da.kernel if da else "<blit>")
    msg = (f"{_opname(p.a, da)} and {_opname(p.b, db)} access aliased MTLBuffers {bid1} and {bid2} "
           f"on heap #{p.heap_uid} ({_binding_of(da, bid1) or 'blit'} / {_binding_of(db, bid2) or 'blit'}) "
           f"and are not ordered: {p.why}")
    bytes_a = [(lo + p.off_a, hi + p.off_a) for lo, hi in v.bytes_] if p.exact_alias else []
    if bytes_a:
        msg += f"; {v.what} conflict on bytes {_fmt_ranges(bytes_a)} of {bid1}"
    if v.reason:
        msg += f" [{v.reason}]"
    return Finding(kind="dispatch-race", tier=SUSPECT, kernel=kern, message=msg,
                   dispatch_origin=(db or da).origin if (db or da) else "",
                   address=f"{bid1}/{bid2} {_fmt_ranges(bytes_a)}" if bytes_a else f"{bid1}/{bid2}",
                   details=dict(source="hazard", relation=p.relation, seq_a=p.a.seq, seq_b=p.b.seq,
                                kernel_a=da.kernel if da else p.a.kind, kernel_b=kern,
                                op_a=p.a.kind, op_b=p.b.kind, buffer=bid1, alias_buffer=bid2,
                                heap_uid=p.heap_uid, alias_exact=p.exact_alias,
                                pid=t.pid, epoch=t.epoch,
                                conflict=v.what, directions=v.directions, bytes=bytes_a[:16],
                                code=f"hazard:{key0[0]}->{key0[1]}:{p.relation}:{key0[3]}:{key0[4]}:alias",
                                rule="dispatch-race" if "RAW" in v.directions else "dispatch-race-war-waw"),
                   obs=dict(alias_race=[p.a.n, p.b.n, p.uid, p.uid2, p.off_a, p.off_b,
                                        bool(p.exact_alias), v.witness], shape=key0))


def _access_job(args) -> Access:
    """access_sets in a pool worker (_Ahead)."""
    d, time_limit, tg_threads = args
    return access_sets(d, time_limit=time_limit, tg_threads=tg_threads)


class _Ahead:
    """local(x) for the items of `todo`, computed in that order up to 2 * `workers` items ahead
    of the caller in a pool of `workers` processes (job(x) -> (function, argument) to submit).
    The pool starts once the items computed here took START seconds (a small recording is not
    worth starting processes for). get(x) waits for x's result; it computes x here when x is
    not ahead (not in `todo`, asked again, no pool) or the pool failed. Asking for x drops the
    items before it in `todo` that were never asked for (a shape already DEFINITE)."""
    START = 2.0

    def __init__(self, todo: list, job, local, workers: int):
        self.todo, self.job, self.local, self.workers = todo, job, local, workers
        self.pos = {id(x): i for i, x in enumerate(todo)}
        self.futs: dict = {}            # position in todo -> future
        self.next = 0                   # next position to submit
        self.spent = 0.0                # seconds spent computing here
        self.ex = None
        self.done = workers <= 1        # no pool (any more)
        self._fill()

    def _fill(self):
        if self.ex is None and not self.done and self.spent >= self.START \
                and len(self.todo) - self.next > 1:
            import concurrent.futures as cf
            import multiprocessing as mp
            self.ex = cf.ProcessPoolExecutor(min(self.workers, len(self.todo) - self.next),
                                             mp_context=mp.get_context("spawn"))
        while self.ex is not None and self.next < len(self.todo) and len(self.futs) < 2 * self.workers:
            self.futs[self.next] = self.ex.submit(*self.job(self.todo[self.next]))
            self.next += 1

    def get(self, x):
        i = self.pos.pop(id(x), None)
        f = self.futs.pop(i, None) if i is not None else None
        for j in [j for j in self.futs if i is not None and j < i]:
            self.futs.pop(j).cancel()
        if i is not None:
            self.next = max(self.next, i + 1)
        r = None
        if f is not None:
            try:
                r = f.result()
            except Exception:  # noqa: BLE001 - a dead worker (out of memory, a crash): no pool
                self.close()
        if r is None:
            t0 = time.time()
            r = self.local(x)
            self.spent += time.time() - t0
        self._fill()
        return r

    def close(self):
        self.done = True
        if self.ex is not None:
            self.ex.shutdown(wait=True, cancel_futures=True)
            self.ex = None
            self.futs.clear()


def _cached(full):
    """full (recording.read_without_snapshots) keeping the last 4 dispatches it read; None:
    the dispatches already hold their snapshots."""
    return (lambda d: d) if full is None else _lru(full, 4)
