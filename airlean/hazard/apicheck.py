"""Metal API misuse seen in the ordering trace and Metal's API validation layer: finding
kinds `use-after-free`, `api-concurrent-use` and the promotion of
`non-resident`. The producers are in preview (findings.gate_preview): at most SUSPECT without
--preview. docs/findings.md "Metal API findings".

The rules are Lean's (lean/AIRLean/Api/ApiRules.lean, docs/lean.md "Metal API
rules"): `apicheck` (`airlean-bin`, lean/Cmd/ApiCheck.lean) reads the observations of a recording into a
table itself (lean/AIRLean/Rec/Api.lean; this module sends only the AIR's
facts, `_air_rows`, and builds the table, `table`, for traces made in memory), decides, and the
findings are written from the table and rows it answers. Lean is the only decider: without a
current executable the run stops (exit 4, `airlean setup --lean`).

use-after-free (source `api-lifetime`)
  The recorder writes a "release" event when a buffer is freed (its dealloc) or made purgeable
  (setPurgeableState: Volatile or Empty) while command buffers that use it (a binding of a
  dispatch, a blit, useResource) have not completed, with each one's status read at that
  moment (airlean/record/interpose.m, buffer_released). A command buffer created with
  unretained references does not keep its buffers alive; the program must, until it completes.
  DEFINITE when a buffer is freed while an unretained command buffer C that uses it was
  committed and its status was below Completed, a command of C reads or writes the buffer (a
  blit that copies from or to it, or a dispatch that binds it at an argument its kernel's AIR
  declares and uses: `_accessed`), and either C was committed after the free (its work runs
  after it), or the program can have learnt of no finished work in C: no command
  buffer that is C or may be queued behind it (same or unknown queue, later in queue order) was
  seen done at or before the free (a host wait, a completion, a status read at a release), and
  none committed before the free signals an event or runs a kernel that may hand data to the
  CPU through memory (an MLX fence update, atomics, coherent or volatile accesses).
  SUSPECT: a purgeable state (Metal may defer purging; not measured), one of those ways to
  learn of the finished work, or no command of C known to access the buffer (Metal keeps
  encoder state, so a buffer stays bound at indices the kernel does not declare; useResource
  only; no AIR). ApiRules.definite_sound proves the DEFINITE condition implies a
  use after the free in a model of executions.

api-concurrent-use (source `api-concurrent`)
  Two threads were inside hooked methods of one compute or blit encoder at the same time
  (enc_busy_in): an encoder is not thread-safe. DEFINITE for two known, different thread ids;
  the recorder writes one event per encoder.

non-resident (source `api-residency`)
  Stage B reports SUSPECT `non-resident` for an access through a GPU address into a
  buffer the recorder saw was not made resident for the launch (lean/AIRLean/Sem/Finder.lean,
  leanstageb._unresolved; the recorder's "resident" of a resource: not given to useResource, its heap
  not to useHeap, never added to a residency set). promote_residency makes it DEFINITE when the
  address is exact and the residency information is complete: the process image was recorded
  with the API census (MTLREC_CENSUS=1), the census is complete and names no unhooked residency
  call, and the encoder made nothing resident after the launch (a "late-residency" note).

API validation (source `api-validation`)
  A recording made with Metal's API validation layer (record(api_validation=True)) holds the
  layer's messages that name API misuse, from a curated list (VALIDATION), as meta notes. Each
  distinct message is a finding of its kind, DEFINITE: Metal itself saw the misuse. Other
  messages (unused bindings, empty encoders: style, not bugs) are dropped.
"""
from __future__ import annotations

import re

from airlean.dispatch import DEFINITE, SUSPECT, Finding
from airlean.lean import exe as leanexe

# curated message substring -> finding kind: the API-validation messages that are findings (ApiRulesCheck)
VALIDATION = {
    "The following Metal object is being destroyed while still required to be alive by the "
    "command buffer": "use-after-free",
    "): missing Buffer binding at index ": "gpu-validation",
}
_NSLOG = re.compile(r"^\d{4}-\d\d-\d\d [\d:.]+ [^\[\n]*\[(\d+):\w+\] (.*)$")
_COMPUTE_FN = re.compile(r"^Compute Function\(([^)]+)\):")


def validation_messages(stderr: str) -> list:
    """(pid, message) of the curated API-validation lines (NSLog format) in a run's stderr."""
    out = []
    for line in stderr.splitlines():
        m = _NSLOG.match(line)
        if m and any(k in m.group(2) for k in VALIDATION):
            out.append((int(m.group(1)), m.group(2)))
    return out


# ------------------------------------------------------------------- observations: the table

def _air_rows(t, dmap: dict) -> dict:
    """The facts of the table that come from the AIR (lean/AIRLean/Rec/Api.lean): `quiet`, the
    dispatches whose kernel is known and may not hand data to the CPU through memory (no MLX
    fence update, atomics, coherent or volatile accesses); `uses`, [n, uid] of the dispatches of
    a pending command buffer that bind uid at an argument their kernel's AIR declares and uses
    (`_uses`). Empty without a release."""
    from airlean.hazard import host
    rel = [e for _n, e in t.api if e.get("ev") in ("release", "allocator_reset")]
    if not rel:
        return dict(quiet=[], uses=[])
    want = {(int(p[0]), int(e["uid"])) for e in rel if e.get("ev") == "release" for p in e.get("pending") or ()}
    ds = {op.n: dmap.get((t.pid, t.epoch, op.seq)) for op in t.ops if op.kind == "dispatch"}
    return dict(
        quiet=[n for n, d in ds.items() if d is not None and d.kernel != "fence_update" and not host._host_sync(d)],
        uses=[[op.n, u] for op in t.ops if op.kind == "dispatch" for u in op.bufs
              if (op.cb, u) in want and _uses(ds[op.n], op.bufs[u])])


def _signalling(t, quiet: set) -> set:
    """Command buffers that can tell the program that work in them is done (ApiRules A-OBS): an
    event signal (per-CB or Metal 4 queue-level `q_signal` after commit), or a dispatch whose
    kernel may hand data to the CPU through memory (an MLX fence update, atomics, coherent or
    volatile accesses; an unknown kernel may): not `quiet`."""
    qsig = set()
    for sn, sq, _ev, _val in getattr(t, "q_signals", ()):
        for cb, c in t.cbs.items():
            cq = c.get("q") or 0
            if (sq == 0 or cq == 0 or cq == sq) and c.get("commit") is not None and c["commit"] < sn:
                qsig.add(cb)
    return {s[1] for s in t.signals} | qsig | {op.cb for op in t.ops if op.kind == "dispatch" and op.n not in quiet}


def _uses(d, bid: str) -> bool:
    """Dispatch d binds MTLBuffer bid at an argument its kernel's AIR declares and uses. A binding
    Metal keeps as encoder state at an index the kernel does not declare or use (a stale binding)
    and a kernel without AIR are not uses."""
    from airlean.hazard.bindings import _binding_modes
    m = _binding_modes(d) if d is not None else None
    return m is not None and any(b.buffer_id == bid and b.index in m[1] and b.index not in m[2]
                                 for b in d.buffers)


def _accessed(t, uses: set, cb: int, uid: int) -> bool:
    """A command of command buffer `cb` reads or writes buffer `uid` (ApiRules A-ACCESS): a blit
    that copies from or to it, or a dispatch that binds it at an argument its kernel's AIR
    declares and uses (`uses`). useResource is no access."""
    for op in t.ops:
        if op.cb != cb or uid not in op.bufs:
            continue
        if op.kind != "dispatch":
            if any(hi > lo for lo, hi in [*op.reads.get(uid, ()), *op.writes.get(uid, ())]):
                return True
        elif (op.n, uid) in uses:
            return True
    return False


def _exact_heap_overlap(b1: dict, b2: dict) -> bool:
    """Exact physical range overlap between two distinct buffers on the same MTLHeap,
    matching AIRLean.HeapAlias.aliasOverlap with exact = true."""
    u1, u2 = int(b1.get("uid") or 0), int(b2.get("uid") or 0)
    h1, h2 = int(b1.get("heap_uid") or 0), int(b2.get("heap_uid") or 0)
    l1, l2 = int(b1.get("len") or 0), int(b2.get("len") or 0)
    if u1 == u2 or h1 == 0 or h1 != h2 or l1 <= 0 or l2 <= 0:
        return False
    a1, a2 = int(b1.get("gpu_addr") or 0), int(b2.get("gpu_addr") or 0)
    if a1 != 0 and a2 != 0:
        base1, base2 = a1, a2
    elif int(b1.get("heap_type") or 0) == 1 and int(b2.get("heap_type") or 0) == 1:
        base1, base2 = int(b1.get("heap_offset") or 0), int(b2.get("heap_offset") or 0)
    else:
        return False
    return max(base1, base2) < min(base1 + l1, base2 + l2)


def _alias_overlap_exact(t, rel_n: int, uid: int, cb: int, sig: set, bads: list) -> bool:
    """Whether a distinct heap buffer with exact physical overlap was allocated after `rel_n`
    and before command buffer `cb` completed (mirroring Cmd/ApiCheck.lean's enrichAliasOverlaps
    for in-memory traces)."""
    b1 = t.buffers.get(uid)
    if not b1:
        return False
    alloc_ns = [
        int(b2["n"])
        for u2, b2 in t.buffers.items()
        if u2 != uid and b2.get("n") is not None and int(b2["n"]) > rel_n and _exact_heap_overlap(b1, b2)
    ]
    if not alloc_ns:
        return False
    ci = t.cbs.get(cb) or {}
    cq = ci.get("q") or 0
    c_queued = ci.get("enqueue") if ci.get("enqueue") is not None else ci.get("commit")

    def _down(ocb: int, oi: dict) -> bool:
        if ocb == cb:
            return True
        oq = oi.get("q") or 0
        if cq != 0 and oq != 0 and cq != oq:
            return False
        o_queued = oi.get("enqueue") if oi.get("enqueue") is not None else oi.get("commit")
        if o_queued is None:
            return False
        return c_queued is None or c_queued < o_queued

    for alloc_n in alloc_ns:
        comp = ci.get("complete")
        host = ci.get("host")
        if comp is not None and alloc_n >= comp:
            continue
        if host is not None and alloc_n >= host:
            continue
        commit = ci.get("commit")
        if commit is not None and alloc_n < commit:
            return True
        seen = any(
            _down(ocb, oi)
            and (
                (oi.get("host") is not None and oi["host"] <= alloc_n)
                or (oi.get("complete") is not None and oi["complete"] <= alloc_n)
                or any(bcb == ocb and bn <= alloc_n for bcb, bn in bads)
            )
            for ocb, oi in t.cbs.items()
        )
        signalled = any(
            _down(ocb, oi)
            and ocb in sig
            and not (oi.get("commit") is not None and alloc_n < oi["commit"])
            for ocb, oi in t.cbs.items()
        )
        if not seen and not signalled:
            return True
    return False


def table(t, dmap: dict, im: dict | None = None) -> dict:
    """The observations the rules read (lean/Cmd/ApiCheck.lean's input) of one process image's
    Trace `t`; im: its recording.meta_images entry. Lean reads the same table from a recording
    itself (`request`); this one serves traces built in memory."""
    rel = [(n, e) for n, e in t.api if e.get("ev") in ("release", "allocator_reset")]
    air = _air_rows(t, dmap)
    sig = _signalling(t, set(air["quiet"])) if rel else set()
    uses = {tuple(x) for x in air["uses"]}
    bads = [
        (int(cb), n)
        for n, e in rel
        for cb, st, _cm in e.get("pending") or ()
        if int(st) < 0 or int(st) >= 4
    ]

    def _pend_row(n: int, e: dict, how: str, cb: int, st: int, cm: bool) -> list:
        acc = True if e.get("ev") == "allocator_reset" else _accessed(t, uses, cb, int(e["uid"]))
        row = [cb, st, cm, acc]
        if how == "aliasable" and _alias_overlap_exact(t, n, int(e["uid"]), cb, sig, bads):
            row.append(True)
        return row

    return dict(
        cbs=[[cb, c.get("q") or 0, c.get("unretained") == 1, c.get("commit"), c.get("enqueue"),
              c.get("host"), c.get("complete"), cb in sig] for cb, c in t.cbs.items()] if rel else [],
        releases=[[n, int(e["uid"]),
                   how := ("allocator_reset" if e.get("ev") == "allocator_reset" else str(e.get("how", ""))),
                   [_pend_row(n, e, how, int(cb), int(st), bool(cm))
                    for cb, st, cm in e.get("pending") or ()]] for n, e in rel],
        concurrent=[[int(e.get("tid") or 0), int(e.get("other_tid") or 0), n]
                    for n, e in t.api if e.get("ev") == "concurrent"],
        validation=list((im or {}).get("validation", ())))


def request(t, dmap: dict) -> dict:
    """The apicheck request of a trace read from a recording: Lean reads the table from the
    recording's events and meta files (lean/AIRLean/Rec/Api.lean); only the AIR
    rows go from here."""
    return {"events": [t.rec, t.pid, t.epoch], **_air_rows(t, dmap)}


# ------------------------------------------------------------------------------- decisions

def decide(tables: list) -> list:
    """The rules' rows for each table, from `apicheck` (`airlean-bin`) (ToolError when it is not built
    and current, fails or answers what cannot be read)."""
    return leanexe.ask_json("apicheck", "the Metal API checker", tables)


# -------------------------------------------------------------------------------- findings

def _kernels(t, dmap: dict, cb: int, uid: int) -> list:
    """Kernels of the dispatches of command buffer `cb` that bind buffer `uid`."""
    ds = (dmap.get((t.pid, t.epoch, op.seq)) for op in t.ops
          if op.kind == "dispatch" and op.cb == cb and uid in op.bufs)
    return sorted({d.kernel for d in ds if d is not None})


def _lifetime(t, dmap: dict, tb: dict, rows: list, trusted: bool = True) -> list:
    out = []
    cbs = {r[0]: r for r in tb["cbs"]}
    for i, j, tier, seen, sig in rows:
        if tier == "-":
            continue
        rel_row = tb["releases"][i]
        n, uid, how, pend = rel_row[:4]
        rel_ov = bool(rel_row[4]) if len(rel_row) > 4 else False
        pend_row = pend[j]
        cb, status, committed, access = pend_row[:4]
        alias_ov = rel_ov or (bool(pend_row[4]) if len(pend_row) > 4 else False)
        _cb, _q, unretained, commit, *_ = cbs.get(cb) or [cb, 0, False, None]
        definite = tier == "d"
        is_alloc = how == "allocator_reset"
        kerns = (sorted({d.kernel for op in t.ops
                         if op.cb == cb and op.kind == "dispatch"
                         and (d := dmap.get((t.pid, t.epoch, op.seq))) is not None})
                 if is_alloc else _kernels(t, dmap, cb, uid))
        kern = kerns[0] if len(kerns) == 1 else "<command buffer>"
        buf = f"allocator uid {uid}" if is_alloc else (t.buffers.get(uid) or {}).get("buf", f"uid {uid}")
        what = {"free": "freed", "allocator_reset": "reset", "aliasable": "marked aliasable",
                "empty": "made purgeable (Empty)", "volatile": "made purgeable (Volatile)"}.get(how, how)
        subj = f"Metal 4 command allocator {buf}" if is_alloc else f"buffer {buf}"
        why = ("" if definite else
               "; the trace repeats a command buffer id (an exec recorded before format 1.1), so "
               "the order of its events is not known" if not trusted else
               "; no exact overlapping heap allocation occurred before completion"
               if how == "aliasable" and not alias_ov else
               "; Metal may defer purging until the GPU is done (not measured)"
               if how not in ("free", "allocator_reset", "aliasable") else
               "; no kernel of it is known to read or write it (it may only stay bound as encoder "
               "state)" if not access else
               "; it, or a command buffer queued behind it, signals an event or runs a kernel that "
               "may hand data to the CPU, which the program may have waited for" if sig else
               "; it, or a command buffer queued behind it, was seen complete before")
        det = dict(source="api-lifetime", pid=t.pid, epoch=t.epoch, uid=uid, buffer=buf,
                   how=how, cb=cb, status=status, committed=committed or commit is not None,
                   unretained=unretained, signals=sig, seen_later=seen, accessed=access,
                   committed_after_free=commit is not None and commit > n,
                   code=f"uaf:{kern}")
        if how == "aliasable":
            det["alias_overlap_exact"] = alias_ov
        out.append(Finding(
            kind="use-after-free", tier=DEFINITE if definite else SUSPECT, kernel=kern,
            message=(f"{subj} was {what} while command buffer {cb}"
                     f"{' (unretained references)' if unretained else ''}, which uses it"
                     f"{' in ' + ', '.join(kerns[:5]) if kerns else ''}, had not completed "
                     f"(status {status}){why}"),
            details=det))
    return out


def _concurrency(t, tb: dict, rows: list) -> list:
    out = []
    evs = dict(t.api)
    for (*tids, n), tier in zip(tb["concurrent"], rows):
        e = evs.get(n) or {}
        enc = e.get("enc", 0)
        out.append(Finding(
            kind="api-concurrent-use", tier=DEFINITE if tier == "d" else SUSPECT, kernel="<encoder>",
            message=(f"two threads used encoder {enc} (command buffer {e.get('cb', 0)}) at once: "
                     f"{e.get('sel')} on thread {tids[0]} while thread {tids[1]} was inside "
                     f"{e.get('other_sel')}; an encoder is not thread-safe"),
            details=dict(source="api-concurrent", pid=t.pid, epoch=t.epoch, enc=enc, cb=e.get("cb", 0),
                         sel=e.get("sel"), other_sel=e.get("other_sel"), tids=list(tids),
                         code=f"enc:{e.get('sel')}:{e.get('other_sel')}")))
    return out


def _validation(t, msgs: list, rows: list) -> list:
    out = []
    for i, kind in rows:
        m = _COMPUTE_FN.match(msgs[i])
        kern = m.group(1) if m else "<command buffer>"
        out.append(Finding(
            kind=kind, tier=DEFINITE, kernel=kern, message=f"Metal API validation: {msgs[i]}",
            details=dict(source="api-validation", pid=t.pid, epoch=t.epoch, validation=msgs[i],
                         code=f"validation:{re.sub(r'0x[0-9a-f]+', '0x', msgs[i])[:80]}")))
    return out


def check_validation(t, im: dict | None) -> list:
    msgs = list((im or {}).get("validation", ()))
    if not msgs:
        return []
    (dec,) = decide([dict(cbs=[], releases=[], validation=msgs)])
    return _validation(t, msgs, dec["validation"])


def check(t, dmap: dict, im: dict | None = None) -> list:
    """The Metal API findings of one process image's Trace (hazard.check_recording); im: its
    recording.meta_images entry. For a trace read from a recording, the table is Lean's read of
    it (`request`) and the findings are written from that."""
    if not (t.api or (im or {}).get("validation")):
        return []
    if t.rec is None:
        tb = table(t, dmap, im)
        (dec,) = decide([tb])
    else:
        (dec,) = decide([request(t, dmap)])
        tb = dec["table"]
    return (_lifetime(t, dmap, tb, dec["uaf"], dec.get("trusted", True)) + _concurrency(t, tb, dec["concurrent"])
            + _validation(t, tb["validation"], dec["validation"]))


def _census(im: dict | None):
    """The residency row of an image's census: None, or [complete, [selector, ...]]."""
    c = (im or {}).get("census")
    return None if c is None else [bool(c["complete"]), [str(s) for _k, s in c["calls"]]]


def _reason(im: dict | None, why: list) -> str | None:
    code, idx = why
    if code == "unhooked":
        calls = list(im["census"]["calls"])
        names = sorted(f"{calls[i][0]} {calls[i][1]}" for i in idx)
        return f"the program called residency methods the recorder does not hook ({', '.join(names[:3])})"
    return {"complete": None,
            "no-census": "recorded without the API census (MTLREC_CENSUS=1)",
            "incomplete": "the API census is incomplete",
            "late": "the encoder made resources resident after this launch"}[code]


def promote_residency(findings, dispatches: dict, imgs: dict, rec=None) -> None:
    """Make DEFINITE the SUSPECT non-resident findings through an exact address whose residency
    information is complete (ApiRules.resWhy); dispatches: Dispatch.key() -> Dispatch;
    imgs: recording.meta_images. rec: the recording, whose meta file Lean reads the census and
    the late residency from (lean/AIRLean/Rec/Api.lean) instead of taking them from `imgs`."""
    from airlean.engine.pipeline import of_finding
    todo = []
    for f in findings:
        det = f.details or {}
        if f.kind == "non-resident" and f.tier == SUSPECT and det.get("exact_address") is True:
            d = of_finding(f, dispatches)
            todo.append((f, d, imgs.get((d.pid, d.epoch)) if d is not None else None))
    ds = [d for _f, d, _im in todo if d is not None]
    q = (dict(recording=str(rec), residency_at=[[d.pid, d.epoch, d.seq] for d in ds]) if rec is not None else
         dict(residency=[[_census(im), d.seq in (im or {}).get("late_residency", ())] for _f, d, im in todo
                         if d is not None]))
    dec = decide([dict(cbs=[], releases=[], **q)])[0] if ds else {}
    whys = iter(dec.get("residency", ()))
    for f, d, im in todo:
        why = _reason(im, next(whys)) if d is not None else "no launch"
        if why is None:
            f.tier = DEFINITE
            f.details = dict(f.details, source="api-residency", residency_complete=True, rule="non-resident")
        else:
            f.details = dict(f.details, residency_incomplete=why)
            f.message += f" [SUSPECT: {why}]"

