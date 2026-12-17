"""`airlean explain REC --seq N`: the instructions a finding's witness thread ran.

The dispatch is analysed again (stage B, as `analyze` does), then only the witness threadgroups
run once more in the Lean finder, which keeps the witness thread's last steps (`leaneval`'s
`trace`, lean/AIRLean/Sem/WitTrace.lean). They are printed: AIR line and text, the value each
produced, and the source line when the kernel was compiled from recorded source. A trace
explains a finding; it never changes one.

Only the witness threadgroups run, so a value that another threadgroup wrote earlier in the
full run is the recorded one here; the note under the trace says when the finding did not occur
again.
"""
from __future__ import annotations

import linecache
import struct
from pathlib import Path
from typing import Optional

from .dispatch import Dispatch
from .errors import ToolError, UsageError

TRACE = 30          # instructions shown by default
TIME_LIMIT = 60.0   # seconds of the Lean finder's run
ASK_SLACK = 60.0    # seconds leaneval may take past it (setup, the answer)


def fmt_value(v, limit: int = 4) -> str:
    """A register value, short: floats in %.6g, large integers (addresses) in hex, vectors as
    their first `limit` lanes."""
    if isinstance(v, tuple):
        body = ", ".join(fmt_value(x) for x in v[:limit])
        return f"({body}{', ...' if len(v) > limit else ''})"
    if isinstance(v, float):
        return f"{v:.6g}"
    if isinstance(v, int) and abs(v) >= 1 << 32:
        return hex(v)
    return str(v)


def _value(v):
    """A register value of leaneval's trace (`LeanEval.traceVal`) as the interpreter held it:
    integers and addresses as ints, floats from their bits, lanes as tuples."""
    if isinstance(v, list):
        return tuple(_value(x) for x in v)
    if isinstance(v, dict):
        k, b = v["k"], v["f"]
        if k == "bfloat":
            k, b = "float", b << 16
        fmt, n = {"half": ("<e", 2), "float": ("<f", 4), "double": ("<d", 8)}[k]
        return struct.unpack(fmt, b.to_bytes(n, "little"))[0]
    return v


def lean_trace(ll, d: Dispatch, f, last: int, time_limit: float = TIME_LIMIT) -> tuple:
    """(steps [(AIR line, value or None)], hit, notes): the last `last` instructions finding
    `f`'s witness thread ran in the Lean finder (`leaneval`'s `trace`, lean/AIRLean/Sem/
    WitTrace.lean) on its threadgroup and the partner's, up to the finding (hit) if it happened
    again."""
    from . import leanstageb
    from .runopts import SemOptions
    wit = [list(f.thread[0]), list(f.thread[1])]
    tgs = [tuple(f.thread[0])]
    if f.other_thread and tuple(f.other_thread[0]) != tgs[0]:
        tgs.append(tuple(f.other_thread[0]))
    keys = {"findings_only": True, "trace": {"thread": wit, "last": last, "stop": [f.kind, f.line]}}
    opt = SemOptions(time_limit=time_limit, tg_extra_time=0.0)
    r = leanstageb.ask(str(ll), d, tgs, 0, 2_000_000, opt,
                       time_limit + ASK_SLACK, keys)
    if r.get("status") != "ok":
        return [], False, [f"the Lean finder did not run the launch: {r.get('reason', 'no answer')}"]
    notes = list(r["setup"]["notes"])
    if "stopped" in r:
        notes.insert(0, f"the run stopped: {r['stopped']}")
    elif r.get("stopped_nonterminating"):
        notes.insert(0, "the run stopped at a nonterminating thread")
    t = r["trace"]
    return [(line, None if v is None else _value(v)) for line, v in t["steps"]], t["hit"], notes


def ll_text(ll, line: int) -> str:
    """Line `line` of the .ll file, stripped (the instruction)."""
    return linecache.getline(str(ll), line).strip()


def load_air(d: Dispatch):
    """The .ll path of dispatch `d` (linked when `d` uses linked functions/tables/dylibs);
    ToolError when its AIR cannot be had."""
    from .errors import Unsupported
    from .pipeline import linked_ll_for_dispatch
    try:
        ll, how = linked_ll_for_dispatch(d, None)
    except Unsupported as e:
        raise ToolError(f"no AIR for {d.kernel}: linked functions: {e}") from None
    if ll is None:
        raise ToolError(f"no AIR for {d.kernel}: {how}")
    return ll


def resolve_fingerprint(rec, fp: str, *, pid: Optional[int] = None, need_thread: bool = False,
                        allow_gpu: bool = False) -> tuple[int, Optional[int]]:
    """Resolve finding fingerprint (or unique hex prefix) `fp` in recording `rec` to `(seq, pid)`."""
    import re
    from . import analyze
    from .output import finding_fingerprint
    from .recording import read_without_snapshots
    want = (fp or "").strip().lower()
    if not want or not re.fullmatch(r"[0-9a-f]{4,16}", want):
        raise UsageError(f"--fingerprint {fp!r}: expected 4-16 hex characters")
    ds, _full = read_without_snapshots(rec)
    if pid is not None:
        ds = [d for d in ds if d.pid == pid]
    if not ds:
        raise UsageError(f"no launches in {rec}" + (f" for pid {pid}" if pid is not None else ""))

    def _matches(fs):
        out = {}
        for f in fs:
            if need_thread and not f.thread:
                continue
            f_fp = finding_fingerprint(f)
            if not f_fp.startswith(want):
                continue
            if f.witness is not None:
                f_pid, _, f_seq = f.witness
            elif (f.details or {}).get("seq") is not None:
                f_pid, f_seq = (f.details or {}).get("pid"), f.details["seq"]
            else:
                continue
            if pid is not None and f_pid != pid:
                continue
            out.setdefault(f_fp, (f_seq, f_pid))
        return out

    workers = 1 if len(ds) <= 4 else 4
    res = analyze.run_pipeline(ds, str(rec), analyze.Options(gpu=False, sem=True, hazard=False,
                                                             cache=True, workers=workers, canaries=False))
    hits = _matches(res.findings)
    if not hits and allow_gpu:
        res = analyze.run_pipeline(ds, str(rec), analyze.Options(gpu=True, sem=False, hazard=False,
                                                                 cache=True, workers=1, canaries=False))
        hits = _matches(res.findings)
    if not hits:
        raise UsageError(f"no finding matching fingerprint {want} in {rec}")
    if len(hits) > 1:
        raise UsageError(f"fingerprint prefix {want} matches {len(hits)} findings: "
                         f"{', '.join(sorted(hits))}")
    return next(iter(hits.values()))


def explain(rec, seq: int, *, pid: Optional[int] = None, finding: int = 1, last: int = TRACE,
            patch: bool = False, fingerprint: Optional[str] = None) -> list:
    """The text of `airlean explain`: finding number `finding` (1-based, among the dispatch's
    stage B findings that name a witness thread) — or the one matching `fingerprint` — and its
    witness thread's last `last` instructions; with `patch`, an advisory AIR patch for it
    (airlean/patch.py)."""
    from .analyze import anchor
    from .cli import format_finding
    from .export import launch
    from .output import finding_fingerprint
    from .pipeline import analyze_dispatch, source_place
    from .recording import read_without_snapshots
    ds, full = read_without_snapshots(rec)
    d = full(launch(ds, seq, pid))
    del ds
    rep = analyze_dispatch(d, None)
    if rep.ll is None or rep.unsupported or rep.error:
        raise ToolError(f"seq {seq} ({d.kernel}) was not analysed: {rep.unsupported or rep.error}")
    fs = [f for f in rep.findings if f.thread]
    if not fs:
        return [f"seq {seq} ({d.kernel}): no stage B finding with a witness thread"]
    anchor(fs, lambda _: rep.ll)
    if fingerprint:
        want = fingerprint.strip().lower()
        hits = [x for x in fs if finding_fingerprint(x).startswith(want)]
        if not hits:
            raise UsageError(f"--fingerprint {fingerprint}: no matching stage B finding in seq {seq}")
        if len({finding_fingerprint(x) for x in hits}) > 1:
            fps = ", ".join(sorted({finding_fingerprint(x) for x in hits}))
            raise UsageError(f"--fingerprint {fingerprint} matches multiple findings in seq {seq}: {fps}")
        f = hits[0]
    else:
        if not 1 <= finding <= len(fs):
            raise UsageError(f"--finding {finding}: seq {seq} has {len(fs)} findings with a witness thread")
        f = fs[finding - 1]
    ll = Path(rep.ll)                   # the AIR the finding's line numbers refer to
    wit = (tuple(f.thread[0]), tuple(f.thread[1]))
    trace, hit, notes = lean_trace(ll, d, f, last)
    place = source_place(d, ll) or (lambda n: None)
    out = [format_finding(f), f"witness thread {wit[1]} of threadgroup {wit[0]}: its last "
           f"{len(trace)} instructions" + (" before the finding" if hit else "")]
    for line, v in trace:
        src = place(line)
        val = "" if v is None else f"  = {fmt_value(v)}"
        out.append(f"  AIR line {line}: {ll_text(ll, line)}{val}" + (f"  [{src}]" if src else ""))
    if hit:
        src = place(f.line)
        out.append(f"  AIR line {f.line}: {ll_text(ll, f.line)}  <- {f.kind}" + (f"  [{src}]" if src else ""))
    det = f.details or {}
    if det.get("other_line") and f.other_thread:
        out.append(f"partner: thread {tuple(f.other_thread[1])} of threadgroup "
                   f"{tuple(f.other_thread[0])} at AIR line {det['other_line']}: "
                   f"{ll_text(ll, det['other_line'])}")
    if not hit:
        out.append("note: the finding did not occur again when only the witness threadgroups ran "
                   "(it may depend on another threadgroup); the trace shows the thread's last "
                   "instructions")
    out += [f"note: {n}" for n in notes]
    if patch:
        out += patch_lines(ll, d, f, place)
    out.append(f"AIR: {ll}")
    return out


def patch_lines(ll, d: Dispatch, f, place) -> list:
    """The `--patch` section: an advisory patch for finding `f`, or why there is none."""
    from .patch import suggest
    p = suggest(ll, d, f)
    if p is None:
        return ["advisory patch: none (tried: a barrier for a race inside one threadgroup, a bounds "
                "guard for an out-of-bounds access to a buffer argument)"]
    src = place(f.line)
    return ["advisory patch (advice only: the finding and the exit status stay as they are):",
            f"  {p.summary}" + (f"  [{src}]" if src else ""),
            *(f"    {x}" for x in p.diff),
            "  checked again on stage B's engine (the Lean finder) with the same launch: the finding "
            "is gone and nothing new is reported"]


def explain_data(rec, seq: int, *, pid: Optional[int] = None, finding: int = 1,
                 last: int = TRACE, patch: bool = False, fingerprint: Optional[str] = None) -> dict:
    """Structured explanation document (docs/schema/explain-v1.json) for one stage B finding."""
    from . import __version__
    from .analyze import anchor
    from .cli import tidy
    from .export import launch
    from .output import finding_fingerprint
    from .pipeline import analyze_dispatch, source_place
    from .recording import read_without_snapshots

    ds, full = read_without_snapshots(rec)
    d = full(launch(ds, seq, pid))
    del ds
    rep = analyze_dispatch(d, None)
    if rep.ll is None or rep.unsupported or rep.error:
        raise ToolError(f"seq {seq} ({d.kernel}) was not analysed: {rep.unsupported or rep.error}")
    fs = [f for f in rep.findings if f.thread]
    if not fs:
        return {
            "schema": "airlean-explain",
            "schema_version": 1,
            "airlean_version": __version__,
            "recording": tidy(str(rec)),
            "seq": int(seq),
            "kernel": d.kernel,
            "finding": None,
            "hit": False,
            "steps": [],
            "fault": None,
            "partner": None,
            "notes": [f"seq {seq} ({d.kernel}): no stage B finding with a witness thread"],
            "advisory_patch": None,
            "air_path": tidy(str(rep.ll)),
        }
    anchor(fs, lambda _: rep.ll)
    if fingerprint:
        want = fingerprint.strip().lower()
        hits = [x for x in fs if finding_fingerprint(x).startswith(want)]
        if not hits:
            raise UsageError(f"--fingerprint {fingerprint}: no matching stage B finding in seq {seq}")
        if len({finding_fingerprint(x) for x in hits}) > 1:
            fps = ", ".join(sorted({finding_fingerprint(x) for x in hits}))
            raise UsageError(f"--fingerprint {fingerprint} matches multiple findings in seq {seq}: {fps}")
        f = hits[0]
    else:
        if not 1 <= finding <= len(fs):
            raise UsageError(f"--finding {finding}: seq {seq} has {len(fs)} findings with a witness thread")
        f = fs[finding - 1]
    ll = Path(rep.ll)
    trace, hit, notes = lean_trace(ll, d, f, last)
    place = source_place(d, ll) or (lambda n: None)

    steps = [
        {
            "line": int(line),
            "instruction": ll_text(ll, line),
            "value": None if v is None else fmt_value(v),
            "src": tidy(src) if (src := place(line)) else None,
        }
        for line, v in trace
    ]
    fault = None
    if hit:
        fsrc = place(f.line)
        fault = {
            "line": int(f.line),
            "instruction": ll_text(ll, f.line),
            "kind": f.kind,
            "src": tidy(fsrc) if fsrc else None,
        }
    det = f.details or {}
    partner = None
    if det.get("other_line") and f.other_thread:
        partner = {
            "thread": [list(f.other_thread[0]), list(f.other_thread[1])],
            "line": int(det["other_line"]),
            "instruction": ll_text(ll, det["other_line"]),
        }
    all_notes = list(notes)
    if not hit:
        all_notes.insert(
            0,
            "the finding did not occur again when only the witness threadgroups ran "
            "(it may depend on another threadgroup); the trace shows the thread's last instructions",
        )
    adv_patch = None
    if patch:
        from .patch import suggest
        p = suggest(ll, d, f)
        if p is not None:
            psrc = place(f.line)
            adv_patch = {
                "summary": p.summary,
                "src": tidy(psrc) if psrc else None,
                "diff": list(p.diff),
                "verified_by_stage_b": True,
            }
    return {
        "schema": "airlean-explain",
        "schema_version": 1,
        "airlean_version": __version__,
        "recording": tidy(str(rec)),
        "seq": int(seq),
        "kernel": d.kernel,
        "finding": {
            "fingerprint": finding_fingerprint(f),
            "kind": f.kind,
            "tier": f.tier,
            "line": int(f.line),
            "src": tidy(f.src) if f.src else "",
            "message": tidy(f.message),
            "thread": [list(f.thread[0]), list(f.thread[1])],
            "other_thread": ([list(f.other_thread[0]), list(f.other_thread[1])] if f.other_thread else None),
        },
        "hit": bool(hit),
        "steps": steps,
        "fault": fault,
        "partner": partner,
        "notes": all_notes,
        "advisory_patch": adv_patch,
        "air_path": tidy(str(ll)),
    }


def cmd_explain(a) -> int:
    import json
    import sys

    rec = Path(a.input)
    if not rec.exists():
        raise UsageError(f"no recording {rec}")
    if a.last < 1:
        raise UsageError("--last must be at least 1")
    seq, pid = a.seq, a.pid
    if a.fingerprint:
        if seq is None:
            seq, pid = resolve_fingerprint(rec, a.fingerprint, pid=pid, need_thread=True)
    elif seq is None:
        raise UsageError("give --seq N or --fingerprint ID")
    if getattr(a, "json", None):
        doc = explain_data(rec, seq, pid=pid, finding=a.finding, last=a.last, patch=a.patch,
                           fingerprint=a.fingerprint)
        payload = json.dumps(doc, indent=1) + "\n"
        if a.json == "-":
            out = getattr(a, "json_to", sys.stdout)
            out.write(payload)
        else:
            p = Path(a.json)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(payload, encoding="utf-8")
        return 0
    from .cli import tidy
    for line in explain(rec, seq, pid=pid, finding=a.finding, last=a.last, patch=a.patch,
                        fingerprint=a.fingerprint):
        print(tidy(line))
    return 0
