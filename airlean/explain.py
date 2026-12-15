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
    """The .ll path of dispatch `d`; ToolError when its AIR cannot be had."""
    from .pipeline import ll_for_dispatch
    ll, how = ll_for_dispatch(d, None)
    if ll is None:
        raise ToolError(f"no AIR for {d.kernel}: {how}")
    return ll


def explain(rec, seq: int, *, pid: Optional[int] = None, finding: int = 1, last: int = TRACE,
            patch: bool = False) -> list:
    """The text of `airlean explain`: finding number `finding` (1-based, among the dispatch's
    stage B findings that name a witness thread) and its witness thread's last `last`
    instructions; with `patch`, an advisory AIR patch for it (airlean/patch.py)."""
    from .cli import format_finding
    from .export import launch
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


def cmd_explain(a) -> int:
    rec = Path(a.input)
    if not rec.exists():
        raise UsageError(f"no recording {rec}")
    if a.last < 1:
        raise UsageError("--last must be at least 1")
    from .cli import tidy
    for line in explain(rec, a.seq, pid=a.pid, finding=a.finding, last=a.last, patch=a.patch):
        print(tidy(line))
    return 0
