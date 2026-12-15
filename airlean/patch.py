"""Advisory AIR patches (after GPURepair).

For one stage B finding, try a minimal change to the kernel's AIR and check the patched kernel
again on stage B's engine (the Lean finder, `leanstageb.run_dispatch`), with the same launch
and options:

- a race between two threads of one threadgroup: a threadgroup barrier before the later
  access (or after the earlier one);
- an out-of-bounds read or write through a buffer argument, `buf[i]`: a guard that skips the
  access when `i` is not below the buffer's element count in this launch (a skipped read gives
  0).

A patch is returned only when the original run still reports the finding, and the patched run
is complete, reports neither the finding nor its partner, and reports nothing the original did
not (by kind and original AIR line): Lean decides (verdictcheck `patch-accept`,
lean/AIRLean/Verdict/PatchAccept.lean); Python builds the candidates (a search) and runs them. It is advice: it shows one way to make the finding go
away, and never changes a finding, tier or exit status. A guard sized to this launch is not the
fix itself: the kernel should compare against its real bound.
"""
from __future__ import annotations

import re
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import Optional

from .dispatch import BufferBinding, Dispatch

P = "airlean.patch"     # prefix of the names a patch adds


@dataclass
class Patch:
    kind: str           # "barrier" or "guard"
    summary: str        # what the patch does, one line
    diff: list = field(default_factory=list)   # "-"/"+"/" " lines of AIR around the change


def _ref(name: str) -> str:
    return f"%{name}" if re.fullmatch(r"[-A-Za-z$._0-9]+", name) else f'%"{name}"'


def _edit(lines: list, edits: list) -> tuple:
    """(patched lines, original line number of each patched line or None): every (at, drop, new)
    of `edits` replaces lines[at:at+drop] by `new` (0-based, in increasing `at`)."""
    out, orig, i = [], [], 0
    for at, drop, new in edits:
        out += lines[i:at] + new
        orig += list(range(i + 1, at + 1)) + [None] * len(new)
        i = at + drop
    return out + lines[i:], orig + list(range(i + 1, len(lines) + 1))


def _barrier_call(lines: list, flags: int) -> tuple:
    """(the barrier call line, a declaration to add or None), in the form the module uses."""
    for x in lines:
        m = re.search(r"call void @air\.wg\.barrier\(i32 \d+((?:, i32 \d+)*)\)", x)
        if m:
            return f"  tail call void @air.wg.barrier(i32 {flags}{m.group(1)})", None
    return (f"  tail call void @air.wg.barrier(i32 {flags}, i32 1)",
            "declare void @air.wg.barrier(i32, i32)")


def _barriers(lines: list, f) -> list:
    """Candidate (summary, lines, line map, diff) for a race inside one threadgroup."""
    det = f.details or {}
    if f.kind != "race" or det.get("rule") != "race-threadgroup" or not det.get("other_line"):
        return []
    tg = (f.address or "").startswith("threadgroup")
    flags, msl = (2, "mem_threadgroup") if tg else (1, "mem_device")
    call, decl = _barrier_call(lines, flags)
    a, b = sorted((f.line, det["other_line"]))
    # a declaration goes before the attribute groups and metadata at the end
    end = next((i for i, x in enumerate(lines) if x.startswith(("attributes #", "!"))), len(lines))
    out = []
    for at, where in dict(((b - 1, f"before AIR line {b}"), (a, f"after AIR line {a}"))).items():
        new, orig = _edit(lines, [(at, 0, [call])] + ([(end, 0, [decl, ""])] if decl else []))
        diff = [f"  {lines[at - 1].strip()}", f"+ {call.strip()}", f"  {lines[at].strip()}"]
        out.append((f"insert threadgroup_barrier(mem_flags::{msl}) {where}", new, orig, diff))
    return out


def gep_alloc_sizes(ll, lines: list) -> list:
    """The allocation size in bytes of the source element type of the GEP at each AIR line of
    `ll` (None where there is none), from Lean's layout (`leaneval --layout`)."""
    import json

    from . import leanexe
    leanexe.require("leaneval", "the advisory patch's element size")
    (a,) = leanexe.run("leaneval", [json.dumps({"air": str(ll), "lines": lines})], args=("--layout",))
    r = json.loads(a)
    if r.get("status") != "ok":
        return [None] * len(lines)
    return r["alloc"]


def _guard(lines: list, d: Dispatch, f, ll) -> list:
    """Candidate for an out-of-bounds access `buf[i]` of a buffer argument of the kernel: Lean
    finds the access, its `getelementptr` and the phis that name its block (verdictcheck
    `guard_site`, lean/AIRLean/Verdict/AirInfo.lean)."""
    from . import verdict
    if f.kind not in ("oob-read", "oob-write"):
        return []
    s = verdict.decide("the advisory patch's guard", {"op": "guard_site", "ll": str(Path(ll).resolve()),
                                                       "kernel": d.kernel, "line": f.line})["site"]
    if s is None:
        return []
    arg = s["arg"]
    bind = next((x for x in d.buffers if isinstance(x, BufferBinding) and x.index == arg["location_index"]), None)
    if arg["kind"] != "buffer" or bind is None:
        return []
    (size,) = gep_alloc_sizes(ll, [s["gep_line"]])
    n = (bind.logical_length or bind.length) // size if size else 0
    ok, do, join, v = (f"{P}.ok", f"{P}.do", f"{P}.join", f"{P}.v")
    text = lines[f.line - 1]
    idx = _ref(s["idx"])
    head = [f"  %{ok} = icmp ult {s['idx_ty']} {idx}, {n}",
            f"  br i1 %{ok}, label %{do}, label %{join}", f"{do}:"]
    if s["op"] == "load":
        res = _ref(s["res"])
        body = [text.replace(f"{res} = ", f"%{v} = ", 1), f"  br label %{join}", f"{join}:",
                f"  {res} = phi {s['ty']} [ %{v}, %{do} ], [ {s['zero']}, {_ref(s['label'])} ]"]
    else:
        body = [text, f"  br label %{join}", f"{join}:"]
    new, orig = _edit(lines, [(f.line - 1, 1, head + body)])
    diff = [f"- {text.strip()}"] + [f"+ {x.strip()}" for x in head + body]
    # the block's successors now come from the join block
    pred = re.compile(rf",\s*{re.escape(_ref(s['label']))}\s*\]")
    for line in s["phis"]:
        k = orig.index(line)
        new[k] = pred.sub(f", %{join} ]", new[k])
        diff += [f"- {lines[line - 1].strip()}", f"+ {new[k].strip()}"]
    what = "read (which then gives 0)" if s["op"] == "load" else "write"
    summary = (f"guard AIR line {f.line}: skip the {what} when index {idx} is not below "
               f"{n}, the element count of {arg['name'] or 'buffer'} [[buffer({arg['location_index']})]] "
               f"in this launch")
    return [(summary, new, orig, diff)]




def accept(base, res, before: set, after: set, gone: list) -> bool:
    """Whether the patched run `res` shows the patch, against the original run `base`: Lean
    decides (verdictcheck `patch-accept`, lean/AIRLean/Verdict/PatchAccept.lean): the original
    reports the finding (gone[0]), the patched run is complete and reports neither the finding
    nor its partner, nor anything the original did not. before, after: (kind, original line)."""
    from . import verdict
    def tgs(r):
        return sorted(list(t) for t in r.threadgroups_run)
    ans = verdict.decide("the advisory patch", {
        "op": "patch-accept", "before": sorted(map(list, before), key=repr),
        "after": sorted(map(list, after), key=repr), "gone": [list(g) for g in gone],
        "base_tgs": tgs(base), "tgs": tgs(res), "base_notes": list(base.notes),
        "notes": list(res.notes), "unsupported": None if res.unsupported is None else str(res.unsupported)})
    return bool(ans["accept"])


def suggest(ll, d: Dispatch, f, **sem_kw) -> Optional[Patch]:
    """An advisory patch for finding `f` of dispatch `d`, whose AIR is the file `ll` (as
    run_dispatch reports it; `sem_kw` are the run_dispatch options of that run), or None."""
    from .errors import Unsupported
    from .leanstageb import run_dispatch
    try:
        base = run_dispatch(str(ll), d, **sem_kw)
    except Unsupported:                 # Lean cannot take the kernel
        return None
    before = {(g.kind, g.line) for g in base.findings}
    if base.unsupported or (f.kind, f.line) not in before:
        return None
    lines = Path(ll).read_text().split("\n")
    gone = [(f.kind, f.line), (f.kind, (f.details or {}).get("other_line"))]
    cands = [("barrier", c) for c in _barriers(lines, f)] + [("guard", c) for c in _guard(lines, d, f, ll)]
    with tempfile.TemporaryDirectory(prefix="airlean-patch-") as tmp:
        for i, (kind, (summary, new, orig, diff)) in enumerate(cands):
            p = Path(tmp, f"{i}.ll")
            p.write_text("\n".join(new))
            try:
                res = run_dispatch(str(p), d, **sem_kw)
            except Exception:  # noqa: BLE001 - a patch that does not load or run is no patch
                continue
            after = {(g.kind, orig[g.line - 1] if 0 < g.line <= len(orig) else g.line or None)
                     for g in res.findings}
            if accept(base, res, before, after, gone):
                return Patch(kind, summary, diff)
    return None
