"""Advisory AIR patches (after GPURepair).

For one stage B finding, try a minimal change to the kernel's AIR and check the patched kernel
again on stage B's engine (the Lean finder, `airlean.lean.stageb.run_dispatch`), with the same launch
and options:

- a race between two threads of one threadgroup: a threadgroup barrier (or simdgroup barrier,
  or widening a barrier's `mem_flags`) between the two accesses;
- an out-of-bounds read or write through a buffer argument, `buf[i]`: a guard that skips the
  access when `i` is not below the buffer's element count in this launch (a skipped read gives
  0);
- a misaligned load or store: relaxing `, align N` to `, align 1` (packed/unaligned access);
- an uninitialised read from a local `alloca` or threadgroup slot: zero-initialising the slot
  before it is read.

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

from airlean.dispatch import BufferBinding, Dispatch
from airlean.errors import ToolError
from airlean.lean.exe import Mismatch

P = "airlean.report.patch"     # prefix of the names a patch adds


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
    if f.kind != "race" or not det.get("other_line"):
        return []
    same_tg = (
        det.get("rule") in ("race-threadgroup", "race-same-simdgroup", "race-memflags")
        or (f.thread and f.other_thread and tuple(f.thread[0]) == tuple(f.other_thread[0]))
    )
    if not same_tg:
        return []
    tg = (f.address or "").startswith("threadgroup")
    flags, msl = (2, "mem_threadgroup") if tg else (1, "mem_device")
    call, decl = _barrier_call(lines, flags)
    a, b = sorted((f.line, det["other_line"]))
    # a declaration goes before the attribute groups and metadata at the end
    end = next((i for i, x in enumerate(lines) if x.startswith(("attributes #", "!"))), len(lines))
    out = []
    # 1. If an existing barrier between a and b has insufficient mem_flags, try widening it first.
    bar_re = re.compile(r"(call void @air\.wg\.barrier\(i32 )(\d+)((?:, i32 \d+)*\))")
    for idx in range(max(0, a), min(len(lines), b - 1)):
        m = bar_re.search(lines[idx])
        if m:
            cur_flags = int(m.group(2))
            new_flags = cur_flags | flags
            if new_flags != cur_flags:
                updated = bar_re.sub(rf"\g<1>{new_flags}\g<3>", lines[idx], count=1)
                new, orig = _edit(lines, [(idx, 1, [updated])])
                diff = [f"- {lines[idx].strip()}", f"+ {updated.strip()}"]
                out.append((f"widen threadgroup_barrier mem_flags at AIR line {idx + 1} to include {msl}",
                            new, orig, diff))
    # 2. Insert a threadgroup barrier before the later access or after the earlier access.
    for at, where in dict(((b - 1, f"before AIR line {b}"), (a, f"after AIR line {a}"))).items():
        if not 0 < at < len(lines):
            continue
        new, orig = _edit(lines, [(at, 0, [call])] + ([(end, 0, [decl, ""])] if decl else []))
        diff = [f"  {lines[at - 1].strip()}", f"+ {call.strip()}", f"  {lines[at].strip()}"]
        out.append((f"insert threadgroup_barrier(mem_flags::{msl}) {where}", new, orig, diff))
    # 3. For same-simdgroup races, also try a simdgroup barrier.
    if det.get("rule") == "race-same-simdgroup" or "same SIMD group" in (f.message or ""):
        sg_call = f"  tail call void @air.simdgroup.barrier(i32 {flags}, i32 1)"
        has_sg = any("@air.simdgroup.barrier" in x for x in lines)
        sg_decl = None if has_sg else "declare void @air.simdgroup.barrier(i32, i32)"
        for at, where in dict(((b - 1, f"before AIR line {b}"), (a, f"after AIR line {a}"))).items():
            if not 0 < at < len(lines):
                continue
            new, orig = _edit(lines, [(at, 0, [sg_call])] + ([(end, 0, [sg_decl, ""])] if sg_decl else []))
            diff = [f"  {lines[at - 1].strip()}", f"+ {sg_call.strip()}", f"  {lines[at].strip()}"]
            out.append((f"insert simdgroup_barrier(mem_flags::{msl}) {where}", new, orig, diff))
    return out


_ALIGN_RE = re.compile(r"(,\s*align\s+)(\d+)")


def _alignment(lines: list, f) -> list:
    """Candidate for a misaligned load/store: relax `, align N` (N > 1) to `, align 1`."""
    if f.kind != "misaligned" or not 0 < f.line <= len(lines):
        return []
    text = lines[f.line - 1]
    if "load " not in text and "store " not in text:
        return []
    m = _ALIGN_RE.search(text)
    if not m or int(m.group(2)) <= 1:
        return []
    old_align = int(m.group(2))
    updated = _ALIGN_RE.sub(r"\g<1>1", text, count=1)
    new, orig = _edit(lines, [(f.line - 1, 1, [updated])])
    diff = [f"- {text.strip()}", f"+ {updated.strip()}"]
    summary = (f"relax alignment at AIR line {f.line} from align {old_align} to align 1 "
               "(use packed/unaligned access in MSL)")
    return [(summary, new, orig, diff)]


_ALLOCA_RE = re.compile(r"^\s*(%(?:\"[^\"]+\"|[-A-Za-z$._0-9]+))\s*=\s*alloca\s+([^,]+?)(?:,\s*align\s+(\d+))?\s*(?:;.*)?$")
_LOAD_RE = re.compile(
    r"^\s*(?:%(?:\"[^\"]+\"|[-A-Za-z$._0-9]+)\s*=\s*)?load\s+(?:volatile\s+)?([^,]+?),\s*"
    r"([^,]+?\*)\s+(%(?:\"[^\"]+\"|[-A-Za-z$._0-9]+)|@(?:\"[^\"]+\"|[-A-Za-z$._0-9]+))"
    r"(?:,\s*align\s+(\d+))?"
)


def _zero_literal(ty: str) -> str:
    t = ty.strip()
    if re.fullmatch(r"i\d+", t):
        return "0"
    if t in ("half", "bfloat", "float", "double"):
        return "0.0"
    return "zeroinitializer"


def _init(lines: list, f) -> list:
    """Candidates for `uninit-read`: zero-initialise a local `alloca` slot or the read slot."""
    if f.kind != "uninit-read" or not 0 < f.line <= len(lines):
        return []
    fn_start = next((i for i in range(f.line - 1, -1, -1) if lines[i].startswith("define ")), 0)
    out = []
    # 1. Zero-initialise local `alloca` slots in the enclosing function before `f.line`.
    allocas = []
    for idx in range(fn_start, f.line - 1):
        m = _ALLOCA_RE.match(lines[idx])
        if m:
            allocas.append((idx, m.group(1), m.group(2).strip(), m.group(3)))
    fault_text = lines[f.line - 1]
    # Prefer allocas referenced directly on the fault line.
    allocas.sort(key=lambda item: (0 if item[1] in fault_text else 1, -item[0]))
    for idx, ptr, ty, align in allocas:
        zero = _zero_literal(ty)
        al = f", align {align}" if align else ""
        stmt = f"  store {ty} {zero}, {ty}* {ptr}{al}"
        new, orig = _edit(lines, [(idx + 1, 0, [stmt])])
        diff = [f"  {lines[idx].strip()}", f"+ {stmt.strip()}"]
        out.append((f"zero-initialise local allocation {ptr} ({ty}) after AIR line {idx + 1}", new, orig, diff))
    # 2. If the fault line is a direct load from a pointer, try zero-initialising the slot before it
    #    (only accepted by PatchAccept.lean if it eliminates the finding with zero new findings/races).
    lm = _LOAD_RE.match(fault_text)
    if lm:
        ty, ptr_ty, ptr, align = lm.group(1).strip(), lm.group(2).strip(), lm.group(3), lm.group(4)
        if "addrspace(1)" not in ptr_ty and "addrspace(2)" not in ptr_ty:
            zero = _zero_literal(ty)
            al = f", align {align}" if align else ""
            stmt = f"  store {ty} {zero}, {ptr_ty} {ptr}{al}"
            new, orig = _edit(lines, [(f.line - 1, 0, [stmt])])
            diff = [f"+ {stmt.strip()}", f"  {fault_text.strip()}"]
            out.append((f"zero-initialise {ptr} ({ty}) before AIR line {f.line}", new, orig, diff))
    return out


def gep_alloc_sizes(ll, lines: list) -> list:
    """The allocation size in bytes of the source element type of the GEP at each AIR line of
    `ll` (None where there is none), from Lean's layout (`leaneval --layout`)."""
    import json

    from airlean.lean import exe as leanexe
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
    from airlean.lean import verdict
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
    if not size or size <= 0:
        return []
    n = (bind.logical_length or bind.length) // size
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
    from airlean.lean import verdict
    def tgs(r):
        return sorted(list(t) for t in r.threadgroups_run)
    ans = verdict.decide("the advisory patch", {
        "op": "patch-accept", "before": sorted(map(list, before), key=repr),
        "after": sorted(map(list, after), key=repr), "gone": [list(g) for g in gone],
        "base_tgs": tgs(base), "tgs": tgs(res), "base_notes": list(base.notes),
        "notes": list(res.notes), "unsupported": None if res.unsupported is None else str(res.unsupported)})
    return bool(ans["accept"])


def suggest(ll, d: Dispatch, f, **sem_kw) -> Patch | None:
    """An advisory patch for finding `f` of dispatch `d`, whose AIR is the file `ll` (as
    run_dispatch reports it; `sem_kw` are the run_dispatch options of that run), or None."""
    from airlean.errors import Unsupported
    from airlean.lean.stageb import run_dispatch
    try:
        base = run_dispatch(str(ll), d, **sem_kw)
    except Unsupported:                 # Lean cannot take the kernel
        return None
    before = {(g.kind, g.line) for g in base.findings}
    if base.unsupported or (f.kind, f.line) not in before:
        return None
    lines = Path(ll).read_text().split("\n")
    gone = [(f.kind, f.line), (f.kind, (f.details or {}).get("other_line"))]
    cands = (
        [("barrier", c) for c in _barriers(lines, f)]
        + [("guard", c) for c in _guard(lines, d, f, ll)]
        + [("alignment", c) for c in _alignment(lines, f)]
        + [("init", c) for c in _init(lines, f)]
    )
    with tempfile.TemporaryDirectory(prefix="airlean-patch-") as tmp:
        for i, (kind, (summary, new, orig, diff)) in enumerate(cands):
            p = Path(tmp, f"{i}.ll")
            p.write_text("\n".join(new))
            try:
                res = run_dispatch(str(p), d, **sem_kw)
            except (ToolError, Mismatch):
                raise
            except Exception:  # noqa: BLE001 - a patch that does not load or run is no patch
                continue
            after = {(g.kind, orig[g.line - 1] if 0 < g.line <= len(orig) else g.line or None)
                     for g in res.findings}
            if accept(base, res, before, after, gone):
                return Patch(kind, summary, diff)
    return None
