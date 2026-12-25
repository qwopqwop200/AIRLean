"""Advisory AIR patches (after GPURepair).

Candidate patch synthesis delegates to compiled Lean 4 (`airlean-bin explainperfcmd` op
`patch_gen`, `lean/AIRLean/Report/PatchGen.lean`), layout sizing to `leaneval --layout`, and
patch acceptance to `verdictcheck` (`patch-accept`, `lean/AIRLean/Verdict/PatchAccept.lean`).
"""
from __future__ import annotations

import json
import re
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

from airlean.dispatch import BufferBinding, Dispatch
from airlean.errors import ToolError
from airlean.lean import corecmd
from airlean.lean.exe import Mismatch

P = "airlean.report.patch"
_BAR_RE = re.compile(r"(call void @air\.wg\.barrier\(i32 )(\d+)((?:, i32 \d+)*\))")
_ALIGN_RE = re.compile(r"(,\s*align\s+)(\d+)")
_ID = r'(?:"[^"]+"|[-A-Za-z$._0-9]+)'
_ALLOCA_RE = re.compile(rf"^\s*(%{_ID})\s*=\s*alloca\s+([^,]+?)(?:,\s*align\s+(\d+))?\s*(?:;.*)?$")
_LOAD_RE = re.compile(
    rf"^\s*(?:%{_ID}\s*=\s*)?load\s+(?:volatile\s+)?([^,]+?),\s*([^,]+?\*)\s+([%@]{_ID})(?:,\s*align\s+(\d+))?"
)


@dataclass
class Patch:
    kind: str
    summary: str
    diff: list = field(default_factory=list)


def _orig_map(n: int, at: int, drop: int, ins: int, decl_at: int | None = None) -> list[int | None]:
    head = list(range(1, at + 1)) + [None] * ins
    if decl_at is None:
        return head + list(range(at + 1 + drop, n + 1))
    return head + list(range(at + 1 + drop, decl_at + 1)) + [None, None] + list(range(decl_at + 1, n + 1))


def _zero_lit(ty: str) -> str:
    t = ty.strip()
    return "0" if re.fullmatch(r"i\d+", t) else ("0.0" if t in ("half", "bfloat", "float", "double") else "zeroinitializer")


def _barrier_cand(lines: list[str], at: int, scope: str, summary_ov: str | None = None) -> tuple | None:
    if not 0 < at < len(lines):
        return None
    res = corecmd.ask("explainperfcmd", "patch_gen", lines=lines, site={"line": at + 1, "kind": "barrier", "barrier_scope": scope})
    if not res.get("ok"):
        return None
    patched = list(res["patched_lines"])
    if scope != "simdgroup":
        if extra := next((m.group(3) for x in lines if (m := _BAR_RE.search(x)) and m.group(3).count(",") >= 2), None):
            patched[at] = re.sub(r", i32 1\)$", extra, patched[at])
    decl_at = (
        next((i for i in range(at, len(lines)) if lines[i].lstrip().startswith(("attributes #", "!"))), len(lines))
        if len(patched) > len(lines) + 1 else None
    )
    return (summary_ov or str(res["summary"]), patched, _orig_map(len(lines), at, 0, 1, decl_at), list(res["diff"]))


def _barriers(lines: list[str], f) -> list:
    det = f.details or {}
    same_tg = det.get("rule") in ("race-threadgroup", "race-same-simdgroup", "race-memflags") or (
        f.thread and f.other_thread and tuple(f.thread[0]) == tuple(f.other_thread[0])
    )
    if f.kind != "race" or not det.get("other_line") or not same_tg:
        return []
    flags, msl, scope = (2, "mem_threadgroup", "threadgroup") if (f.address or "").startswith("threadgroup") else (1, "mem_device", "device")
    a, b = sorted((f.line, det["other_line"]))
    out = []
    for idx in range(max(0, a), min(len(lines), b - 1)):
        if (m := _BAR_RE.search(lines[idx])) and (int(m.group(2)) | flags) != int(m.group(2)):
            upd = _BAR_RE.sub(rf"\g<1>{int(m.group(2)) | flags}\g<3>", lines[idx], count=1)
            out.append((
                f"widen threadgroup_barrier mem_flags at AIR line {idx + 1} to include {msl}",
                lines[:idx] + [upd] + lines[idx + 1 :], _orig_map(len(lines), idx, 1, 1),
                [f"- {lines[idx].strip()}", f"+ {upd.strip()}"],
            ))
    for at, ov in dict(((b - 1, None), (a, f"insert threadgroup_barrier(mem_flags::{msl}) after AIR line {a}"))).items():
        if c := _barrier_cand(lines, at, scope, ov):
            out.append(c)
    if det.get("rule") == "race-same-simdgroup" or "same SIMD group" in (f.message or ""):
        for at, w in dict(((b - 1, f"before AIR line {b}"), (a, f"after AIR line {a}"))).items():
            if c := _barrier_cand(lines, at, "simdgroup", f"insert simdgroup_barrier(mem_flags::{msl}) {w}"):
                out.append(c)
    return out


def _alignment(lines: list[str], f) -> list:
    if f.kind != "misaligned" or not 0 < f.line <= len(lines):
        return []
    text = lines[f.line - 1]
    if ("load " not in text and "store " not in text) or not (m := _ALIGN_RE.search(text)) or int(m.group(2)) <= 1:
        return []
    res = corecmd.ask("explainperfcmd", "patch_gen", lines=lines, site={"line": f.line, "kind": "alignment"})
    return [(str(res["summary"]), list(res["patched_lines"]), _orig_map(len(lines), f.line - 1, 1, 1), list(res["diff"]))] if res.get("ok") else []


def _init(lines: list[str], f) -> list:
    if f.kind != "uninit-read" or not 0 < f.line <= len(lines):
        return []
    fn_start = next((i for i in range(f.line - 1, -1, -1) if lines[i].startswith("define ")), 0)
    fault_text = lines[f.line - 1]
    allocas = sorted(
        ((i, m.group(1), m.group(2).strip()) for i in range(fn_start, f.line - 1) if (m := _ALLOCA_RE.match(lines[i]))),
        key=lambda item: (0 if item[1] in fault_text else 1, -item[0]),
    )
    out = []
    for idx, ptr, ty in allocas:
        site = {"line": idx + 2, "kind": "init", "init_ptr": ptr, "val_ty": ty, "zero_lit": _zero_lit(ty)}
        if (res := corecmd.ask("explainperfcmd", "patch_gen", lines=lines, site=site)).get("ok"):
            out.append((str(res["summary"]), list(res["patched_lines"]), _orig_map(len(lines), idx + 1, 0, 1), list(res["diff"])))
    if (lm := _LOAD_RE.match(fault_text)):
        ty, ptr_ty, ptr = lm.group(1).strip(), lm.group(2).strip(), lm.group(3)
        if "addrspace(1)" not in ptr_ty and "addrspace(2)" not in ptr_ty:
            site = {"line": f.line, "kind": "init", "init_ptr": ptr, "val_ty": ty, "zero_lit": _zero_lit(ty)}
            if (res := corecmd.ask("explainperfcmd", "patch_gen", lines=lines, site=site)).get("ok"):
                patched, diff = list(res["patched_lines"]), list(res["diff"])
                if ptr_ty != f"{ty}*":
                    patched[f.line - 1] = patched[f.line - 1].replace(f", {ty}* ", f", {ptr_ty} ", 1)
                    diff[0] = diff[0].replace(f", {ty}* ", f", {ptr_ty} ", 1)
                out.append((str(res["summary"]), patched, _orig_map(len(lines), f.line - 1, 0, 1), diff))
    return out


def gep_alloc_sizes(ll, lines: list) -> list:
    """Allocation size in bytes of the GEP source element type at each AIR line (`leaneval --layout`)."""
    from airlean.lean import exe as leanexe
    leanexe.require("leaneval", "the advisory patch's element size")
    (a,) = leanexe.run("leaneval", [json.dumps({"air": str(ll), "lines": lines})], args=("--layout",))
    r = json.loads(a)
    return r["alloc"] if r.get("status") == "ok" else [None] * len(lines)


def _guard(lines: list[str], d: Dispatch, f, ll) -> list:
    from airlean.lean import verdict
    if f.kind not in ("oob-read", "oob-write"):
        return []
    s = verdict.decide("the advisory patch's guard", {
        "op": "guard_site", "ll": str(Path(ll).resolve()), "kernel": d.kernel, "line": f.line,
    })["site"]
    if s is None:
        return []
    arg = s["arg"]
    bind = next((x for x in d.buffers if isinstance(x, BufferBinding) and x.index == arg["location_index"]), None)
    if arg["kind"] != "buffer" or bind is None or not (size := gep_alloc_sizes(ll, [s["gep_line"]])[0]) or size <= 0:
        return []
    is_load = s["op"] == "load"
    delta = 6 if is_load else 5
    res = corecmd.ask("explainperfcmd", "patch_gen", lines=lines, site={
        "line": f.line, "kind": "guard", "index_reg": s["idx"], "idx_ty": s["idx_ty"],
        "limit_val": (bind.logical_length or bind.length) // size, "is_load": is_load,
        "res_reg": s.get("res") or "", "val_ty": s.get("ty") or "float", "zero_lit": s.get("zero") or "0.0",
        "pred_label": s["label"], "buffer_name": arg["name"] or "buffer", "location_index": arg["location_index"],
        "phi_lines": [pl + delta if pl > f.line else pl for pl in s["phis"]],
    })
    if not res.get("ok"):
        return []
    patched, diff = list(res["patched_lines"]), list(res["diff"])
    orig = _orig_map(len(lines), f.line - 1, 1, len(patched) - len(lines) + 1)
    for pl in s["phis"]:
        diff += [f"- {lines[pl - 1].strip()}", f"+ {patched[orig.index(pl)].strip()}"]
    return [(str(res["summary"]), patched, orig, diff)]


def accept(base, res, before: set, after: set, gone: list) -> bool:
    """Whether the patched run `res` shows the patch, against `base` (Lean decides)."""
    from airlean.lean import verdict
    tgs = lambda r: sorted(list(t) for t in r.threadgroups_run)  # noqa: E731
    ans = verdict.decide("the advisory patch", {
        "op": "patch-accept", "before": sorted(map(list, before), key=repr),
        "after": sorted(map(list, after), key=repr), "gone": [list(g) for g in gone],
        "base_tgs": tgs(base), "tgs": tgs(res), "base_notes": list(base.notes),
        "notes": list(res.notes), "unsupported": None if res.unsupported is None else str(res.unsupported),
    })
    return bool(ans["accept"])


def suggest(ll, d: Dispatch, f, **sem_kw) -> Patch | None:
    """An advisory patch for finding `f` of dispatch `d`, whose AIR is `ll`, or None."""
    from airlean.errors import Unsupported
    from airlean.lean.stageb import run_dispatch
    try:
        base = run_dispatch(str(ll), d, **sem_kw)
    except Unsupported:
        return None
    before = {(g.kind, g.line) for g in base.findings}
    if base.unsupported or (f.kind, f.line) not in before:
        return None
    lines = Path(ll).read_text().split("\n")
    gone = [(f.kind, f.line), (f.kind, (f.details or {}).get("other_line"))]
    cands = (
        [("barrier", c) for c in _barriers(lines, f)] + [("guard", c) for c in _guard(lines, d, f, ll)]
        + [("alignment", c) for c in _alignment(lines, f)] + [("init", c) for c in _init(lines, f)]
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
            after = {(g.kind, orig[g.line - 1] if 0 < g.line <= len(orig) else g.line or None) for g in res.findings}
            if accept(base, res, before, after, gone):
                return Patch(kind, summary, diff)
    return None
