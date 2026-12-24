"""`airlean explain REC --seq N`: the instructions a finding's witness thread ran.

Witness tracing runs in `leaneval` (`lean/AIRLean/Sem/WitTrace.lean`) and backward causal
slicing / `explain-v1` formatting delegates to compiled Lean 4 (`airlean-bin explainperfcmd`
op `explain_slice`, `lean/AIRLean/Report/ExplainCore.lean`). Explanations never alter verdicts.
"""
from __future__ import annotations

import json
import linecache
import re
import struct
import sys
from collections.abc import Mapping, Sequence
from pathlib import Path

from airlean.dispatch import Dispatch
from airlean.errors import ToolError, UsageError
from airlean.lean import corecmd

TRACE, TIME_LIMIT, ASK_SLACK = 30, 60.0, 60.0
_WITNESS_EDGE_STYLE = {
    "po": ("#1f2937", "solid", "po"), "rf": ("#1d4ed8", "solid", "rf"),
    "sw": ("#059669", "bold", "sw"), "bar": ("#7c3aed", "dashed", "bar"),
    "race": ("#dc2626", "bold,dashed", "race"),
}
_SCHED_SEGMENT_RE = re.compile(r"^(?P<kind>t|f|sg)(?P<id>\d+)(?:@(?P<at>\d+))?(?:\*(?P<count>\d+))?$")
_SCHED_TG_RE = re.compile(r"^tg(?P<tg>\d+)$")
_BOUNDARY_ORDER = {"entry": 0, "head": 1, "back_edge": 2}
_BOUNDARY_ALIASES = {
    "entry": "entry", "preheader": "entry", "loop_entry": "entry",
    "head": "head", "header": "head", "loop_head": "head",
    "back_edge": "back_edge", "backedge": "back_edge", "latch": "back_edge", "loop_back_edge": "back_edge",
}
_BARRIER_TOKS = ("air.wg.barrier", "air.simdgroup.barrier", "air.threadgroup.barrier", "barrier")


# --------------------------------------------------------------------------- Lean causal slice

def causal_slice(steps: list[dict], fault_instruction: str, *, fault_line: int | None = None) -> list[dict]:
    """Compute a minimal backward data/sync causal slice via compiled Lean 4 (`explain_slice`)."""
    trace = [
        {"line": int(st.get("line") or 0), "instruction": str(st.get("instruction") or ""),
         "value": None if st.get("value") is None else str(st["value"]), "src": st.get("src")}
        for st in steps
    ]
    ans = corecmd.ask(
        "explainperfcmd", "explain_slice", trace=trace,
        fault_instruction=fault_instruction or "", fault_line=int(fault_line) if fault_line is not None else 0,
    )
    sliced = list(ans.get("causal_slice") or [])
    return [s for s in sliced if s.get("role") != "fault"] if (fault_line is None or not fault_instruction) else sliced


def format_causal_slice(slice_steps: list[dict], total_steps: int) -> list[str]:
    non_fault = sum(1 for s in slice_steps if s.get("role") != "fault")
    out = [f"causal slice ({non_fault} of {total_steps} trace instructions leading to the finding):"]
    for s in slice_steps:
        role = s.get("role", "def")
        val = "" if s.get("value") is None else f"  = {s['value']}"
        src = f"  [{s['src']}]" if s.get("src") else ""
        tag = "<- fault" if role == "fault" else f"[{role}]"
        out.append(f"  {tag:8s} AIR line {s['line']}: {s['instruction']}{val}{src}")
    return out


# --------------------------------------------------------------------------- Dartagnan-style witness DOT graph

def _parse_thread_scope(
    raw: object, *, default_tg: tuple[int, ...] = (0, 0, 0), simd_width: int = 32, tptg: Sequence[int] | None = None
) -> tuple[tuple[int, ...], int, tuple[int, ...]]:
    def _nc(v: object) -> tuple[int, ...]:
        if isinstance(v, int):
            return (v,)
        return tuple(v) if isinstance(v, (list, tuple)) and v and all(isinstance(x, int) for x in v) else (0,)

    tg, tid, explicit_sg = default_tg, (0, 0, 0), None
    if isinstance(raw, Mapping):
        if "tg" in raw or "threadgroup" in raw:
            tg = _nc(raw.get("tg", raw.get("threadgroup")))
        if "tid" in raw or "thread" in raw:
            tid = _nc(raw.get("tid", raw.get("thread")))
        if (sg_v := raw.get("simdgroup", raw.get("sg"))) is not None:
            explicit_sg = int(sg_v)
    elif isinstance(raw, (list, tuple)):
        if len(raw) == 2 and isinstance(raw[0], (list, tuple, int)) and isinstance(raw[1], (list, tuple, int)):
            tg, tid = _nc(raw[0]), _nc(raw[1])
        else:
            tid = _nc(raw)
    elif isinstance(raw, int):
        tid = (raw,)
    if explicit_sg is not None:
        return tg, explicit_sg, tid
    if len(tid) == 1:
        linear = tid[0]
    else:
        tx, ty, tz = tid[0], (tid[1] if len(tid) > 1 else 0), (tid[2] if len(tid) > 2 else 0)
        linear = (tx + int(tptg[0]) * (ty + int(tptg[1]) * tz)
                  if tptg and len(tptg) >= 2 and int(tptg[0]) > 0 and int(tptg[1]) > 0 else tx + 32 * ty + 1024 * tz)
    return tg, linear // max(1, int(simd_width)), tid


def export_witness_dot(finding: dict, trace: dict | None = None) -> str:
    """Export a Dartagnan-style cross-thread witness relation graph in Graphviz DOT."""
    esc = lambda t: str(t).replace("\\", "\\\\").replace('"', '\\"').replace("\r", "").replace("\n", "\\n")  # noqa: E731
    did = lambda p, r: f"{p}_{re.sub(r'[^A-Za-z0-9_]', '_', str(r))}"  # noqa: E731
    fc = lambda c: str(c[0]) if len(c) == 1 else f"({','.join(str(x) for x in c)})"  # noqa: E731
    is_bar = lambda s: any(tok in (s or "").lower() for tok in _BARRIER_TOKS)  # noqa: E731

    f, tr = dict(finding or {}), dict(trace or {})
    det = dict(f.get("details") or {}) if isinstance(f.get("details"), Mapping) else {}
    sw = int(tr.get("simd_width") or det.get("simd_width") or f.get("simd_width") or 32)
    tptg = tr.get("threads_per_threadgroup") or det.get("threads_per_threadgroup") or f.get("tptg")
    nodes, node_order, edges, seen_edges = {}, [], [], set()

    def add_node(nid: str, scope: tuple, label: str, *, fault: bool = False, bar: bool = False) -> None:
        if nid not in nodes:
            node_order.append(nid)
        nodes[nid] = {"tg": scope[0], "sg": scope[1], "tid": scope[2], "label": label, "fault": fault, "bar": bar}

    def add_edge(src: str, dst: str, kind: str, label: str | None = None) -> None:
        k = kind.lower() if kind.lower() in _WITNESS_EDGE_STYLE else "sw"
        key = (src, dst, k, label if label is not None else _WITNESS_EDGE_STYLE[k][2])
        if key not in seen_edges:
            seen_edges.add(key)
            edges.append(key)

    p_scope = _parse_thread_scope(f.get("thread"), simd_width=sw, tptg=tptg)
    partner_raw = (f.get("other_thread")
                   or (tr["partner"].get("thread") if isinstance(tr.get("partner"), Mapping) else None)
                   or (f["partner"].get("thread") if isinstance(f.get("partner"), Mapping) else None))
    q_scope = (None if partner_raw is None else
               _parse_thread_scope(partner_raw, default_tg=p_scope[0], simd_width=sw, tptg=tptg))
    exp_events = tr.get("events") if isinstance(tr.get("events"), list) else None
    exp_edges = (tr.get("edges") if isinstance(tr.get("edges"), list)
                 else (tr.get("relations") if isinstance(tr.get("relations"), list) else None))

    if exp_events:
        by_th: dict[tuple, list[str]] = {}
        for idx, ev in enumerate(exp_events):
            if not isinstance(ev, Mapping):
                continue
            eid = str(ev.get("id") or f"e{idx}")
            sc = (_parse_thread_scope(ev, default_tg=p_scope[0], simd_width=sw, tptg=tptg)
                  if any(k in ev for k in ("thread", "tid", "tg")) else p_scope)
            op = str(ev.get("op") or ev.get("instruction") or ev.get("kind") or "op")
            addr = f" @{ev['address']}" if ev.get("address") is not None else ""
            lbl = f"L{ev['line']}: {op}{addr}" if ev.get("line") is not None else f"{op}{addr}"
            add_node(eid, sc, lbl, fault=bool(ev.get("fault")), bar=bool(ev.get("barrier")) or is_bar(op))
            by_th.setdefault(sc, []).append(eid)
        if not any((isinstance(e, Mapping) and str(e.get("kind", "")).lower() == "po")
                   or (isinstance(e, (list, tuple)) and len(e) >= 3 and str(e[2]).lower() == "po")
                   for e in (exp_edges or ())):
            for ids in by_th.values():
                for a, b in zip(ids, ids[1:]):
                    add_edge(a, b, "po")
    else:
        prev_by_sc, bars_by_tg = {}, {}

        def _add_steps(seq, default_sc: tuple, pfx: str, allow_override: bool) -> str | None:
            last = None
            for idx, st in enumerate(seq):
                if not isinstance(st, Mapping):
                    continue
                sc = (_parse_thread_scope(st, default_tg=p_scope[0], simd_width=sw, tptg=tptg)
                      if allow_override and any(k in st for k in ("thread", "tid", "tg")) else default_sc)
                nid, instr = str(st.get("id") or f"{pfx}{idx}"), str(st.get("instruction") or st.get("op") or "step")
                val = f" = {st['value']}" if allow_override and st.get("value") is not None else ""
                lbl = f"L{st['line']}: {instr}{val}" if st.get("line") is not None else f"{instr}{val}"
                is_b = is_bar(instr)
                add_node(nid, sc, lbl, bar=is_b)
                if sc in prev_by_sc:
                    add_edge(prev_by_sc[sc], nid, "po")
                prev_by_sc[sc], last = nid, (nid if sc == default_sc else last)
                if is_b:
                    bars_by_tg.setdefault(sc[0], []).append(nid)
            return last

        _add_steps(tr.get("steps") if isinstance(tr.get("steps"), list) else (), p_scope, "s", True)
        fi = tr.get("fault") if isinstance(tr.get("fault"), Mapping) else {}
        f_line, f_kind = fi.get("line", f.get("line")), str(fi.get("kind") or f.get("kind") or "finding")
        f_instr = str(fi.get("instruction") or f.get("instruction") or f.get("kind") or "fault")
        add_node("fault", p_scope, f"{f'L{f_line}: ' if f_line is not None else ''}{f_instr}\\n[{f_kind}]",
                 fault=True, bar=is_bar(f_instr))
        if p_scope in prev_by_sc:
            add_edge(prev_by_sc[p_scope], "fault", "po")
        if q_scope is not None:
            p_last = _add_steps(tr.get("partner_steps") or tr.get("other_steps") or (), q_scope, "p", False)
            po = (tr.get("partner") if isinstance(tr.get("partner"), Mapping)
                  else (f.get("partner") if isinstance(f.get("partner"), Mapping) else {}))
            p_line, p_instr = po.get("line", det.get("other_line")), str(po.get("instruction") or det.get("other_instruction") or "partner access")
            add_node("partner", q_scope, f"L{p_line}: {p_instr}" if p_line is not None else p_instr,
                     fault=True, bar=is_bar(p_instr))
            if p_last is not None:
                add_edge(p_last, "partner", "po")
            ek, addr = ("bar" if "barrier" in f_kind.lower() else "race"), (f.get("address") or det.get("address"))
            add_edge("fault", "partner", ek, label=f"{ek} ({addr})" if addr else ek)
        for bn in bars_by_tg.values():
            for a, b in zip(bn, bn[1:]):
                if nodes[a]["tid"] != nodes[b]["tid"]:
                    add_edge(a, b, "bar")

    for e in (exp_edges or ()):
        if isinstance(e, Mapping):
            src, dst, kind, lbl = str(e.get("src", "")), str(e.get("dst", "")), str(e.get("kind") or e.get("rel") or "sw"), e.get("label")
        elif isinstance(e, (list, tuple)) and len(e) >= 3:
            src, dst, kind, lbl = str(e[0]), str(e[1]), str(e[2]), (e[3] if len(e) >= 4 else None)
        else:
            continue
        if src and dst:
            add_edge(src, dst, kind, label=str(lbl) if lbl is not None else None)

    hier: dict = {}
    for nid in node_order:
        nd = nodes[nid]
        hier.setdefault(nd["tg"], {}).setdefault(nd["sg"], {}).setdefault(nd["tid"], []).append(nid)
    title = f"{f.get('kind', 'witness')} in {f.get('kernel', 'kernel')}"
    lines = [
        "digraph witness_graph {", "  rankdir=TB;", "  compound=true;", f'  label="{esc(title)}";',
        '  labelloc="t";', '  fontname="Helvetica";',
        '  node [shape=box, fontname="monospace", fontsize=10];', '  edge [fontname="Helvetica", fontsize=9];',
    ]
    for tg in sorted(hier):
        tgc = did("cluster_tg", "_".join(str(x) for x in tg))
        lines += [f"  subgraph {tgc} {{", f'    label="threadgroup {esc(fc(tg))}";', '    style="rounded"; color="#475569";']
        for sg in sorted(hier[tg]):
            sgc = did(f"{tgc}_sg", sg)
            lines += [f"    subgraph {sgc} {{", f'      label="simdgroup {sg}";', '      style="dashed"; color="#64748b";']
            for tid in sorted(hier[tg][sg]):
                thc = did(f"{sgc}_th", "_".join(str(x) for x in tid))
                lines += [f"      subgraph {thc} {{", f'        label="thread {esc(fc(tid))}";', '        style="dotted"; color="#94a3b8";']
                for nid in hier[tg][sg][tid]:
                    nd = nodes[nid]
                    st = (', style="filled", fillcolor="#fee2e2", color="#dc2626"' if nd["fault"]
                          else (', style="filled", fillcolor="#ede9fe", color="#7c3aed"' if nd["bar"] else ""))
                    lines.append(f'        "{esc(nid)}" [label="{esc(nd["label"])}"{st}];')
                lines.append("      }")
            lines.append("    }")
        lines.append("  }")
    for src, dst, kind, lbl in edges:
        color, style, _ = _WITNESS_EDGE_STYLE[kind]
        extra = ', dir="both"' if kind == "race" else ""
        lines.append(f'  "{esc(src)}" -> "{esc(dst)}" [label="{esc(lbl)}", '
                     f'color="{color}", fontcolor="{color}", style="{style}"{extra}];')
    return "\n".join(lines + ["}"]) + "\n"


# --------------------------------------------------------------------------- Stateright-style schedule token

def _norm_choice(item: object, default_tg: int) -> dict:
    if isinstance(item, Mapping):
        tg = int(item.get("tg", item.get("targetTg", default_tg)))
        is_fire = (str(item.get("kind", "run")).lower() == "fire"
                   or (("simdgroup" in item or "sg" in item) and "thread" not in item))
        e: dict = ({"tg": tg, "kind": "fire", "simdgroup": int(item.get("simdgroup", item.get("sg", 0)))} if is_fire
                   else {"tg": tg, "kind": "run", "thread": int(item.get("thread", item.get("tid", 0)))})
        if (at := next((item[k] for k in ("at", "line", "step", "pc") if item.get(k) is not None), None)) is not None:
            e["at"] = int(at)
        if item.get("count") is not None and int(item["count"]) > 1:
            e["count"] = int(item["count"])
        return e
    if isinstance(item, (list, tuple)):
        if len(item) >= 2 and isinstance(item[0], str):
            tag, idx = item[0].lower(), int(item[1])
            if tag not in ("fire", "f", "sg", "run", "t", "thread"):
                raise ValueError(f"unsupported schedule choice tag: {item[0]!r}")
            e = ({"tg": default_tg, "kind": "fire", "simdgroup": idx} if tag in ("fire", "f", "sg")
                 else {"tg": default_tg, "kind": "run", "thread": idx})
            if len(item) >= 3 and item[2] is not None:
                e["at"] = int(item[2])
            return e
        if len(item) == 2 and all(isinstance(x, int) for x in item):
            return {"tg": default_tg, "kind": "run", "thread": int(item[0]), "at": int(item[1])}
    if isinstance(item, int):
        return {"tg": default_tg, "kind": "run", "thread": int(item)}
    raise ValueError(f"unsupported schedule choice entry: {item!r}")


def format_schedule_token(choices: object, *, tg: int | None = None) -> str:
    default_tg = 0 if tg is None else int(tg)
    if isinstance(choices, Mapping):
        if tg is None and ("targetTg" in choices or "tg" in choices):
            default_tg = int(choices.get("targetTg", choices.get("tg", 0)))
        raw_items = choices.get("choices", choices.get("steps", ()))
    else:
        raw_items = list(choices) if choices is not None else []
    if not raw_items:
        return "" if tg is None else f"tg{default_tg}:"
    groups: list[tuple[int, list[str]]] = []
    for raw in raw_items:
        e = _norm_choice(raw, default_tg)
        seg = ((f"f{e['simdgroup']}" if e["kind"] == "fire" else f"t{e['thread']}")
               + (f"@{e['at']}" if "at" in e else "") + (f"*{e['count']}" if e.get("count", 1) > 1 else ""))
        if not groups or groups[-1][0] != int(e["tg"]):
            groups.append((int(e["tg"]), [seg]))
        else:
            groups[-1][1].append(seg)
    return ";".join(f"tg{g}:{'/'.join(segs)}" for g, segs in groups)


def parse_schedule_token(token: str) -> list[dict]:
    if not (text := (token or "").strip()):
        return []
    out: list[dict] = []
    for block in text.split(";"):
        if not (block := block.strip()):
            raise ValueError(f"empty threadgroup block in schedule token: {token!r}")
        if ":" in block:
            tg_part, body = block.split(":", 1)
            if not (m_tg := _SCHED_TG_RE.fullmatch(tg_part.strip())):
                raise ValueError(f"invalid threadgroup prefix {tg_part!r} in schedule token {token!r}")
            cur_tg = int(m_tg.group("tg"))
        else:
            cur_tg, body = 0, block
        for seg in (s.strip() for s in body.strip().split("/") if body.strip()):
            if not (m := _SCHED_SEGMENT_RE.fullmatch(seg)):
                raise ValueError(f"invalid schedule segment {seg!r} in token {token!r}")
            e: dict = ({"tg": cur_tg, "kind": "run", "thread": int(m.group("id"))} if m.group("kind") == "t"
                       else {"tg": cur_tg, "kind": "fire", "simdgroup": int(m.group("id"))})
            if m.group("at") is not None:
                e["at"] = int(m.group("at"))
            if m.group("count") is not None:
                if (cnt := int(m.group("count"))) < 1:
                    raise ValueError(f"repeat count must be >= 1 in segment {seg!r}")
                if cnt > 1:
                    e["count"] = cnt
            out.append(e)
    return out


# --------------------------------------------------------------------------- GPUVerify-style loop-boundary summary

def _fmt_access_flags(flags: object) -> str:
    if not flags:
        return "none"
    if isinstance(flags, Mapping):
        parts = []
        for nm in sorted(flags, key=str):
            v = flags[nm]
            if isinstance(v, Mapping):
                bits = "".join(t for k, t in (("read", "R"), ("write", "W"), ("atomic", "A"), ("race", "!")) if v.get(k))
                parts.append(f"{nm}={bits or '-'}")
            elif isinstance(v, bool):
                if v:
                    parts.append(str(nm))
            elif isinstance(v, (list, tuple, set)):
                parts.append(f"{nm}={','.join(sorted(str(x) for x in v))}")
            else:
                parts.append(f"{nm}={v}")
        return ", ".join(parts) or "none"
    return (", ".join(sorted(str(x) for x in flags)) or "none") if isinstance(flags, (list, tuple, set)) else str(flags)


def format_loop_boundary_summary(snapshots: list[dict]) -> str:
    if not snapshots:
        return "loop boundary summary: (none)"
    nb = lambda r: _BOUNDARY_ALIASES.get(s := str(r or "head").strip().lower().replace("-", "_").replace(" ", "_"), s)  # noqa: E731
    indexed = sorted(enumerate(snapshots), key=lambda p: (
        str(p[1].get("loop", p[1].get("loop_id", ""))),
        int(p[1].get("iteration", p[1].get("iter", 0)) or 0),
        _BOUNDARY_ORDER.get(nb(p[1].get("boundary", p[1].get("phase"))), 99), p[0],
    ))
    lines, prev_vars = [f"loop boundary summary ({len(snapshots)} snapshot(s)):"], {}
    for _, snap in indexed:
        boundary = nb(snap.get("boundary", snap.get("phase", snap.get("kind", "head"))))
        meta_bits = [f"{lbl}={v}" for lbl, v in (
            ("loop", snap.get("loop", snap.get("loop_id"))), ("iter", snap.get("iteration", snap.get("iter"))),
            ("line", snap.get("line")), ("thread", snap.get("thread")),
        ) if v is not None]
        raw_vars = snap.get("vars", snap.get("variables", snap.get("state", snap.get("registers", {}))))
        cur_vars, var_parts = {}, []
        if isinstance(raw_vars, Mapping):
            for k in sorted(raw_vars, key=str):
                vs = fmt_value(raw_vars[k])
                cur_vars[str(k)] = vs
                was = f" (was {prev_vars[str(k)]})" if str(k) in prev_vars and prev_vars[str(k)] != vs else ""
                var_parts.append(f"{k}={vs}{was}")
        lines += [
            f"  [{boundary:9s}]" + (f" ({', '.join(meta_bits)})" if meta_bits else ""),
            f"    vars:   {', '.join(var_parts) if var_parts else '(no vars)'}",
            f"    access: {_fmt_access_flags(snap.get('access_flags', snap.get('accesses', snap.get('flags'))))}",
        ]
        if isinstance((inv := snap.get("invariants") or snap.get("predicates")), (list, tuple)) and inv:
            lines.append(f"    inv:    {'; '.join(str(x) for x in inv)}")
        if cur_vars:
            prev_vars = cur_vars
    return "\n".join(lines)


# --------------------------------------------------------------------------- value formatting, Lean trace & context

def fmt_value(v, limit: int = 4) -> str:
    if isinstance(v, tuple):
        return f"({', '.join(fmt_value(x) for x in v[:limit])}{', ...' if len(v) > limit else ''})"
    if isinstance(v, float):
        return f"{v:.6g}"
    return hex(v) if isinstance(v, int) and abs(v) >= 1 << 32 else str(v)


def _value(v):
    if isinstance(v, list):
        return tuple(_value(x) for x in v)
    if isinstance(v, dict):
        k, b = ("float", v["f"] << 16) if v["k"] == "bfloat" else (v["k"], v["f"])
        fmt, n = {"half": ("<e", 2), "float": ("<f", 4), "double": ("<d", 8)}[k]
        return struct.unpack(fmt, b.to_bytes(n, "little"))[0]
    return v


def lean_trace(ll, d: Dispatch, f, last: int, time_limit: float = TIME_LIMIT) -> tuple:
    from airlean.engine.runopts import SemOptions
    from airlean.lean import stageb as leanstageb
    wit, tgs = [list(f.thread[0]), list(f.thread[1])], [tuple(f.thread[0])]
    if f.other_thread and tuple(f.other_thread[0]) != tgs[0]:
        tgs.append(tuple(f.other_thread[0]))
    keys = {"findings_only": True, "trace": {"thread": wit, "last": last, "stop": [f.kind, f.line]}}
    r = leanstageb.ask(str(ll), d, tgs, 0, 2_000_000, SemOptions(time_limit=time_limit, tg_extra_time=0.0),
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
    return linecache.getline(str(ll), line).strip()


def load_air(d: Dispatch):
    from airlean.engine.pipeline import linked_ll_for_dispatch
    from airlean.errors import Unsupported
    try:
        ll, how = linked_ll_for_dispatch(d, None)
    except Unsupported as e:
        raise ToolError(f"no AIR for {d.kernel}: linked functions: {e}") from None
    if ll is None:
        raise ToolError(f"no AIR for {d.kernel}: {how}")
    return ll


def source_context(src: str | None, *, source_text: str | None = None, context: int = 3) -> list[dict] | None:
    if not src or not (m := re.fullmatch(r"(?P<path>[^:\n]+):(?P<line>\d+)", src.strip())):
        return None
    lineno, lines = int(m["line"]), (source_text.splitlines() if source_text else None)
    if lines is None:
        from airlean.engine import sandbox
        if not sandbox.untrusted() and (p := Path(m["path"]).expanduser()).is_file():
            try:
                lines = p.read_text(encoding="utf-8", errors="replace").splitlines()
            except OSError:
                lines = None
    if not lines or not 1 <= lineno <= len(lines):
        return None
    return [{"line": i, "text": lines[i - 1], "fault": i == lineno}
            for i in range(max(1, lineno - context), min(len(lines), lineno + context) + 1)]


def _fmt_source_context(ctx: list[dict] | None, src: str | None) -> list[str]:
    if not ctx:
        return []
    return [f"source context ({src}):" if src else "source context:"] + [
        f"  {'>' if r['fault'] else ' '} {r['line']:4d} | {r['text']}" for r in ctx]


def _fmt_trust_assumptions(trust: dict) -> str:
    assumptions = [str(a) for a in (trust.get("assumptions") or []) if a]
    if isinstance((raw_states := trust.get("assumption_states")), list) and raw_states:
        state_map, ordered = {}, list(assumptions)
        for item in raw_states:
            if isinstance(item, dict) and item.get("id"):
                aid, trig = str(item["id"]), item.get("triggered")
                state_map[aid] = "triggered" if trig is True else ("not triggered" if trig is False else "unknown")
                if aid not in ordered:
                    ordered.append(aid)
        return ", ".join(f"{a} ({state_map[a]})" if a in state_map else a for a in ordered) or "none"
    return ", ".join(assumptions) or "none"


def _format_trust_lines(trust: dict) -> list[str]:
    decider, theorems = str(trust.get("decider") or ""), [str(t) for t in (trust.get("theorems") or []) if t]
    if not (decider or theorems or "assumptions" in trust or trust.get("assumption_states")):
        return []
    return (["trust:"] + ([f"  decider: {decider}"] if decider else [])
            + ([f"  theorems: {', '.join(theorems)}"] if theorems else [])
            + [f"  assumptions: {_fmt_trust_assumptions(trust)}"])


def explain_non_thread(f, *, rec=None, ll=None, d: Dispatch | None = None) -> tuple[list[str], dict]:
    from airlean.cli import format_finding
    from airlean.engine.findings import ADVICE
    det, out, kd = f.details or {}, [format_finding(f)], {"category": "other", "facts": []}

    def add(label: str, val: str) -> None:
        out.append(f"  {label}: {val}")
        kd["facts"].append({"label": label, "value": val})

    src_tag = str(det.get("source", ""))
    if f.kind == "dispatch-race":
        kd["category"] = "hazard"
        add("operation A", f"{det.get('op_a', 'dispatch')} {det.get('kernel_a', '?')} (seq {det.get('seq_a')})")
        add("operation B", f"{det.get('op_b', 'dispatch')} {det.get('kernel_b', f.kernel)} (seq {det.get('seq_b')})")
        if det.get("relation"):
            add("ordering", f"unordered ({det['relation']})")
        if det.get("buffer") or f.address:
            add("buffer", str(f.address or det.get("buffer")))
        if det.get("conflict") or det.get("directions"):
            add("conflict", str(det.get("conflict") or "/".join(det.get("directions") or ())))
    elif f.kind == "host-race":
        kd["category"] = "hazard"
        add("GPU operation", f"{det.get('gpu', 'access')} in {f.kernel} (cb {det.get('cb')}, seq {det.get('seq')})")
        add("host access", f"{det.get('cpu', 'access')} on thread {det.get('tid')} while cb status={det.get('status')}")
        if det.get("buffer") or f.address:
            add("buffer", str(f.address or det.get("buffer")))
    elif f.kind in ("use-after-free", "api-concurrent-use", "api-validation") or src_tag.startswith("api"):
        kd["category"] = "api"
        if f.kind == "use-after-free":
            add("buffer", f"{det.get('buffer')} ({det.get('how', 'released')})")
            add("command buffer", f"cb {det.get('cb')} (status={det.get('status')}, unretained={det.get('unretained')})")
        elif f.kind == "api-concurrent-use":
            tids = det.get("tids") or ["?", "?"]
            add("encoder", f"{det.get('enc')} (cb {det.get('cb')})")
            add("thread A", f"tid {tids[0]} inside {det.get('sel')}")
            add("thread B", f"tid {tids[1]} inside {det.get('other_sel')}")
        elif det.get("validation"):
            add("validation", str(det["validation"]))
    else:
        if f.kind in ("unwritten-read", "launch-limit", "gpu-error"):
            kd["category"], keys = "hazard", ("buffer", "cb", "seq", "what", "static", "dynamic", "rule")
        elif f.kind in ("wrong-result", "fuzz-mismatch", "nan-origin", "precision-loss") or src_tag.startswith(("fuzz", "nan")):
            kd["category"] = "fuzz" if "fuzz" in src_tag or f.kind in ("wrong-result", "fuzz-mismatch") else "numeric"
            keys = ("op", "dtype", "shape", "gpu_value", "cpu_value", "ulp", "bound", "origin_kernel", "origin_seq", "birth_line")
        else:
            keys = ("rule", "cas_line", "buffer", "cb", "seq")
        for k in keys:
            if det.get(k) is not None:
                add(k, str(det[k]))
        if kd["category"] in ("fuzz", "numeric"):
            for i, step in enumerate((det.get("lineage") or det.get("births") or ())[:10], 1):
                add(f"lineage[{i}]", str(step))

    if isinstance((trust := det.get("trust")), dict) and trust:
        kd["trust"] = trust
        if dec := str(trust.get("decider") or ""):
            add("trust decider", dec)
        if thms := [str(t) for t in (trust.get("theorems") or []) if t]:
            add("trust theorems", ", ".join(thms))
        if "assumptions" in trust or trust.get("assumption_states"):
            add("trust assumptions", _fmt_trust_assumptions(trust))
    if src_ctx := source_context(f.src, source_text=d.source if d is not None and isinstance(d.source, str) else None):
        out += _fmt_source_context(src_ctx, f.src)
        kd["source_context"] = src_ctx
    if ll is not None and f.line:
        out.append(f"  AIR line {f.line}: {ll_text(ll, f.line)}  <- {f.kind}")
    if adv := ADVICE.get(f.kind):
        out.append(f"what to do: {adv}")
        kd["advice"] = adv
    if ll is not None:
        out.append(f"AIR: {ll}")
    return out, kd


# --------------------------------------------------------------------------- fingerprint resolution & finalization

def resolve_fingerprint(rec, fp: str, *, pid: int | None = None, need_thread: bool = False,
                        allow_gpu: bool = False) -> tuple[int, int | None]:
    f, seq, f_pid = resolve_fingerprint_finding(rec, fp, pid=pid, need_thread=need_thread, allow_gpu=allow_gpu)
    if seq is None:
        raise UsageError(f"finding {fp} ({f.kind}) has no dispatch sequence number")
    return seq, f_pid


def resolve_fingerprint_finding(rec, fp: str, *, pid: int | None = None, need_thread: bool = False,
                                allow_gpu: bool = False, preview: bool = False) -> tuple:
    from airlean import analyze
    from airlean.record.reader import read_without_snapshots
    from airlean.report.output import finding_fingerprint
    want = (fp or "").strip().lower()
    if not want or not re.fullmatch(r"[0-9a-f]{4,16}", want):
        raise UsageError(f"--fingerprint {fp!r}: expected 4-16 hex characters")
    ds, _ = read_without_snapshots(rec)
    ds = [d for d in ds if pid is None or d.pid == pid]
    if not ds:
        raise UsageError(f"no launches in {rec}" + (f" for pid {pid}" if pid is not None else ""))

    def _matches(fs):
        out = {}
        for f in fs:
            if (need_thread and not f.thread) or not (f_fp := finding_fingerprint(f)).startswith(want):
                continue
            det = f.details or {}
            f_pid, f_seq = (f.witness[0], f.witness[2]) if f.witness is not None else (det.get("pid"), det.get("seq", det.get("seq_b")))
            if pid is None or f_pid is None or f_pid == pid:
                out.setdefault(f_fp, (f, f_seq, f_pid))
        return out

    opts = analyze.Options(gpu=False, sem=True, hazard=not need_thread, cache=True,
                           workers=1 if len(ds) <= 4 else 4, canaries=False, preview=preview)
    hits = _matches(analyze.run_pipeline(ds, str(rec), opts).findings)
    if not hits and allow_gpu:
        gpu_opts = analyze.Options(gpu=True, sem=False, hazard=False, cache=True, workers=1, canaries=False, preview=preview)
        hits = _matches(analyze.run_pipeline(ds, str(rec), gpu_opts).findings)
    if not hits:
        raise UsageError(f"no finding matching fingerprint {want} in {rec}")
    if len(hits) > 1:
        raise UsageError(f"fingerprint prefix {want} matches {len(hits)} findings: {', '.join(sorted(hits))}")
    return next(iter(hits.values()))


def _finalize_explain(rep, d: Dispatch, rec, *, preview: bool = False, seal_log=None) -> None:
    if not rep.findings:
        return
    from collections import Counter

    from airlean.analyze import _cap_untested_builds, _run_builds, certificates, launches_file
    from airlean.engine.findings import gate_preview, guard_tiers
    from airlean.engine.pipeline import apple_origin, cap_apple, tag_code
    from airlean.engine.verify import lean_replay, replayed
    from airlean.lean import seal
    tag_code(rep.findings, d)
    if fs := [f for f in rep.findings if replayed(f)]:
        with launches_file(rec, [d], {d.key()}) as path:
            lean_replay(fs, certificates(fs, [d], [d], [rep], path, keep=replayed), Counter(), [])
    if why := apple_origin(d):
        cap_apple(rep.findings, {d.key(): why})
    _cap_untested_builds(rep.findings, _run_builds(rec, gpu=False))
    gate_preview(rep.findings, preview=preview)
    rep.findings = guard_tiers(rep.findings)
    if seal_log is not None:
        seal.verify_seals(rep.findings, seal_log)


def _select_finding(items: list, *, seq: int, finding: int, fingerprint: str | None, label: str, finding_fingerprint):
    if fingerprint:
        want = fingerprint.strip().lower()
        if not (hits := [x for x in items if finding_fingerprint(x).startswith(want)]):
            raise UsageError(f"--fingerprint {fingerprint}: no matching {label} in seq {seq}")
        if len(fps := {finding_fingerprint(x) for x in hits}) > 1:
            raise UsageError(f"--fingerprint {fingerprint} matches multiple findings in seq {seq}: {', '.join(sorted(fps))}")
        return hits[0]
    if not 1 <= finding <= len(items):
        raise UsageError(f"--finding {finding}: seq {seq} has {len(items)} {label}s")
    return items[finding - 1]


# --------------------------------------------------------------------------- shared explain core & entrypoints

def _collect_explain(rec, seq: int, *, pid: int | None, finding: int, last: int,
                     fingerprint: str | None, preview: bool, want_slice: bool):
    from airlean.analyze import anchor
    from airlean.engine.pipeline import analyze_dispatch, source_place
    from airlean.lean import seal
    from airlean.record.reader import read_without_snapshots
    from airlean.report.export import launch
    from airlean.report.output import finding_fingerprint
    ds, full = read_without_snapshots(rec)
    d = full(launch(ds, seq, pid))
    del ds
    with seal.session() as seal_log:
        rep = analyze_dispatch(d, None)
        if rep.ll is None or rep.unsupported or rep.error:
            raise ToolError(f"seq {seq} ({d.kernel}) was not analysed: {rep.unsupported or rep.error}")
        _finalize_explain(rep, d, rec, preview=preview, seal_log=seal_log)
    ll, fs = Path(rep.ll), [f for f in rep.findings if f.thread]
    if not fs:
        non_th = None
        if rep.findings:
            anchor(rep.findings, lambda _: rep.ll)
            non_th = _select_finding(rep.findings, seq=seq, finding=finding, fingerprint=fingerprint,
                                     label="stage B finding", finding_fingerprint=finding_fingerprint)
        return {"d": d, "ll": ll, "f": None, "non_th": non_th}
    anchor(fs, lambda _: rep.ll)
    f = _select_finding(fs, seq=seq, finding=finding, fingerprint=fingerprint,
                        label="finding with a witness thread", finding_fingerprint=finding_fingerprint)
    trace, hit, notes = lean_trace(ll, d, f, last)
    place = source_place(d, ll) or (lambda _n: None)
    steps = [{"line": int(ln), "instruction": ll_text(ll, ln), "value": None if v is None else fmt_value(v),
              "src": place(ln)} for ln, v in trace]
    cslice = causal_slice(steps, ll_text(ll, f.line), fault_line=int(f.line) if hit else None) if want_slice else None
    fsrc = place(f.line) or f.src
    return {"d": d, "ll": ll, "f": f, "non_th": None, "hit": hit, "notes": notes, "place": place, "steps": steps,
            "cslice": cslice, "fsrc": fsrc,
            "src_ctx": source_context(fsrc, source_text=d.source if isinstance(d.source, str) else None)}


def _base_doc(rec, seq: int, kernel: str, *, finding_obj=None, air_path: str = "", **extra) -> dict:
    from airlean import __version__
    from airlean.cli import tidy
    return {
        "schema": "airlean-explain", "schema_version": 1, "airlean_version": __version__,
        "recording": tidy(str(rec)), "seq": int(seq), "kernel": kernel, "finding": finding_obj,
        "hit": False, "steps": [], "fault": None, "partner": None, "notes": [],
        "advisory_patch": None, "air_path": tidy(air_path) if air_path else "", **extra,
    }


def _finding_dict(f) -> dict:
    from airlean.cli import tidy
    from airlean.report.output import finding_fingerprint
    trust = (f.details or {}).get("trust")
    return {
        "fingerprint": finding_fingerprint(f), "kind": f.kind, "tier": f.tier, "line": int(f.line),
        "src": tidy(f.src) if f.src else "", "message": tidy(f.message),
        "thread": [list(f.thread[0]), list(f.thread[1])] if f.thread else None,
        "other_thread": [list(f.other_thread[0]), list(f.other_thread[1])] if f.other_thread else None,
        **({"trust": trust} if isinstance(trust, dict) and trust else {}),
    }


def patch_lines(ll, d: Dispatch, f, place) -> list:
    from airlean.report.patch import suggest
    if (p := suggest(ll, d, f)) is None:
        return ["advisory patch: none (tried: a barrier for a race inside one threadgroup, a bounds "
                "guard for an out-of-bounds access to a buffer argument, relaxed alignment for a "
                "misaligned access, and zero-initialisation for an uninitialised read)"]
    src = place(f.line)
    return ["advisory patch (advice only: the finding and the exit status stay as they are):",
            f"  {p.summary}" + (f"  [{src}]" if src else ""), *(f"    {x}" for x in p.diff),
            "  checked again on stage B's engine (the Lean finder) with the same launch: the finding "
            "is gone and nothing new is reported"]


def explain(rec, seq: int, *, pid: int | None = None, finding: int = 1, last: int = TRACE,
            patch: bool = False, fingerprint: str | None = None, preview: bool = False,
            causal_slice: bool = False) -> list:
    from airlean.cli import format_finding
    st = _collect_explain(rec, seq, pid=pid, finding=finding, last=last,
                          fingerprint=fingerprint, preview=preview, want_slice=causal_slice)
    d, ll, f = st["d"], st["ll"], st["f"]
    if f is None:
        return explain_non_thread(st["non_th"], rec=rec, ll=ll, d=d)[0] if st["non_th"] is not None else [
            f"seq {seq} ({d.kernel}): no stage B finding with a witness thread"]
    wit, hit, place, steps = (tuple(f.thread[0]), tuple(f.thread[1])), st["hit"], st["place"], st["steps"]
    out = [format_finding(f), f"witness thread {wit[1]} of threadgroup {wit[0]}: its last "
           f"{len(steps)} instructions" + (" before the finding" if hit else "")]
    out += [f"  AIR line {s['line']}: {s['instruction']}" + ("" if s["value"] is None else f"  = {s['value']}")
            + (f"  [{s['src']}]" if s["src"] else "") for s in steps]
    if hit:
        out.append(f"  AIR line {f.line}: {ll_text(ll, f.line)}  <- {f.kind}"
                   + (f"  [{src}]" if (src := place(f.line)) else ""))
    if st["cslice"] is not None:
        out += format_causal_slice(st["cslice"], len(steps))
    out += _fmt_source_context(st["src_ctx"], st["fsrc"])
    det = f.details or {}
    if det.get("other_line") and f.other_thread:
        out.append(f"partner: thread {tuple(f.other_thread[1])} of threadgroup {tuple(f.other_thread[0])} "
                   f"at AIR line {det['other_line']}: {ll_text(ll, det['other_line'])}")
    if isinstance(det.get("trust"), dict) and det["trust"]:
        out += _format_trust_lines(det["trust"])
    if not hit:
        out.append("note: the finding did not occur again when only the witness threadgroups ran "
                   "(it may depend on another threadgroup); the trace shows the thread's last instructions")
    return out + [f"note: {n}" for n in st["notes"]] + (patch_lines(ll, d, f, place) if patch else []) + [f"AIR: {ll}"]


def explain_data(rec, seq: int, *, pid: int | None = None, finding: int = 1, last: int = TRACE,
                 patch: bool = False, fingerprint: str | None = None, preview: bool = False,
                 causal_slice: bool = False) -> dict:
    from airlean.cli import tidy
    st = _collect_explain(rec, seq, pid=pid, finding=finding, last=last,
                          fingerprint=fingerprint, preview=preview, want_slice=causal_slice)
    d, ll, f = st["d"], st["ll"], st["f"]
    if f is None:
        if st["non_th"] is not None:
            _, kd = explain_non_thread(st["non_th"], rec=rec, ll=ll, d=d)
            return _base_doc(rec, seq, d.kernel, finding_obj=_finding_dict(st["non_th"]), air_path=str(ll),
                             source_context=kd.get("source_context"), kind_details=kd)
        return _base_doc(rec, seq, d.kernel, air_path=str(ll),
                         notes=[f"seq {seq} ({d.kernel}): no stage B finding with a witness thread"])
    hit, place = st["hit"], st["place"]
    steps = [{**s, "src": tidy(s["src"]) if s["src"] else None} for s in st["steps"]]
    fault = ({"line": int(f.line), "instruction": ll_text(ll, f.line), "kind": f.kind,
              "src": tidy(fsrc) if (fsrc := place(f.line)) else None} if hit else None)
    det = f.details or {}
    partner = ({"thread": [list(f.other_thread[0]), list(f.other_thread[1])],
                "line": int(det["other_line"]), "instruction": ll_text(ll, det["other_line"])}
               if det.get("other_line") and f.other_thread else None)
    all_notes = ([] if hit else ["the finding did not occur again when only the witness threadgroups ran "
                                 "(it may depend on another threadgroup); the trace shows the thread's last instructions"]) + list(st["notes"])
    adv_patch = None
    if patch:
        from airlean.report.patch import suggest
        if (p := suggest(ll, d, f)) is not None:
            adv_patch = {"summary": p.summary, "src": tidy(ps) if (ps := place(f.line)) else None,
                         "diff": list(p.diff), "verified_by_stage_b": True}
    return _base_doc(
        rec, seq, d.kernel, finding_obj=_finding_dict(f), air_path=str(ll), hit=bool(hit), steps=steps,
        fault=fault, partner=partner, notes=all_notes, advisory_patch=adv_patch, source_context=st["src_ctx"],
        **({"causal_slice": st["cslice"]} if st["cslice"] is not None else {}),
    )


def explain_non_thread_data(rec, f, *, seq: int | None = None) -> dict:
    _, kd = explain_non_thread(f, rec=rec)
    return _base_doc(rec, int(seq) if seq is not None else -1, f.kernel, finding_obj=_finding_dict(f),
                     source_context=kd.get("source_context"), kind_details=kd)


def cmd_explain(a) -> int:
    rec = Path(a.input)
    if not rec.exists():
        raise UsageError(f"no recording {rec}")
    if a.last < 1:
        raise UsageError("--last must be at least 1")
    if getattr(a, "finding", 1) < 1:
        raise UsageError("--finding must be at least 1")
    seq, pid, preview, resolved_f = a.seq, a.pid, bool(getattr(a, "preview", False)), None
    if a.fingerprint and seq is None:
        resolved_f, seq, pid = resolve_fingerprint_finding(rec, a.fingerprint, pid=pid, need_thread=False, preview=preview)
    elif not a.fingerprint and seq is None:
        raise UsageError("give --seq N or --fingerprint ID")
    want_slice = bool(getattr(a, "causal_slice", False))
    if getattr(a, "json", None):
        doc = (explain_non_thread_data(rec, resolved_f, seq=seq) if resolved_f is not None and not resolved_f.thread
               else explain_data(rec, seq, pid=pid, finding=a.finding, last=a.last, patch=a.patch,
                                 fingerprint=a.fingerprint, preview=preview, causal_slice=want_slice))
        payload = json.dumps(doc, indent=1) + "\n"
        if a.json == "-":
            getattr(a, "json_to", sys.stdout).write(payload)
        else:
            p = Path(a.json)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(payload, encoding="utf-8")
        return 0
    from airlean.cli import tidy
    lines = (explain_non_thread(resolved_f, rec=rec)[0] if resolved_f is not None and not resolved_f.thread
             else explain(rec, seq, pid=pid, finding=a.finding, last=a.last, patch=a.patch,
                          fingerprint=a.fingerprint, preview=preview, causal_slice=want_slice))
    for line in lines:
        print(tidy(line))
    return 0
