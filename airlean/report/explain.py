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
import re
import struct
from pathlib import Path

from airlean.dispatch import Dispatch
from airlean.errors import ToolError, UsageError

TRACE = 30          # instructions shown by default
TIME_LIMIT = 60.0   # seconds of the Lean finder's run
ASK_SLACK = 60.0    # seconds leaneval may take past it (setup, the answer)

_SSA_DEF_RE = re.compile(r'^\s*(%(?:[A-Za-z_$.][\w.$.-]*|\d+|"[^"]+"))\s*=\s*(.*)$')
_SSA_USE_RE = re.compile(r'(?<![\w.$])(%(?:[A-Za-z_$.][\w.$.-]*|\d+|"[^"]+"))')
_SYNC_TOKENS = ("air.wg.barrier", "air.simdgroup.barrier", "fence ", "atomicrmw ", "cmpxchg ")


def _ssa_def_uses(instr: str) -> tuple[str | None, list[str]]:
    """Return `(defined_reg_or_None, used_regs)` parsed from an AIR/LLVM IR instruction line."""
    text = (instr or "").split(";", 1)[0].strip()
    if not text:
        return None, []
    m = _SSA_DEF_RE.match(text)
    if m:
        return m.group(1), _SSA_USE_RE.findall(m.group(2))
    return None, _SSA_USE_RE.findall(text)


def _store_ptr_uses(instr: str) -> list[str]:
    """Return SSA registers referenced in the destination pointer operand of a `store` instruction."""
    text = (instr or "").split(";", 1)[0].strip()
    if not text.startswith("store "):
        return []
    depth = 0
    in_quote = False
    commas: list[int] = []
    for i, ch in enumerate(text):
        if ch == '"':
            in_quote = not in_quote
        elif not in_quote:
            if ch in "({[<":
                depth += 1
            elif ch in ")}]>":
                depth = max(0, depth - 1)
            elif ch == "," and depth == 0:
                commas.append(i)
                if len(commas) == 2:
                    break
    if not commas:
        return []
    ptr_part = text[commas[0] + 1 : commas[1] if len(commas) >= 2 else len(text)]
    return _SSA_USE_RE.findall(ptr_part)


def causal_slice(steps: list[dict], fault_instruction: str, *,
                 fault_line: int | None = None) -> list[dict]:
    """Compute a minimal backward data/sync causal slice from `steps` leading to
    `fault_instruction`.

    Walks `steps` in reverse execution order from the SSA registers referenced by
    `fault_instruction`, keeping instructions that define a needed register (`role="def"`),
    store into a needed pointer (`role="store"`), or act as threadgroup/atomic synchronization
    on the path (`role="sync"`). Returns the selected steps in original chronological order.
    """
    _, fault_uses = _ssa_def_uses(fault_instruction)
    needed: set[str] = set(fault_uses)
    picked: list[tuple[int, dict]] = []
    for idx in range(len(steps) - 1, -1, -1):
        st = steps[idx]
        instr = str(st.get("instruction") or "")
        lhs, uses = _ssa_def_uses(instr)
        role: str | None = None
        if lhs is not None and lhs in needed:
            role = "def"
            needed.discard(lhs)
            needed.update(uses)
        elif instr.lstrip().startswith("store ") and any(u in needed for u in _store_ptr_uses(instr)):
            role = "store"
            needed.update(uses)
        elif any(tok in instr for tok in _SYNC_TOKENS):
            role = "sync"
            needed.update(uses)
        if role is not None:
            picked.append((idx, {**st, "role": role}))
    picked.reverse()
    if not picked and steps:
        # Fallback when the fault references only constants/globals or has no in-window SSA defs:
        # keep the immediately preceding step so the slice is never misleadingly empty on non-empty traces.
        picked.append((len(steps) - 1, {**steps[-1], "role": "context"}))
    out = [item for _, item in picked]
    if fault_line is not None and fault_instruction:
        out.append({
            "line": int(fault_line),
            "instruction": fault_instruction,
            "value": None,
            "src": None,
            "role": "fault",
        })
    return out


def format_causal_slice(slice_steps: list[dict], total_steps: int) -> list[str]:
    """Render human-readable lines for a `causal_slice` summary."""
    non_fault = [s for s in slice_steps if s.get("role") != "fault"]
    out = [f"causal slice ({len(non_fault)} of {total_steps} trace instructions leading to the finding):"]
    for s in slice_steps:
        role = s.get("role", "def")
        val = "" if s.get("value") is None else f"  = {s['value']}"
        src = f"  [{s['src']}]" if s.get("src") else ""
        tag = "<- fault" if role == "fault" else f"[{role}]"
        out.append(f"  {tag:8s} AIR line {s['line']}: {s['instruction']}{val}{src}")
    return out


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
    from airlean.engine.runopts import SemOptions
    from airlean.lean import stageb as leanstageb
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
    from airlean.engine.pipeline import linked_ll_for_dispatch
    from airlean.errors import Unsupported
    try:
        ll, how = linked_ll_for_dispatch(d, None)
    except Unsupported as e:
        raise ToolError(f"no AIR for {d.kernel}: linked functions: {e}") from None
    if ll is None:
        raise ToolError(f"no AIR for {d.kernel}: {how}")
    return ll


def source_context(src: str | None, *, source_text: str | None = None,
                   context: int = 3) -> list[dict] | None:
    """Return `[{"line": int, "text": str, "fault": bool}, ...]` around `src` (`path:line` or
    `<source>:line` when `source_text` is provided), or None if unavailable."""
    import re
    if not src:
        return None
    m = re.fullmatch(r"(?P<path>[^:\n]+):(?P<line>\d+)", src.strip())
    if not m:
        return None
    lineno = int(m["line"])
    lines: list[str] | None = None
    if source_text:
        lines = source_text.splitlines()
    else:
        from airlean.engine import sandbox
        if sandbox.untrusted():
            return None
        p = Path(m["path"]).expanduser()
        if p.is_file():
            try:
                lines = p.read_text(encoding="utf-8", errors="replace").splitlines()
            except OSError:
                lines = None
    if not lines or not 1 <= lineno <= len(lines):
        return None
    lo = max(1, lineno - context)
    hi = min(len(lines), lineno + context)
    return [{"line": i, "text": lines[i - 1], "fault": i == lineno} for i in range(lo, hi + 1)]


def _fmt_source_context(ctx: list[dict] | None, src: str | None) -> list[str]:
    if not ctx:
        return []
    out = [f"source context ({src}):" if src else "source context:"]
    for row in ctx:
        mark = ">" if row["fault"] else " "
        out.append(f"  {mark} {row['line']:4d} | {row['text']}")
    return out


def _fmt_trust_assumptions(trust: dict) -> str:
    assumptions = [str(a) for a in (trust.get("assumptions") or []) if a]
    raw_states = trust.get("assumption_states")
    if isinstance(raw_states, list) and raw_states:
        state_map: dict[str, str] = {}
        ordered = list(assumptions)
        for item in raw_states:
            if isinstance(item, dict) and item.get("id"):
                aid = str(item["id"])
                trig = item.get("triggered")
                state_map[aid] = "triggered" if trig is True else ("not triggered" if trig is False else "unknown")
                if aid not in ordered:
                    ordered.append(aid)
        parts = [f"{aid} ({state_map[aid]})" if aid in state_map else aid for aid in ordered]
        return ", ".join(parts) if parts else "none"
    return ", ".join(assumptions) if assumptions else "none"


def _format_trust_lines(trust: dict) -> list[str]:
    decider = str(trust.get("decider") or "")
    theorems = [str(t) for t in (trust.get("theorems") or []) if t]
    has_assumptions = "assumptions" in trust or bool(trust.get("assumption_states"))
    if not (decider or theorems or has_assumptions):
        return []
    lines = ["trust:"]
    if decider:
        lines.append(f"  decider: {decider}")
    if theorems:
        lines.append(f"  theorems: {', '.join(theorems)}")
    lines.append(f"  assumptions: {_fmt_trust_assumptions(trust)}")
    return lines


def explain_non_thread(f, *, rec=None, ll=None, d: Dispatch | None = None) -> tuple[list[str], dict]:
    """Structured explanation (text lines, JSON details) for findings without a witness thread:
    inter-dispatch hazards, Metal API findings, fuzz/numeric findings, and static lint."""
    from airlean.cli import format_finding
    from airlean.engine.findings import ADVICE
    det = f.details or {}
    out = [format_finding(f)]
    kind_details: dict = {"category": "other", "facts": []}

    def add(label: str, val: str) -> None:
        out.append(f"  {label}: {val}")
        kind_details["facts"].append({"label": label, "value": val})

    if f.kind == "dispatch-race":
        kind_details["category"] = "hazard"
        add("operation A", f"{det.get('op_a', 'dispatch')} {det.get('kernel_a', '?')} (seq {det.get('seq_a')})")
        add("operation B", f"{det.get('op_b', 'dispatch')} {det.get('kernel_b', f.kernel)} (seq {det.get('seq_b')})")
        if det.get("relation"):
            add("ordering", f"unordered ({det['relation']})")
        if det.get("buffer") or f.address:
            add("buffer", str(f.address or det.get("buffer")))
        if det.get("conflict") or det.get("directions"):
            add("conflict", str(det.get("conflict") or "/".join(det.get("directions") or ())))
    elif f.kind == "host-race":
        kind_details["category"] = "hazard"
        add("GPU operation", f"{det.get('gpu', 'access')} in {f.kernel} (cb {det.get('cb')}, seq {det.get('seq')})")
        add("host access", f"{det.get('cpu', 'access')} on thread {det.get('tid')} while cb status={det.get('status')}")
        if det.get("buffer") or f.address:
            add("buffer", str(f.address or det.get("buffer")))
    elif f.kind in ("unwritten-read", "launch-limit", "gpu-error"):
        kind_details["category"] = "hazard"
        for key in ("buffer", "cb", "seq", "what", "static", "dynamic", "rule"):
            if det.get(key) is not None:
                add(key, str(det[key]))
    elif f.kind in ("use-after-free", "api-concurrent-use", "api-validation") or str(det.get("source", "")).startswith("api"):
        kind_details["category"] = "api"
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
    elif f.kind in ("wrong-result", "fuzz-mismatch", "nan-origin", "precision-loss") or str(det.get("source", "")).startswith(("fuzz", "nan")):
        kind_details["category"] = "fuzz" if "fuzz" in str(det.get("source", "")) or f.kind in ("wrong-result", "fuzz-mismatch") else "numeric"
        for key in ("op", "dtype", "shape", "gpu_value", "cpu_value", "ulp", "bound", "origin_kernel", "origin_seq", "birth_line"):
            if det.get(key) is not None:
                add(key, str(det[key]))
        lineage = det.get("lineage") or det.get("births")
        if isinstance(lineage, list) and lineage:
            for i, step in enumerate(lineage[:10], 1):
                add(f"lineage[{i}]", str(step))
    else:
        for key in ("rule", "cas_line", "buffer", "cb", "seq"):
            if det.get(key) is not None:
                add(key, str(det[key]))

    trust = det.get("trust")
    if isinstance(trust, dict) and trust:
        kind_details["trust"] = trust
        decider = str(trust.get("decider") or "")
        theorems = [str(t) for t in (trust.get("theorems") or []) if t]
        if decider:
            add("trust decider", decider)
        if theorems:
            add("trust theorems", ", ".join(theorems))
        if "assumptions" in trust or trust.get("assumption_states"):
            add("trust assumptions", _fmt_trust_assumptions(trust))

    src_text = d.source if d is not None and isinstance(d.source, str) else None
    src_ctx = source_context(f.src, source_text=src_text)
    if src_ctx:
        out += _fmt_source_context(src_ctx, f.src)
        kind_details["source_context"] = src_ctx
    if ll is not None and f.line:
        out.append(f"  AIR line {f.line}: {ll_text(ll, f.line)}  <- {f.kind}")
    if adv := ADVICE.get(f.kind):
        out.append(f"what to do: {adv}")
        kind_details["advice"] = adv
    if ll is not None:
        out.append(f"AIR: {ll}")
    return out, kind_details


def resolve_fingerprint(rec, fp: str, *, pid: int | None = None, need_thread: bool = False,
                        allow_gpu: bool = False) -> tuple[int, int | None]:
    """Resolve finding fingerprint (or unique hex prefix) `fp` in recording `rec` to `(seq, pid)`."""
    f, seq, f_pid = resolve_fingerprint_finding(
        rec, fp, pid=pid, need_thread=need_thread, allow_gpu=allow_gpu
    )
    if seq is None:
        raise UsageError(f"finding {fp} ({f.kind}) has no dispatch sequence number")
    return seq, f_pid


def resolve_fingerprint_finding(rec, fp: str, *, pid: int | None = None, need_thread: bool = False,
                                allow_gpu: bool = False, preview: bool = False) -> tuple:
    """Resolve finding fingerprint (or unique hex prefix) `fp` in recording `rec` to `(Finding, seq_or_None, pid)`."""
    import re

    from airlean import analyze
    from airlean.record.reader import read_without_snapshots
    from airlean.report.output import finding_fingerprint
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
            det = f.details or {}
            if f.witness is not None:
                f_pid, _, f_seq = f.witness
            elif det.get("seq") is not None:
                f_pid, f_seq = det.get("pid"), det["seq"]
            elif det.get("seq_b") is not None:
                f_pid, f_seq = det.get("pid"), det["seq_b"]
            else:
                f_pid, f_seq = det.get("pid"), None
            if pid is not None and f_pid is not None and f_pid != pid:
                continue
            out.setdefault(f_fp, (f, f_seq, f_pid))
        return out

    workers = 1 if len(ds) <= 4 else 4
    res = analyze.run_pipeline(ds, str(rec), analyze.Options(gpu=False, sem=True, hazard=not need_thread,
                                                             cache=True, workers=workers, canaries=False,
                                                             preview=preview))
    hits = _matches(res.findings)
    if not hits and allow_gpu:
        res = analyze.run_pipeline(ds, str(rec), analyze.Options(gpu=True, sem=False, hazard=False,
                                                                 cache=True, workers=1, canaries=False,
                                                                 preview=preview))
        hits = _matches(res.findings)
    if not hits:
        raise UsageError(f"no finding matching fingerprint {want} in {rec}")
    if len(hits) > 1:
        raise UsageError(f"fingerprint prefix {want} matches {len(hits)} findings: "
                         f"{', '.join(sorted(hits))}")
    return next(iter(hits.values()))


def _finalize_explain(rep, d: Dispatch, rec, *, preview: bool = False, seal_log=None) -> None:
    """Apply Lean witness replay, tier caps (Apple code, untested hardware, preview, guards),
    and verdict seal verification so `explain` matches `analyze` and never reports an unsealed
    or SUSPECT finding as DEFINITE."""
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
        stats: Counter = Counter()
        tool_failures: list[str] = []
        with launches_file(rec, [d], {d.key()}) as path:
            lean_replay(fs, certificates(fs, [d], [d], [rep], path, keep=replayed), stats, tool_failures)
    why = apple_origin(d)
    if why:
        cap_apple(rep.findings, {d.key(): why})
    _cap_untested_builds(rep.findings, _run_builds(rec, gpu=False))
    gate_preview(rep.findings, preview=preview)
    rep.findings = guard_tiers(rep.findings)
    if seal_log is not None:
        seal.verify_seals(rep.findings, seal_log)


def _select_finding(items: list, *, seq: int, finding: int, fingerprint: str | None,
                    label: str, finding_fingerprint) -> object:
    if fingerprint:
        want = fingerprint.strip().lower()
        hits = [x for x in items if finding_fingerprint(x).startswith(want)]
        if not hits:
            raise UsageError(f"--fingerprint {fingerprint}: no matching {label} in seq {seq}")
        if len({finding_fingerprint(x) for x in hits}) > 1:
            fps = ", ".join(sorted({finding_fingerprint(x) for x in hits}))
            raise UsageError(f"--fingerprint {fingerprint} matches multiple findings in seq {seq}: {fps}")
        return hits[0]
    if not 1 <= finding <= len(items):
        raise UsageError(f"--finding {finding}: seq {seq} has {len(items)} {label}s")
    return items[finding - 1]


def explain(rec, seq: int, *, pid: int | None = None, finding: int = 1, last: int = TRACE,
            patch: bool = False, fingerprint: str | None = None, preview: bool = False,
            causal_slice: bool = False) -> list:
    """The text of `airlean explain`: finding number `finding` (1-based, among the dispatch's
    stage B findings that name a witness thread) — or the one matching `fingerprint` — and its
    witness thread's last `last` instructions; with `patch`, an advisory AIR patch for it
    (airlean/report/patch.py)."""
    from airlean.analyze import anchor
    from airlean.cli import format_finding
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
    fs = [f for f in rep.findings if f.thread]
    if not fs:
        if rep.findings:
            anchor(rep.findings, lambda _: rep.ll)
            non_th = _select_finding(
                rep.findings, seq=seq, finding=finding, fingerprint=fingerprint,
                label="stage B finding", finding_fingerprint=finding_fingerprint,
            )
            lines_nt, _ = explain_non_thread(non_th, rec=rec, ll=Path(rep.ll), d=d)
            return lines_nt
        return [f"seq {seq} ({d.kernel}): no stage B finding with a witness thread"]
    anchor(fs, lambda _: rep.ll)
    f = _select_finding(
        fs, seq=seq, finding=finding, fingerprint=fingerprint,
        label="finding with a witness thread", finding_fingerprint=finding_fingerprint,
    )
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
    if causal_slice:
        trace_dicts = [
            {
                "line": int(line),
                "instruction": ll_text(ll, line),
                "value": None if v is None else fmt_value(v),
                "src": place(line),
            }
            for line, v in trace
        ]
        cslice = globals()["causal_slice"](
            trace_dicts,
            ll_text(ll, f.line),
            fault_line=int(f.line) if hit else None,
        )
        out += format_causal_slice(cslice, len(trace_dicts))
    fsrc = place(f.line) or f.src
    src_ctx = source_context(fsrc, source_text=d.source if isinstance(d.source, str) else None)
    if src_ctx:
        out += _fmt_source_context(src_ctx, fsrc)
    det = f.details or {}
    if det.get("other_line") and f.other_thread:
        out.append(f"partner: thread {tuple(f.other_thread[1])} of threadgroup "
                   f"{tuple(f.other_thread[0])} at AIR line {det['other_line']}: "
                   f"{ll_text(ll, det['other_line'])}")
    if isinstance(det.get("trust"), dict) and det["trust"]:
        out += _format_trust_lines(det["trust"])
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
    from airlean.report.patch import suggest
    p = suggest(ll, d, f)
    if p is None:
        return ["advisory patch: none (tried: a barrier for a race inside one threadgroup, a bounds "
                "guard for an out-of-bounds access to a buffer argument, relaxed alignment for a "
                "misaligned access, and zero-initialisation for an uninitialised read)"]
    src = place(f.line)
    return ["advisory patch (advice only: the finding and the exit status stay as they are):",
            f"  {p.summary}" + (f"  [{src}]" if src else ""),
            *(f"    {x}" for x in p.diff),
            "  checked again on stage B's engine (the Lean finder) with the same launch: the finding "
            "is gone and nothing new is reported"]


def explain_data(rec, seq: int, *, pid: int | None = None, finding: int = 1,
                 last: int = TRACE, patch: bool = False, fingerprint: str | None = None,
                 preview: bool = False, causal_slice: bool = False) -> dict:
    """Structured explanation document (docs/schema/explain-v1.json) for one stage B finding."""
    from airlean import __version__
    from airlean.analyze import anchor
    from airlean.cli import tidy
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
    fs = [f for f in rep.findings if f.thread]
    if not fs:
        if rep.findings:
            anchor(rep.findings, lambda _: rep.ll)
            non_th = _select_finding(
                rep.findings, seq=seq, finding=finding, fingerprint=fingerprint,
                label="stage B finding", finding_fingerprint=finding_fingerprint,
            )
            _, kd = explain_non_thread(non_th, rec=rec, ll=Path(rep.ll), d=d)
            nt_trust = (non_th.details or {}).get("trust")
            return {
                "schema": "airlean-explain",
                "schema_version": 1,
                "airlean_version": __version__,
                "recording": tidy(str(rec)),
                "seq": int(seq),
                "kernel": d.kernel,
                "finding": {
                    "fingerprint": finding_fingerprint(non_th),
                    "kind": non_th.kind,
                    "tier": non_th.tier,
                    "line": int(non_th.line),
                    "src": tidy(non_th.src) if non_th.src else "",
                    "message": tidy(non_th.message),
                    "thread": None,
                    "other_thread": None,
                    **({"trust": nt_trust} if isinstance(nt_trust, dict) and nt_trust else {}),
                },
                "hit": False,
                "steps": [],
                "fault": None,
                "partner": None,
                "notes": [],
                "advisory_patch": None,
                "air_path": tidy(str(rep.ll)),
                "source_context": kd.get("source_context"),
                "kind_details": kd,
            }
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
    f = _select_finding(
        fs, seq=seq, finding=finding, fingerprint=fingerprint,
        label="finding with a witness thread", finding_fingerprint=finding_fingerprint,
    )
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
        from airlean.report.patch import suggest
        p = suggest(ll, d, f)
        if p is not None:
            psrc = place(f.line)
            adv_patch = {
                "summary": p.summary,
                "src": tidy(psrc) if psrc else None,
                "diff": list(p.diff),
                "verified_by_stage_b": True,
            }
    src_ctx = source_context(place(f.line) or f.src, source_text=d.source if isinstance(d.source, str) else None)
    doc = {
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
            **({"trust": det["trust"]} if isinstance(det.get("trust"), dict) and det["trust"] else {}),
        },
        "hit": bool(hit),
        "steps": steps,
        "fault": fault,
        "partner": partner,
        "notes": all_notes,
        "advisory_patch": adv_patch,
        "air_path": tidy(str(ll)),
        "source_context": src_ctx,
    }
    if causal_slice:
        doc["causal_slice"] = globals()["causal_slice"](
            steps,
            ll_text(ll, f.line),
            fault_line=int(f.line) if hit else None,
        )
    return doc


def explain_non_thread_data(rec, f, *, seq: int | None = None) -> dict:
    """Schema-v1 explain JSON document for a non-thread finding (hazard, API, fuzz, etc.)."""
    from airlean import __version__
    from airlean.cli import tidy
    from airlean.report.output import finding_fingerprint
    _, kd = explain_non_thread(f, rec=rec)
    f_trust = (f.details or {}).get("trust")
    return {
        "schema": "airlean-explain",
        "schema_version": 1,
        "airlean_version": __version__,
        "recording": tidy(str(rec)),
        "seq": int(seq) if seq is not None else -1,
        "kernel": f.kernel,
        "finding": {
            "fingerprint": finding_fingerprint(f),
            "kind": f.kind,
            "tier": f.tier,
            "line": int(f.line),
            "src": tidy(f.src) if f.src else "",
            "message": tidy(f.message),
            "thread": None,
            "other_thread": None,
            **({"trust": f_trust} if isinstance(f_trust, dict) and f_trust else {}),
        },
        "hit": False,
        "steps": [],
        "fault": None,
        "partner": None,
        "notes": [],
        "advisory_patch": None,
        "air_path": "",
        "source_context": kd.get("source_context"),
        "kind_details": kd,
    }


def cmd_explain(a) -> int:
    import json
    import sys

    rec = Path(a.input)
    if not rec.exists():
        raise UsageError(f"no recording {rec}")
    if a.last < 1:
        raise UsageError("--last must be at least 1")
    if getattr(a, "finding", 1) < 1:
        raise UsageError("--finding must be at least 1")
    seq, pid = a.seq, a.pid
    preview = bool(getattr(a, "preview", False))
    resolved_f = None
    if a.fingerprint:
        if seq is None:
            resolved_f, seq, pid = resolve_fingerprint_finding(rec, a.fingerprint, pid=pid,
                                                               need_thread=False, preview=preview)
    elif seq is None:
        raise UsageError("give --seq N or --fingerprint ID")
    if resolved_f is not None and not resolved_f.thread:
        if getattr(a, "json", None):
            doc = explain_non_thread_data(rec, resolved_f, seq=seq)
            payload = json.dumps(doc, indent=1) + "\n"
            if a.json == "-":
                out = getattr(a, "json_to", sys.stdout)
                out.write(payload)
            else:
                p = Path(a.json)
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(payload, encoding="utf-8")
            return 0
        from airlean.cli import tidy
        lines_nt, _ = explain_non_thread(resolved_f, rec=rec)
        for line in lines_nt:
            print(tidy(line))
        return 0
    want_slice = bool(getattr(a, "causal_slice", False))
    if getattr(a, "json", None):
        doc = explain_data(rec, seq, pid=pid, finding=a.finding, last=a.last, patch=a.patch,
                           fingerprint=a.fingerprint, preview=preview, causal_slice=want_slice)
        payload = json.dumps(doc, indent=1) + "\n"
        if a.json == "-":
            out = getattr(a, "json_to", sys.stdout)
            out.write(payload)
        else:
            p = Path(a.json)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(payload, encoding="utf-8")
        return 0
    from airlean.cli import tidy
    for line in explain(rec, seq, pid=pid, finding=a.finding, last=a.last, patch=a.patch,
                        fingerprint=a.fingerprint, preview=preview, causal_slice=want_slice):
        print(tidy(line))
    return 0
