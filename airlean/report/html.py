"""Self-contained Markdown and single-file HTML reports from a saved findings document
(`airlean report FINDINGS.json --format html:report.html --format markdown:report.md`).

Zero external assets (no external CSS, JS, fonts, or images): works offline.
"""
from __future__ import annotations

import html
import os
import re
from pathlib import Path
from typing import Any

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT
from airlean.engine.findings import ADVICE
from airlean.engine.pipeline import APPLE_CODE
from airlean.lean.covcheck import TENSOR_OPS
from airlean.report.output import _fp, _suppressed, _where, groups

_SRC_LINE = re.compile(r"^(?P<path>[^:\n]+):(?P<line>\d+)$")

#: One-line remediation hints per `not_analysed` category (lean/AIRLean/Coverage/Rules.lean;
#: docs/usage.md#troubleshooting). Shared by `airlean/cli/` and `airlean/report/html.py`.
COVERAGE_HINTS: dict[str, str] = {
    APPLE_CODE: "check --live-validation checks it in a second run, --apple-air evaluates it (findings stay SUSPECT)",
    TENSOR_OPS: "outside the evaluator's preview models; GPU validation does not check tensor ops; airlean dev fuzz covers them",
    "buffer too large": "exceeds the evaluator's buffer size cap; GPU validation still checks the replay",
    "unsupported construct": "see not_analysed in --json for the construct per kernel",
    "no AIR": "install Xcode and run xcodebuild -downloadComponent MetalToolchain, or run airlean doctor",
    "interpreter error": "see not_analysed in --json for the error per kernel (--debug prints the traceback)",
    "interpreter off (--no-sem)": "drop --no-sem to run the Lean evaluator",
    "interrupted": "run airlean analyze on the kept recording to finish",
    "budget": "increase or remove --budget to analyse the remaining launches",
    "filtered": "drop --kernel, --skip-kernel, --max-per-kernel or marks to analyse all launches",
    "code unchanged since the baseline": "drop --changed-since to analyse unchanged kernels too",
}


def _source_excerpt(
    src: str,
    cwd: str,
    context: int = 3,
    *,
    source_root: str | Path | None = None,
) -> list[tuple[int, str, bool]] | None:
    """Return `[(lineno, text, is_fault_line), ...]` around `src` (`path:line`) if readable
    and contained within `source_root` (or `cwd` when `source_root` is None). Disabled when
    `sandbox.untrusted()` is active so untrusted findings JSON cannot read arbitrary files."""
    from airlean.engine import sandbox
    if sandbox.untrusted():
        return None
    m = _SRC_LINE.fullmatch((src or "").strip())
    if not m:
        return None
    raw_path = os.path.expanduser(m["path"])
    base = Path(os.path.expanduser(cwd or ".")).resolve()
    root = Path(os.path.expanduser(str(source_root))).resolve() if source_root is not None else base
    p = Path(raw_path)
    if not p.is_absolute():
        p = base / p
    try:
        rp = p.resolve()
        rp.relative_to(root)
    except (OSError, ValueError):
        return None
    if not rp.is_file():
        return None
    try:
        lines = rp.read_text(encoding="utf-8", errors="replace").splitlines()
    except OSError:
        return None
    lineno = int(m["line"])
    if not 1 <= lineno <= len(lines):
        return None
    lo = max(1, lineno - context)
    hi = min(len(lines), lineno + context)
    return [(i, lines[i - 1], i == lineno) for i in range(lo, hi + 1)]


def _air_excerpt(f: dict[str, Any]) -> str:
    det = f.get("details") or {}
    anchor = det.get("air_anchor") or ""
    line = int(f.get("line") or 0)
    if anchor and line:
        return f"AIR line {line}: {anchor}"
    if anchor:
        return anchor
    if line:
        return f"AIR line {line}"
    return ""


def _counts(gs: list[list[dict[str, Any]]]) -> tuple[dict[str, int], int]:
    cnt = {t: sum(1 for g in gs if g[0]["tier"] == t and not _suppressed(g[0])) for t in (CONFIRMED, DEFINITE, SUSPECT)}
    sup = sum(1 for g in gs if _suppressed(g[0]))
    return cnt, sup


def _fmt_thread(t: Any) -> str:
    if isinstance(t, (list, tuple)) and len(t) == 2:
        return f"thread {tuple(t[1])} of threadgroup {tuple(t[0])}"
    return str(t)


def _fmt_sampled(xs: Any) -> str:
    if not isinstance(xs, list) or not xs:
        return "0"
    ex = []
    for item in xs[:3]:
        if isinstance(item, (list, tuple)) and len(item) >= 5:
            ex.append(f"{str(item[0])[:40]} {item[3]} of {item[4]}")
        elif isinstance(item, dict):
            ex.append(f"{str(item.get('kernel', '?'))[:40]} {item.get('run', '?')} of {item.get('total', '?')}")
        else:
            ex.append(str(item)[:40])
    more = ", ..." if len(xs) > 3 else ""
    return f"{len(xs)} ({', '.join(ex)}{more})" if ex else str(len(xs))


def _md_cell(val: Any) -> str:
    """Escape text for a single-line Markdown table cell."""
    return str(val).replace("\r", " ").replace("\n", " ").replace("|", "\\|")


def _anchor_ids(gs: list[list[dict[str, Any]]]) -> list[str]:
    """Stable unique DOM/Markdown anchor ids (`finding-<fp>`) for each finding group."""
    seen: dict[str, int] = {}
    ids: list[str] = []
    for g in gs:
        raw_fp = re.sub(r"[^A-Za-z0-9_-]", "-", str(_fp(g[0]))) or "x"
        base = f"finding-{raw_fp}"
        n = seen.get(base, 0) + 1
        seen[base] = n
        ids.append(base if n == 1 else f"{base}-{n}")
    return ids


def _coverage_rows(c: dict[str, Any]) -> list[tuple[str, str, str]]:
    """Return `(metric, value, hint)` rows covering every recorded coverage category."""
    rows: list[tuple[str, str, str]] = [
        ("Launches recorded", str(c.get("launches", 0)), ""),
        ("Every threadgroup analysed with exact inputs", str(c.get("full", 0)), ""),
    ]
    if c.get("sampled"):
        rows.append(("Part of the threadgroups", _fmt_sampled(c["sampled"]),
                     "--symbolic attempts all-threads checking (may be incomplete on budgets/unsupported constructs)"))
    if c.get("time_limited"):
        rows.append(("Cut by time or step limit", _fmt_sampled(c["time_limited"]),
                     "--sem-time-limit S raises the limit; "
                     "--symbolic attempts all-threads checking (may be incomplete on budgets/unsupported constructs)"))
    gen = int(c.get("generated_inputs", 0) or 0)
    rows.append(("Generated inputs", str(gen),
                 "raise AIRLEAN_RECORD_MAX_BYTES or drop --no-snapshot for exact inputs" if gen else ""))
    rep = int(c.get("represented", 0) or 0)
    rows.append(("Represented", str(rep), "MTLREC_DEDUPE_N=0 snapshots every launch" if rep else ""))
    if c.get("from_cache"):
        rows.append(("Served from result cache", str(c["from_cache"]), "--no-cache analyses again"))
    if c.get("apple_replayed"):
        rows.append(("Apple code, GPU replay only", str(c["apple_replayed"]),
                     "validation and sentinel guards"))
    if c.get("inter_dispatch"):
        rows.append(("Inter-dispatch", str(c["inter_dispatch"]), ""))
    if c.get("gpu_validation"):
        rows.append(("GPU validation", str(c["gpu_validation"]), ""))
    if c.get("replay_failed"):
        rf = c["replay_failed"]
        val = ", ".join(f"{k}: {v}" for k, v in sorted(rf.items())) if isinstance(rf, dict) else str(rf)
        rows.append(("GPU replay failed", val, ""))
    if c.get("crashed"):
        rows.append((
            "Recorded process crashed",
            "yes",
            "only completed command buffers are trusted; completeness is not claimed",
        ))
    lcc = c.get("lean_cannot_check")
    if isinstance(lcc, dict):
        lcc_items = [(k, v) for k, v in sorted(lcc.items()) if v]
        if lcc_items:
            rows.append((
                "Lean replay could not check",
                ", ".join(f"{k}: {v}" for k, v in lcc_items),
                "findings stayed SUSPECT; see notes or raise replay limits",
            ))
    elif isinstance(lcc, int) and not isinstance(lcc, bool) and lcc > 0:
        rows.append((
            "Lean replay could not check",
            str(lcc),
            "findings stayed SUSPECT; see notes or raise replay limits",
        ))
    elif lcc and not isinstance(lcc, bool):
        rows.append((
            "Lean replay could not check",
            str(lcc),
            "findings stayed SUSPECT; see notes or raise replay limits",
        ))
    return rows


def _trust_parts(trust: Any) -> tuple[str, list[str], list[tuple[str, str | None]]] | None:
    """Extract `(decider, theorems, [(assumption_id, state_label_or_None), ...])` from `details.trust`."""
    if not isinstance(trust, dict) or not trust:
        return None
    decider = str(trust.get("decider") or "")
    theorems = [str(t) for t in (trust.get("theorems") or []) if t]
    raw_assumptions = [str(a) for a in (trust.get("assumptions") or []) if a]
    raw_states = trust.get("assumption_states")
    assumptions: list[tuple[str, str | None]] = []
    if isinstance(raw_states, list) and raw_states:
        state_map: dict[str, str] = {}
        ordered = list(raw_assumptions)
        for item in raw_states:
            if isinstance(item, dict) and item.get("id"):
                aid = str(item["id"])
                trig = item.get("triggered")
                state_map[aid] = "triggered" if trig is True else ("not triggered" if trig is False else "unknown")
                if aid not in ordered:
                    ordered.append(aid)
        for aid in ordered:
            assumptions.append((aid, state_map.get(aid)))
    else:
        assumptions = [(aid, None) for aid in raw_assumptions]
    if not (decider or theorems or assumptions or "assumptions" in trust):
        return None
    return decider, theorems, assumptions


def _hw_profile_label(doc: dict[str, Any]) -> tuple[str | None, bool]:
    """Return `(hardware_profile_label, is_untested_hardware)` from document/environment fields."""
    env = doc.get("environment") or {}
    hp = env.get("hardware_profile")
    label: str | None = None
    untested = bool(doc.get("untested_hardware") or env.get("untested_hardware"))
    if isinstance(hp, dict):
        pid = str(hp.get("id") or hp.get("name") or "")
        status = hp.get("status")
        if hp.get("tested") is False:
            untested = True
        if pid and status:
            label = f"{pid} ({status})"
        elif pid:
            label = pid
    elif isinstance(hp, str) and hp.strip():
        label = hp.strip()
    return label, untested


def _not_analysed_rows(c: dict[str, Any]) -> list[tuple[str, int, str]]:
    """Return `(reason, count, hint)` rows for `coverage.not_analysed`."""
    na = c.get("not_analysed") or {}
    if not isinstance(na, dict):
        return []
    apple_nr = c.get("apple_not_replayed") or {}
    apple_why = (
        ", ".join(f"{k} {n}" for k, v in sorted(apple_nr.items()) for n in (v,))
        if isinstance(apple_nr, dict) and apple_nr else ""
    )
    out: list[tuple[str, int, str]] = []
    for reason, count in sorted(na.items()):
        hint = COVERAGE_HINTS.get(reason, "")
        if reason == APPLE_CODE and apple_why:
            hint = f"not replayed: {apple_why}" + (f"; {hint}" if hint else "")
        out.append((str(reason), int(count), hint))
    return out


def _non_tiered(doc: dict[str, Any], diagnostics: list[dict[str, Any]] | None,
                perf: dict[str, Any] | None) -> tuple[list[dict[str, Any]], dict[str, Any] | None]:
    nt = doc.get("non_tiered") if isinstance(doc.get("non_tiered"), dict) else {}
    diags = list(diagnostics) if diagnostics is not None else list(nt.get("diagnostics") or [])
    pf = perf if perf is not None else (nt.get("perf") if isinstance(nt.get("perf"), dict) else None)
    return diags, pf


def markdown_report(
    doc: dict[str, Any],
    *,
    diagnostics: list[dict[str, Any]] | None = None,
    perf: dict[str, Any] | None = None,
    source_root: str | Path | None = None,
) -> str:
    """Render a standalone Markdown report from a schema-v1 `airlean-findings` document."""
    gs = groups(doc)
    anchors = _anchor_ids(gs)
    cnt, sup = _counts(gs)
    c = doc.get("coverage") or {}
    env = doc.get("environment") or {}
    cwd = doc.get("cwd") or (str(source_root) if source_root is not None else ".")

    lines = [
        f"# AIRLean Report (v{doc.get('airlean_version', '?')})",
        "",
        f"- **Exit code**: `{doc.get('exit_code', 0)}`",
        f"- **Findings**: {cnt[CONFIRMED]} CONFIRMED, {cnt[DEFINITE]} DEFINITE, {cnt[SUSPECT]} SUSPECT ({sup} suppressed)",
        f"- **Coverage**: every threadgroup analysed with exact inputs in {c.get('full', 0)} of {c.get('launches', 0)} launches",
    ]
    if env.get("gpu") or env.get("macos"):
        lines.append(
            f"- **Environment**: {env.get('gpu') or 'unknown GPU'}, macOS {env.get('macos') or '?'} "
            f"({env.get('macos_build') or '?'}), Python {env.get('python') or '?'}"
        )
    hw_label, doc_untested = _hw_profile_label(doc)
    if hw_label:
        lines.append(f"- **Hardware profile**: `{hw_label}`")
    if doc_untested:
        lines.append(
            "- **Untested hardware**: This GPU/macOS build is outside validated hardware profiles; "
            "findings relying on hardware-measured rules are capped at SUSPECT."
        )
    if doc.get("notes"):
        lines += ["", "## Notes", ""] + [f"- {n}" for n in doc["notes"]]

    if gs:
        lines += ["", "## Summary", "", "| Tier | Finding | Location | Fingerprint | Count |", "|---|---|---|---|---:|"]
        for g, anchor in zip(gs, anchors):
            f = g[0]
            tier = f["tier"].upper() + (" (suppressed)" if _suppressed(f) else "")
            where = _where(f)
            fp = _fp(f)
            link = f"[`{_md_cell(f['kind'])}` in `{_md_cell(f['kernel'])}`](#{anchor})"
            lines.append(f"| {_md_cell(tier)} | {link} | {_md_cell(where)} | `{_md_cell(fp)}` | {len(g)} |")

    lines += ["", "## Findings", ""]
    if not gs:
        lines.append("No findings.")
    for g, anchor in zip(gs, anchors):
        f = g[0]
        tier = f["tier"].upper()
        sup_reason = _suppressed(f)
        det = f.get("details") or {}
        flags: list[str] = []
        if det.get("preview"):
            flags.append("PREVIEW")
        if det.get("untested_hardware"):
            flags.append("UNTESTED HARDWARE")
        badge = f"{tier} (suppressed: {sup_reason})" if sup_reason else tier
        if flags:
            badge += " [" + ", ".join(flags) + "]"
        where = _where(f)
        fp = _fp(f)
        cwe = f.get("cwe")
        lines.append(f'<a id="{_e(anchor)}"></a>')
        lines.append(f"### [{badge}] `{f['kind']}` in `{f['kernel']}`")
        lines.append("")
        meta = [f"fingerprint `{fp}`"]
        if where:
            meta.append(f"at `{where}`")
        if cwe:
            meta.append(cwe)
        if det.get("preview"):
            pt = det.get("preview_tier")
            meta.append(f"preview checker (was {str(pt).upper()})" if pt else "preview checker")
        if det.get("untested_hardware"):
            ut = det.get("untested_tier")
            meta.append(f"untested hardware (was {str(ut).upper()})" if ut else "untested hardware")
        if len(g) > 1:
            meta.append(f"{len(g)} grouped findings")
        lines.append(" | ".join(meta))
        lines.append("")
        lines.append(f.get("message", ""))
        if f.get("thread"):
            who = _fmt_thread(f["thread"])
            if f.get("other_thread"):
                who += f" and {_fmt_thread(f['other_thread'])}"
            lines.append(f"- Witness: `{who}`")
        if f.get("address"):
            lines.append(f"- Address: `{f['address']}`")
        py = det.get("python")
        if isinstance(py, dict) and py.get("at"):
            lines.append(f"- Python call site: `{py['at']}`")
        tp = _trust_parts(det.get("trust"))
        if tp is not None:
            decider, theorems, assumptions = tp
            t_bits: list[str] = []
            if decider:
                t_bits.append(f"decider `{decider}`")
            if theorems:
                t_bits.append("theorems " + ", ".join(f"`{t}`" for t in theorems))
            if assumptions:
                a_s = ", ".join(f"`{aid}` ({st})" if st else f"`{aid}`" for aid, st in assumptions)
                t_bits.append(f"assumptions {a_s}")
            else:
                t_bits.append("assumptions none")
            lines.append("- Trust: " + "; ".join(t_bits))
        src_ex = _source_excerpt(f.get("src") or "", cwd, source_root=source_root)
        if src_ex:
            lines += ["", "```metal"]
            for no, text, fault in src_ex:
                mark = ">" if fault else " "
                lines.append(f"{mark} {no:4d} | {text}")
            lines.append("```")
        air_ex = _air_excerpt(f)
        if air_ex:
            lines += ["", "```llvm", air_ex, "```"]
        adv = ADVICE.get(f["kind"])
        if adv:
            prefix = "Suspect (not confirmed — verify before changing code): " if f.get("tier") == "suspect" else ""
            lines += ["", f"**What to do:** {prefix}{adv}"]
        if len(g) > 1:
            siblings = g[1:]
            lines += [
                "",
                "<details>",
                f"<summary>{len(siblings)} other grouped finding{'s' if len(siblings) != 1 else ''}</summary>",
                "",
            ]
            for s in siblings:
                sw = _where(s)
                sfp = _fp(s)
                loc_s = f" at `{sw}`" if sw else ""
                lines.append(f"- `{s['kernel']}`{loc_s} (`{sfp}`): {s.get('message', '')}")
            lines += ["", "</details>"]
        lines.append("")

    lines += [
        "## Coverage",
        "",
        "| Metric | Value | Hint |",
        "|---|---|---|",
    ]
    for label, val, hint in _coverage_rows(c):
        lines.append(f"| {_md_cell(label)} | {_md_cell(val)} | {_md_cell(hint)} |")
    na_rows = _not_analysed_rows(c)
    if na_rows:
        lines += ["", "### Not analysed", "", "| Reason | Launches | What to do |", "|---|---:|---|"]
        for reason, count, hint in na_rows:
            lines.append(f"| `{_md_cell(reason)}` | {count} | {_md_cell(hint)} |")
    if c.get("recording"):
        lines += ["", "### Recording gaps", ""]
        for gap in c["recording"]:
            lines.append(f"- {gap}")
    if c.get("recorder"):
        lines += ["", "### Recorder notes", ""]
        for note in c["recorder"]:
            lines.append(f"- {note}")
    per_kernel_na = doc.get("not_analysed") or []
    if isinstance(per_kernel_na, list) and per_kernel_na:
        lines += ["", "### Unanalysed launches", ""]
        for item in per_kernel_na[:30]:
            if isinstance(item, dict):
                lines.append(f"- `{item.get('kernel', '?')}`: {item.get('reason') or item.get('how') or item}")
            else:
                lines.append(f"- {item}")

    diags, pf = _non_tiered(doc, diagnostics, perf)
    if diags or pf:
        lines += [
            "",
            "## Operational Diagnostics & Performance (non-tiered)",
            "",
            "_Non-tiered operational facts — never assigned a bug tier and never affect exit code._",
            "",
        ]
        if diags:
            lines += ["### Operational diagnostics", ""]
            for d in diags:
                lines.append(f"- `{d.get('channel', 'diagnostic')}`: {d.get('summary', '')}")
            lines.append("")
        if pf:
            notes = pf.get("notes") or []
            lines += ["### Performance facts", ""]
            if notes:
                times = [n for n in notes if n.get("kind") == "perf-time"]
                if times:
                    lines += [
                        "| Kernel | Launches | Median (us) | Total (ms) |",
                        "|---|---:|---:|---:|",
                    ]
                    for n in times[:20]:
                        q = n.get("quantity") or {}
                        lines.append(
                            f"| `{_md_cell(n.get('kernel', ''))}` | {int(q.get('launches', 0))} | "
                            f"{float(q.get('median_s', 0.0)) * 1e6:.1f} | "
                            f"{float(q.get('total_s', 0.0)) * 1e3:.3f} |"
                        )
                    lines.append("")
                others = [n for n in notes if n.get("kind") != "perf-time"]
                for n in others[:20]:
                    q = n.get("quantity") or {}
                    lines.append(f"- `{n.get('kind', '')}` in `{n.get('kernel', '')}`: `{q}`")
            else:
                lines.append("No performance notes recorded.")
    return "\n".join(lines).rstrip() + "\n"


_CSS = """
:root {
  --bg: #ffffff; --fg: #1f2328; --muted: #59636e; --border: #d0d7de; --card: #f6f8fa;
  --code-bg: #f6f8fa; --fault-bg: #ffebe9; --fault-border: #cf222e;
  --confirmed: #cf222e; --definite: #bc4c00; --suspect: #0969da; --ok: #1a7f37;
  --preview: #6e40c9; --untested: #9a6700;
}
@media (prefers-color-scheme: dark) {
  :root {
    --bg: #0d1117; --fg: #e6edf3; --muted: #8b949e; --border: #30363d; --card: #161b22;
    --code-bg: #161b22; --fault-bg: #3d161b; --fault-border: #f85149;
    --confirmed: #f85149; --definite: #f0883e; --suspect: #58a6ff; --ok: #3fb950;
    --preview: #8957e5; --untested: #d29922;
  }
}
* { box-sizing: border-box; }
body { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Helvetica, Arial, sans-serif;
       background: var(--bg); color: var(--fg); max-width: 980px; margin: 0 auto; padding: 24px 18px 48px; line-height: 1.5; }
h1 { margin: 0 0 8px; font-size: 1.6rem; }
h2 { margin: 28px 0 12px; font-size: 1.2rem; border-bottom: 1px solid var(--border); padding-bottom: 6px; }
.meta { color: var(--muted); font-size: 0.9rem; margin-bottom: 18px; }
.cards { display: grid; grid-template-columns: repeat(auto-fit, minmax(150px, 1fr)); gap: 10px; margin: 16px 0; }
.card { background: var(--card); border: 1px solid var(--border); border-radius: 8px; padding: 12px 14px; }
.card .label { font-size: 0.78rem; text-transform: uppercase; letter-spacing: 0.04em; color: var(--muted); }
.card .value { font-size: 1.5rem; font-weight: 700; margin-top: 2px; }
.toolbar { display: flex; flex-wrap: wrap; gap: 10px; align-items: center; background: var(--card);
           border: 1px solid var(--border); border-radius: 8px; padding: 10px 12px; margin: 12px 0; font-size: 0.88rem; }
.toolbar label { display: inline-flex; align-items: center; gap: 4px; cursor: pointer; }
.toolbar input[type="search"], .toolbar select {
  background: var(--bg); color: var(--fg); border: 1px solid var(--border); border-radius: 6px;
  padding: 5px 8px; font-size: 0.88rem; }
.toolbar input[type="search"] { flex: 1 1 200px; min-width: 160px; }
.toolbar .count { color: var(--muted); margin-left: auto; font-size: 0.84rem; }
.badge { display: inline-block; font-size: 0.75rem; font-weight: 700; padding: 2px 8px; border-radius: 999px; color: #fff; vertical-align: middle; }
.badge-confirmed { background: var(--confirmed); }
.badge-definite { background: var(--definite); }
.badge-suspect { background: var(--suspect); }
.badge-cwe { background: var(--muted); font-weight: 600; margin-left: 6px; }
.badge-preview { background: var(--preview); font-weight: 600; margin-left: 6px; }
.badge-untested { background: var(--untested); font-weight: 600; margin-left: 6px; }
a.anchor { color: var(--muted); text-decoration: none; margin-left: 8px; font-weight: 400; font-size: 0.82rem; }
a.anchor:hover { text-decoration: underline; }
details.finding { border: 1px solid var(--border); border-radius: 8px; margin: 12px 0; background: var(--card); overflow: hidden; }
details.finding:target { border-color: var(--suspect); box-shadow: 0 0 0 2px var(--suspect); }
details.finding summary { cursor: pointer; padding: 12px 14px; font-weight: 600; list-style: none; }
details.finding .body { padding: 0 14px 14px; border-top: 1px solid var(--border); background: var(--bg); }
details.siblings { border: 1px solid var(--border); border-radius: 6px; margin: 10px 0; background: var(--card); }
details.siblings summary { cursor: pointer; padding: 8px 10px; font-size: 0.86rem; font-weight: 600; }
details.siblings ul { margin: 0; padding: 6px 14px 10px 28px; font-size: 0.85rem; }
details.siblings li { margin: 4px 0; }
.msg { margin: 10px 0; }
.kv { font-size: 0.88rem; color: var(--muted); margin: 4px 0; }
.hint { font-size: 0.84rem; color: var(--muted); }
pre.code { background: var(--code-bg); border: 1px solid var(--border); border-radius: 6px; padding: 10px 12px; overflow-x: auto; font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.84rem; margin: 10px 0; }
.fault-line { display: block; background: var(--fault-bg); border-left: 3px solid var(--fault-border); padding-left: 6px; margin-left: -9px; }
table { width: 100%; border-collapse: collapse; margin: 10px 0; font-size: 0.9rem; }
th, td { border: 1px solid var(--border); padding: 7px 10px; text-align: left; }
th { background: var(--card); }
.note { border-left: 4px solid var(--definite); background: var(--card); padding: 8px 12px; margin: 8px 0; border-radius: 4px; }
.timeline { background: var(--card); border: 1px solid var(--border); border-radius: 8px; padding: 12px; margin: 12px 0; overflow-x: auto; }
.timeline svg { display: block; max-width: 100%; height: auto; }
""".strip()

# Pure static offline filter/anchor script: reads only DOM data-* attributes, never calls eval or innerHTML.
_FILTER_JS = """
(function () {
  var items = Array.prototype.slice.call(document.querySelectorAll('details.finding'));
  var search = document.getElementById('filter-search');
  var kindSel = document.getElementById('filter-kind');
  var supBox = document.getElementById('filter-suppressed');
  var tierBoxes = Array.prototype.slice.call(document.querySelectorAll('input[name="filter-tier"]'));
  var countEl = document.getElementById('filter-count');
  function apply() {
    var q = (search ? search.value : '').trim().toLowerCase();
    var kind = kindSel ? kindSel.value : '';
    var showSup = !supBox || supBox.checked;
    var tiers = {};
    tierBoxes.forEach(function (b) { if (b.checked) tiers[b.value] = true; });
    var shown = 0;
    items.forEach(function (el) {
      var t = el.getAttribute('data-tier') || '';
      var k = el.getAttribute('data-kind') || '';
      var sup = el.getAttribute('data-suppressed') === '1';
      var hay = el.getAttribute('data-search') || '';
      var ok = !!tiers[t] && (!kind || k === kind) && (showSup || !sup) && (!q || hay.indexOf(q) !== -1);
      el.hidden = !ok;
      if (ok) shown += 1;
    });
    if (countEl) countEl.textContent = 'Showing ' + shown + ' of ' + items.length + ' groups';
  }
  function openHash() {
    if (!location.hash || location.hash.length < 2) return;
    var target = document.getElementById(location.hash.slice(1));
    if (target && target.tagName === 'DETAILS') {
      target.hidden = false;
      target.open = true;
    }
  }
  if (search) search.addEventListener('input', apply);
  if (kindSel) kindSel.addEventListener('change', apply);
  if (supBox) supBox.addEventListener('change', apply);
  tierBoxes.forEach(function (b) { b.addEventListener('change', apply); });
  window.addEventListener('hashchange', openHash);
  apply();
  openHash();
})();
""".strip()


def _e(x: Any) -> str:
    return html.escape("" if x is None else str(x), quote=True)


def _timeline_tier_color(tier: str) -> str:
    t = (tier or "").lower()
    if t == CONFIRMED:
        return "var(--confirmed)"
    if t == DEFINITE:
        return "var(--definite)"
    if t == SUSPECT:
        return "var(--suspect)"
    return "var(--ok)"


def _timeline_tier_rank(tier: str) -> int:
    t = (tier or "").lower()
    if t == CONFIRMED:
        return 3
    if t == DEFINITE:
        return 2
    if t == SUSPECT:
        return 1
    return 0


def render_timeline_svg(doc: dict[str, Any], *, width: int = 920) -> str:
    """Render an offline inline SVG dispatch timeline from an `airlean-findings` document.

    Plots dispatches/findings ordered by sequence number along the horizontal axis with tier-coded
    bars, clickable anchor links to finding cards, and hazard arcs for inter-dispatch pairs
    (`seq_a` -> `seq_b`). Returns `""` when no dispatches or findings are available to plot.
    """
    gs = groups(doc)
    anchors = _anchor_ids(gs)
    entries: list[dict[str, Any]] = []
    arcs: list[tuple[int, int, str, str]] = []
    seq_to_idx: dict[int, int] = {}

    raw_tl = doc.get("timeline") or doc.get("dispatches")
    if isinstance(raw_tl, list):
        for i, item in enumerate(raw_tl[:40]):
            if not isinstance(item, dict):
                continue
            seq = item.get("seq", i)
            try:
                seq_i = int(seq)
            except (TypeError, ValueError):
                seq_i = i
            idx = len(entries)
            seq_to_idx[seq_i] = idx
            entries.append({
                "seq": seq_i,
                "kernel": str(item.get("kernel") or f"seq-{seq_i}"),
                "tier": str(item.get("tier") or "ok").lower(),
                "kind": str(item.get("kind") or "dispatch"),
                "anchor": "",
            })

    for g, anchor in zip(gs, anchors):
        f = g[0]
        det = f.get("details") or {}
        tier = str(f.get("tier") or SUSPECT).lower()
        kind = str(f.get("kind") or "finding")
        kernel = str(f.get("kernel") or "kernel")
        seqs: list[tuple[int, str]] = []
        if det.get("seq_a") is not None and det.get("seq_b") is not None:
            try:
                sa, sb = int(det["seq_a"]), int(det["seq_b"])
                seqs.append((sa, str(det.get("kernel_a") or kernel)))
                seqs.append((sb, str(det.get("kernel_b") or kernel)))
                arcs.append((sa, sb, tier, anchor))
            except (TypeError, ValueError):
                pass
        elif det.get("seq") is not None:
            try:
                seqs.append((int(det["seq"]), kernel))
            except (TypeError, ValueError):
                pass
        elif isinstance(f.get("witness"), (list, tuple)) and len(f["witness"]) >= 3:
            try:
                seqs.append((int(f["witness"][2]), kernel))
            except (TypeError, ValueError):
                pass
        else:
            synth = max(seq_to_idx, default=-1) + 1
            seqs.append((synth, kernel))

        for seq_i, kname in seqs:
            if seq_i in seq_to_idx:
                cur = entries[seq_to_idx[seq_i]]
                if _timeline_tier_rank(tier) > _timeline_tier_rank(cur["tier"]):
                    cur["tier"] = tier
                    cur["kind"] = kind
                    cur["anchor"] = anchor
            elif len(entries) < 40:
                seq_to_idx[seq_i] = len(entries)
                entries.append({
                    "seq": seq_i,
                    "kernel": kname,
                    "tier": tier,
                    "kind": kind,
                    "anchor": anchor,
                })

    if not entries:
        return ""

    entries.sort(key=lambda e: e["seq"])
    seq_pos = {e["seq"]: i for i, e in enumerate(entries)}
    n = len(entries)
    w = max(420, int(width))
    pad_x = 28
    top_pad = 36 if arcs else 18
    bar_h = 26
    gap = 8
    avail = max(120, w - 2 * pad_x)
    slot_w = max(48, (avail - gap * max(0, n - 1)) // n)
    svg_w = max(w, 2 * pad_x + n * slot_w + gap * max(0, n - 1))
    svg_h = top_pad + bar_h + 44

    out = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {svg_w} {svg_h}" '
        f'width="{svg_w}" height="{svg_h}" role="img" aria-label="Dispatch timeline">',
        f"<title>Dispatch timeline ({n} launches/events)</title>",
        f'<line x1="{pad_x}" y1="{top_pad + bar_h + 10}" x2="{svg_w - pad_x}" '
        f'y2="{top_pad + bar_h + 10}" stroke="var(--border)" stroke-width="1.5"/>',
    ]

    for sa, sb, tier, anchor in arcs:
        if sa not in seq_pos or sb not in seq_pos or sa == sb:
            continue
        ia, ib = seq_pos[sa], seq_pos[sb]
        xa = pad_x + ia * (slot_w + gap) + slot_w // 2
        xb = pad_x + ib * (slot_w + gap) + slot_w // 2
        mid = (xa + xb) / 2.0
        col = _timeline_tier_color(tier)
        path = (
            f'<path d="M {xa} {top_pad} Q {mid:.1f} 6 {xb} {top_pad}" '
            f'fill="none" stroke="{col}" stroke-width="2" stroke-dasharray="4 3"/>'
        )
        if anchor:
            out.append(f'<a href="#{_e(anchor)}">{path}</a>')
        else:
            out.append(path)

    for i, e in enumerate(entries):
        x = pad_x + i * (slot_w + gap)
        y = top_pad
        col = _timeline_tier_color(e["tier"])
        label = e["kernel"][: max(6, slot_w // 7)]
        tip = f"seq {e['seq']}: {e['kernel']} ({e['kind']}, {e['tier']})"
        rect = (
            f'<g><title>{_e(tip)}</title>'
            f'<rect x="{x}" y="{y}" width="{slot_w}" height="{bar_h}" rx="5" '
            f'fill="{col}" fill-opacity="0.88"/>'
            f'<text x="{x + slot_w / 2:.1f}" y="{y + 17}" text-anchor="middle" '
            f'font-size="11" font-family="ui-monospace, Menlo, monospace" fill="#ffffff">'
            f"{_e(label)}</text>"
            f'<text x="{x + slot_w / 2:.1f}" y="{y + bar_h + 26}" text-anchor="middle" '
            f'font-size="10" font-family="ui-monospace, Menlo, monospace" fill="var(--muted)">'
            f"#{e['seq']}</text></g>"
        )
        if e["anchor"]:
            out.append(f'<a href="#{_e(e["anchor"])}">{rect}</a>')
        else:
            out.append(rect)

    out.append("</svg>")
    return "\n".join(out)


def html_report(
    doc: dict[str, Any],
    *,
    diagnostics: list[dict[str, Any]] | None = None,
    perf: dict[str, Any] | None = None,
    source_root: str | Path | None = None,
) -> str:
    """Render a self-contained single-file HTML5 report (zero external resources)."""
    gs = groups(doc)
    anchors = _anchor_ids(gs)
    cnt, sup = _counts(gs)
    c = doc.get("coverage") or {}
    env = doc.get("environment") or {}
    cwd = doc.get("cwd") or (str(source_root) if source_root is not None else ".")
    ver = _e(doc.get("airlean_version", "?"))
    code = int(doc.get("exit_code", 0))
    kinds = sorted({str(g[0]["kind"]) for g in gs})

    hw_label, doc_untested = _hw_profile_label(doc)
    parts = [
        "<!DOCTYPE html>",
        '<html lang="en">',
        "<head>",
        '<meta charset="utf-8">',
        '<meta name="viewport" content="width=device-width, initial-scale=1">',
        f"<title>AIRLean Report (v{ver}, exit {code})</title>",
        f"<style>\n{_CSS}\n</style>",
        "</head>",
        "<body>",
        "<h1>AIRLean Report</h1>",
        (
            f'<div class="meta">AIRLean {ver} &middot; exit code <code>{code}</code>'
            + (f" &middot; {_e(env.get('gpu'))}" if env.get("gpu") else "")
            + (f" &middot; macOS {_e(env.get('macos'))} ({_e(env.get('macos_build'))})" if env.get("macos") else "")
            + (f" &middot; profile <code>{_e(hw_label)}</code>" if hw_label else "")
            + "</div>"
        ),
        '<div class="cards">',
        f'<div class="card"><div class="label">Confirmed</div><div class="value" style="color:var(--confirmed)">{cnt[CONFIRMED]}</div></div>',
        f'<div class="card"><div class="label">Definite</div><div class="value" style="color:var(--definite)">{cnt[DEFINITE]}</div></div>',
        f'<div class="card"><div class="label">Suspect</div><div class="value" style="color:var(--suspect)">{cnt[SUSPECT]}</div></div>',
        f'<div class="card"><div class="label">Suppressed</div><div class="value">{sup}</div></div>',
        f'<div class="card" title="Launches where every threadgroup was analysed with exact inputs">'
        f'<div class="label">Full Coverage</div>'
        f'<div class="value">{int(c.get("full", 0))}/{int(c.get("launches", 0))}</div></div>',
        "</div>",
    ]

    if doc_untested:
        parts.append(
            '<div class="note"><strong>Untested hardware:</strong> This GPU/macOS build is outside '
            "validated hardware profiles; findings relying on hardware-measured rules are capped at "
            "SUSPECT.</div>"
        )

    if doc.get("notes"):
        parts.append("<h2>Run Notes</h2>")
        for n in doc["notes"]:
            parts.append(f'<div class="note">{_e(n)}</div>')

    timeline_svg = render_timeline_svg(doc)
    if timeline_svg:
        parts.append("<h2>Dispatch Timeline</h2>")
        parts.append(f'<div class="timeline">\n{timeline_svg}\n</div>')

    parts.append("<h2>Findings</h2>")
    if gs:
        kind_opts = "".join(f'<option value="{_e(k)}">{_e(k)}</option>' for k in kinds)
        parts.append(
            '<div class="toolbar" role="region" aria-label="Filter findings">'
            '<label><input type="checkbox" name="filter-tier" value="confirmed" checked> Confirmed</label>'
            '<label><input type="checkbox" name="filter-tier" value="definite" checked> Definite</label>'
            '<label><input type="checkbox" name="filter-tier" value="suspect" checked> Suspect</label>'
            '<label><input type="checkbox" id="filter-suppressed" checked> Suppressed</label>'
            f'<select id="filter-kind" aria-label="Filter by rule"><option value="">All rules</option>{kind_opts}</select>'
            '<input type="search" id="filter-search" placeholder="Search kernel, rule, message, fingerprint..." aria-label="Search findings">'
            f'<span class="count" id="filter-count">Showing {len(gs)} of {len(gs)} groups</span>'
            "</div>"
        )
    else:
        parts.append("<p>No findings reported.</p>")

    for g, anchor in zip(gs, anchors):
        f = g[0]
        tier = str(f["tier"]).lower()
        sup_reason = _suppressed(f)
        fp = _fp(f)
        where = _where(f)
        det = f.get("details") or {}
        tp = _trust_parts(det.get("trust"))
        trust_terms = (
            (tp[0], *tp[1], *(aid for aid, _ in tp[2])) if tp is not None else ()
        )
        search_blob = " ".join(
            str(x) for x in (
                f["kind"], f["kernel"], f.get("message", ""), fp, where, det.get("owner", ""),
                "preview" if det.get("preview") else "",
                "untested_hardware" if det.get("untested_hardware") else "",
                *trust_terms,
                *(s.get("kernel", "") for s in g[1:]),
            ) if x
        ).lower()
        cwe_html = f'<span class="badge badge-cwe">{_e(f["cwe"])}</span>' if f.get("cwe") else ""
        preview_html = '<span class="badge badge-preview">PREVIEW</span>' if det.get("preview") else ""
        untested_html = (
            '<span class="badge badge-untested">UNTESTED HARDWARE</span>'
            if det.get("untested_hardware") else ""
        )
        sup_html = f' <span class="kv">(suppressed: {_e(sup_reason)})</span>' if sup_reason else ""
        open_attr = " open" if tier in (CONFIRMED, DEFINITE) and not sup_reason else ""
        parts.append(
            f'<details class="finding" id="{_e(anchor)}" data-tier="{_e(tier)}" '
            f'data-kind="{_e(f["kind"])}" data-fingerprint="{_e(fp)}" '
            f'data-suppressed="{"1" if sup_reason else "0"}" '
            f'data-search="{_e(search_blob)}"{open_attr}>'
        )
        parts.append(
            f'<summary><span class="badge badge-{_e(tier)}">{_e(tier.upper())}</span> '
            f'<code>{_e(f["kind"])}</code> in <code>{_e(f["kernel"])}</code>'
            f"{cwe_html}{preview_html}{untested_html}{sup_html}"
            f'<a class="anchor" href="#{_e(anchor)}" title="Permalink to fingerprint {_e(fp)}">#{_e(fp[:8])}</a></summary>'
        )
        parts.append('<div class="body">')
        parts.append(f'<p class="msg">{_e(f.get("message", ""))}</p>')
        kv_bits = [f'fingerprint <a href="#{_e(anchor)}"><code>{_e(fp)}</code></a>']
        if where:
            kv_bits.append(f"location <code>{_e(where)}</code>")
        if len(g) > 1:
            kv_bits.append(f"{len(g)} grouped findings")
        if det.get("owner"):
            kv_bits.append(f"owner <code>{_e(det['owner'])}</code>")
        parts.append('<div class="kv">' + " &middot; ".join(kv_bits) + "</div>")
        if det.get("preview"):
            pt = det.get("preview_tier")
            pt_s = f" (capped from {_e(str(pt).upper())})" if pt else ""
            parts.append(
                f'<div class="kv"><strong>Preview checker:</strong> Finding from a preview rule{pt_s}.</div>'
            )
        if det.get("untested_hardware"):
            ut = det.get("untested_tier")
            ut_s = f" (capped from {_e(str(ut).upper())})" if ut else ""
            parts.append(
                f'<div class="kv"><strong>Untested hardware:</strong> Hardware/macOS build is outside '
                f"validated profiles{ut_s}.</div>"
            )
        if f.get("thread"):
            who = _fmt_thread(f["thread"])
            if f.get("other_thread"):
                who += f" and {_fmt_thread(f['other_thread'])}"
            parts.append(f'<div class="kv">witness: <code>{_e(who)}</code></div>')
        if f.get("address"):
            parts.append(f'<div class="kv">address: <code>{_e(f["address"])}</code></div>')
        py = det.get("python")
        if isinstance(py, dict) and py.get("at"):
            parts.append(f'<div class="kv">python: <code>{_e(py["at"])}</code></div>')
        if tp is not None:
            decider, theorems, assumptions = tp
            t_html: list[str] = []
            if decider:
                t_html.append(f"decider <code>{_e(decider)}</code>")
            if theorems:
                t_html.append("theorems " + ", ".join(f"<code>{_e(t)}</code>" for t in theorems))
            if assumptions:
                a_html = ", ".join(
                    f"<code>{_e(aid)}</code> ({_e(st)})" if st else f"<code>{_e(aid)}</code>"
                    for aid, st in assumptions
                )
                t_html.append(f"assumptions {a_html}")
            else:
                t_html.append("assumptions none")
            parts.append('<div class="kv trust"><strong>Trust:</strong> ' + " &middot; ".join(t_html) + "</div>")

        src_ex = _source_excerpt(f.get("src") or "", cwd, source_root=source_root)
        if src_ex:
            code_lines = []
            for no, text, fault in src_ex:
                line_html = f"{no:4d} | {_e(text)}"
                if fault:
                    code_lines.append(f'<span class="fault-line">{line_html}</span>')
                else:
                    code_lines.append(line_html)
            parts.append('<pre class="code">' + "\n".join(code_lines) + "</pre>")

        air_ex = _air_excerpt(f)
        if air_ex:
            parts.append(f'<pre class="code">{_e(air_ex)}</pre>')

        adv = ADVICE.get(f["kind"])
        if adv:
            prefix = "Suspect (not confirmed — verify before changing code): " if f.get("tier") == "suspect" else ""
            parts.append(f'<p class="kv"><strong>What to do:</strong> {_e(prefix + adv)}</p>')

        if len(g) > 1:
            siblings = g[1:]
            parts.append(
                f'<details class="siblings"><summary>{len(siblings)} other grouped finding'
                f'{"s" if len(siblings) != 1 else ""}</summary><ul>'
            )
            for s in siblings:
                sfp = _fp(s)
                sw = _where(s)
                loc_html = f" at <code>{_e(sw)}</code>" if sw else ""
                parts.append(
                    f'<li><code>{_e(s["kernel"])}</code>{loc_html} '
                    f'(<code>{_e(sfp)}</code>): {_e(s.get("message", ""))}</li>'
                )
            parts.append("</ul></details>")
        parts.append("</div></details>")

    parts.append("<h2>Coverage</h2>")
    parts.append("<table><thead><tr><th>Metric</th><th>Value</th><th>What to do</th></tr></thead><tbody>")
    for label, val, hint in _coverage_rows(c):
        parts.append(f'<tr><th>{_e(label)}</th><td>{_e(val)}</td><td class="hint">{_e(hint)}</td></tr>')
    for reason, count, hint in _not_analysed_rows(c):
        parts.append(
            f'<tr><th>Not analysed: <code>{_e(reason)}</code></th><td>{count}</td>'
            f'<td class="hint">{_e(hint)}</td></tr>'
        )
    for gap in (c.get("recording") or []):
        parts.append(f'<tr><th>Recording gap</th><td colspan="2">{_e(gap)}</td></tr>')
    for note in (c.get("recorder") or []):
        parts.append(f'<tr><th>Recorder note</th><td colspan="2">{_e(note)}</td></tr>')
    parts.append("</tbody></table>")

    per_kernel_na = doc.get("not_analysed") or []
    if isinstance(per_kernel_na, list) and per_kernel_na:
        parts.append(
            f'<details class="siblings"><summary>Unanalysed launches ({len(per_kernel_na)})</summary><ul>'
        )
        for item in per_kernel_na[:30]:
            if isinstance(item, dict):
                parts.append(
                    f'<li><code>{_e(item.get("kernel", "?"))}</code>: '
                    f'{_e(item.get("reason") or item.get("how") or item)}</li>'
                )
            else:
                parts.append(f"<li>{_e(item)}</li>")
        parts.append("</ul></details>")

    diags, pf = _non_tiered(doc, diagnostics, perf)
    if diags or pf:
        parts.append("<h2>Operational Diagnostics &amp; Performance (non-tiered)</h2>")
        parts.append(
            '<p class="kv">Non-tiered operational facts &mdash; never assigned a bug tier '
            "and never affect exit code.</p>"
        )
        if diags:
            parts.append("<table><thead><tr><th>Channel</th><th>Summary</th></tr></thead><tbody>")
            for d in diags:
                parts.append(
                    f"<tr><td><code>{_e(d.get('channel', 'diagnostic'))}</code></td>"
                    f"<td>{_e(d.get('summary', ''))}</td></tr>"
                )
            parts.append("</tbody></table>")
        if pf:
            notes = pf.get("notes") or []
            times = [n for n in notes if n.get("kind") == "perf-time"]
            if times:
                parts.append(
                    "<table><thead><tr><th>Kernel</th><th>Launches</th>"
                    "<th>Median (us)</th><th>Total (ms)</th></tr></thead><tbody>"
                )
                for n in times[:20]:
                    q = n.get("quantity") or {}
                    parts.append(
                        f"<tr><td><code>{_e(n.get('kernel', ''))}</code></td>"
                        f"<td>{int(q.get('launches', 0))}</td>"
                        f"<td>{float(q.get('median_s', 0.0)) * 1e6:.1f}</td>"
                        f"<td>{float(q.get('total_s', 0.0)) * 1e3:.3f}</td></tr>"
                    )
                parts.append("</tbody></table>")
            others = [n for n in notes if n.get("kind") != "perf-time"]
            if others:
                parts.append("<table><thead><tr><th>Kind</th><th>Kernel</th><th>Quantity</th></tr></thead><tbody>")
                for n in others[:20]:
                    parts.append(
                        f"<tr><td><code>{_e(n.get('kind', ''))}</code></td>"
                        f"<td><code>{_e(n.get('kernel', ''))}</code></td>"
                        f"<td><code>{_e(n.get('quantity') or {})}</code></td></tr>"
                    )
                parts.append("</tbody></table>")

    if gs:
        parts.append(f"<script>\n{_FILTER_JS}\n</script>")
    parts += ["</body>", "</html>", ""]
    return "\n".join(parts)
