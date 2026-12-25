"""Self-contained Markdown and single-file HTML reports from a saved findings document.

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
from airlean.lean import corecmd
from airlean.lean.covcheck import TENSOR_OPS
from airlean.report.output import _clean_utf8, _fp, _suppressed, _where, groups

_SRC_LINE = re.compile(r"^(?P<path>[^:\n]+):(?P<line>\d+)$")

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

_CSS = (
    ":root{--bg:#fff;--fg:#1f2328;--muted:#59636e;--border:#d0d7de;--card:#f6f8fa;--code-bg:#f6f8fa;"
    "--fault-bg:#ffebe9;--fault-border:#cf222e;--confirmed:#cf222e;--definite:#bc4c00;--suspect:#0969da;"
    "--ok:#1a7f37;--preview:#6e40c9;--untested:#9a6700}"
    "@media(prefers-color-scheme:dark){:root{--bg:#0d1117;--fg:#e6edf3;--muted:#8b949e;--border:#30363d;"
    "--card:#161b22;--code-bg:#161b22;--fault-bg:#3d161b;--fault-border:#f85149;--confirmed:#f85149;"
    "--definite:#f0883e;--suspect:#58a6ff;--ok:#3fb950;--preview:#8957e5;--untested:#d29922}}"
    "*{box-sizing:border-box}body{font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',Helvetica,Arial,sans-serif;"
    "background:var(--bg);color:var(--fg);max-width:980px;margin:0 auto;padding:24px 18px 48px;line-height:1.5}"
    "h1{margin:0 0 8px;font-size:1.6rem}h2{margin:28px 0 12px;font-size:1.2rem;border-bottom:1px solid var(--border);padding-bottom:6px}"
    ".meta{color:var(--muted);font-size:.9rem;margin-bottom:18px}"
    ".cards{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:10px;margin:16px 0}"
    ".card{background:var(--card);border:1px solid var(--border);border-radius:8px;padding:12px 14px}"
    ".card .label{font-size:.78rem;text-transform:uppercase;letter-spacing:.04em;color:var(--muted)}"
    ".card .value{font-size:1.5rem;font-weight:700;margin-top:2px}"
    ".toolbar{display:flex;flex-wrap:wrap;gap:10px;align-items:center;background:var(--card);"
    "border:1px solid var(--border);border-radius:8px;padding:10px 12px;margin:12px 0;font-size:.88rem}"
    ".toolbar label{display:inline-flex;align-items:center;gap:4px;cursor:pointer}"
    ".toolbar input[type=search],.toolbar select{background:var(--bg);color:var(--fg);border:1px solid var(--border);border-radius:6px;padding:5px 8px;font-size:.88rem}"
    ".toolbar input[type=search]{flex:1 1 200px;min-width:160px}.toolbar .count{color:var(--muted);margin-left:auto;font-size:.84rem}"
    ".badge{display:inline-block;font-size:.75rem;font-weight:700;padding:2px 8px;border-radius:999px;color:#fff;vertical-align:middle}"
    ".badge-confirmed{background:var(--confirmed)}.badge-definite{background:var(--definite)}.badge-suspect{background:var(--suspect)}"
    ".badge-cwe{background:var(--muted);font-weight:600;margin-left:6px}.badge-preview{background:var(--preview);font-weight:600;margin-left:6px}"
    ".badge-untested{background:var(--untested);font-weight:600;margin-left:6px}"
    "a.anchor{color:var(--muted);text-decoration:none;margin-left:8px;font-weight:400;font-size:.82rem}a.anchor:hover{text-decoration:underline}"
    "details.finding{border:1px solid var(--border);border-radius:8px;margin:12px 0;background:var(--card);overflow:hidden}"
    "details.finding:target{border-color:var(--suspect);box-shadow:0 0 0 2px var(--suspect)}"
    "details.finding summary{cursor:pointer;padding:12px 14px;font-weight:600;list-style:none}"
    "details.finding .body{padding:0 14px 14px;border-top:1px solid var(--border);background:var(--bg)}"
    "details.siblings{border:1px solid var(--border);border-radius:6px;margin:10px 0;background:var(--card)}"
    "details.siblings summary{cursor:pointer;padding:8px 10px;font-size:.86rem;font-weight:600}"
    "details.siblings ul{margin:0;padding:6px 14px 10px 28px;font-size:.85rem}details.siblings li{margin:4px 0}"
    ".msg{margin:10px 0}.kv{font-size:.88rem;color:var(--muted);margin:4px 0}.hint{font-size:.84rem;color:var(--muted)}"
    "pre.code{background:var(--code-bg);border:1px solid var(--border);border-radius:6px;padding:10px 12px;overflow-x:auto;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:.84rem;margin:10px 0}"
    ".fault-line{display:block;background:var(--fault-bg);border-left:3px solid var(--fault-border);padding-left:6px;margin-left:-9px}"
    "table{width:100%;border-collapse:collapse;margin:10px 0;font-size:.9rem}th,td{border:1px solid var(--border);padding:7px 10px;text-align:left}th{background:var(--card)}"
    ".note{border-left:4px solid var(--definite);background:var(--card);padding:8px 12px;margin:8px 0;border-radius:4px}"
    ".timeline{background:var(--card);border:1px solid var(--border);border-radius:8px;padding:12px;margin:12px 0;overflow-x:auto}"
    ".timeline svg{display:block;max-width:100%;height:auto}"
)

_FILTER_JS = (
    "(function(){var items=[].slice.call(document.querySelectorAll('details.finding')),"
    "s=document.getElementById('filter-search'),ks=document.getElementById('filter-kind'),"
    "sb=document.getElementById('filter-suppressed'),ce=document.getElementById('filter-count'),"
    "tb=[].slice.call(document.querySelectorAll('input[name=\"filter-tier\"]'));"
    "function apply(){var q=(s?s.value:'').trim().toLowerCase(),k=ks?ks.value:'',ss=!sb||sb.checked,ts={},n=0;"
    "tb.forEach(function(b){if(b.checked)ts[b.value]=1});items.forEach(function(e){"
    "var ok=!!ts[e.getAttribute('data-tier')||'']&&(!k||e.getAttribute('data-kind')===k)&&"
    "(ss||e.getAttribute('data-suppressed')!=='1')&&(!q||(e.getAttribute('data-search')||'').indexOf(q)!==-1);"
    "e.hidden=!ok;if(ok)n++});if(ce)ce.textContent='Showing '+n+' of '+items.length+' groups'}"
    "function oh(){if(!location.hash||location.hash.length<2)return;var t=document.getElementById(location.hash.slice(1));"
    "if(t&&t.tagName==='DETAILS'){t.hidden=false;t.open=true}}"
    "if(s)s.addEventListener('input',apply);if(ks)ks.addEventListener('change',apply);if(sb)sb.addEventListener('change',apply);"
    "tb.forEach(function(b){b.addEventListener('change',apply)});window.addEventListener('hashchange',oh);apply();oh()})();"
)


def _e(x: Any) -> str:
    return html.escape("" if x is None else str(x), quote=True)


def _md_cell(val: Any) -> str:
    return str(val).replace("\r", " ").replace("\n", " ").replace("|", "\\|")


def _source_excerpt(src: str, cwd: str, context: int = 3, *, source_root: str | Path | None = None) -> list[tuple[int, str, bool]] | None:
    """Return `[(lineno, text, is_fault_line), ...]` around `src` if readable inside `source_root`/`cwd`."""
    from airlean.engine import sandbox
    if sandbox.untrusted() or not (m := _SRC_LINE.fullmatch((src or "").strip())):
        return None
    base = Path(os.path.expanduser(cwd or ".")).resolve()
    root = Path(os.path.expanduser(str(source_root))).resolve() if source_root is not None else base
    p = Path(os.path.expanduser(m["path"]))
    p = p if p.is_absolute() else base / p
    try:
        rp = p.resolve()
        rp.relative_to(root)
        lines = rp.read_text(encoding="utf-8", errors="replace").splitlines() if rp.is_file() else None
    except (OSError, ValueError):
        return None
    lineno = int(m["line"])
    if not lines or not 1 <= lineno <= len(lines):
        return None
    return [(i, lines[i - 1], i == lineno) for i in range(max(1, lineno - context), min(len(lines), lineno + context) + 1)]


def _air_excerpt(f: dict[str, Any]) -> str:
    anchor, line = (f.get("details") or {}).get("air_anchor") or "", int(f.get("line") or 0)
    return f"AIR line {line}: {anchor}" if anchor and line else (anchor or (f"AIR line {line}" if line else ""))


def _fmt_thread(t: Any) -> str:
    return f"thread {tuple(t[1])} of threadgroup {tuple(t[0])}" if isinstance(t, (list, tuple)) and len(t) == 2 else str(t)


def _fmt_sampled(xs: Any) -> str:
    if not isinstance(xs, list) or not xs:
        return "0"
    ex = [
        f"{str(i[0])[:40]} {i[3]} of {i[4]}" if isinstance(i, (list, tuple)) and len(i) >= 5
        else f"{str(i.get('kernel', '?'))[:40]} {i.get('run', '?')} of {i.get('total', '?')}" if isinstance(i, dict)
        else str(i)[:40] for i in xs[:3]
    ]
    return f"{len(xs)} ({', '.join(ex)}{', ...' if len(xs) > 3 else ''})"


def _anchor_ids(gs: list[list[dict[str, Any]]]) -> list[str]:
    seen: dict[str, int] = {}
    ids = []
    for g in gs:
        base = f"finding-{re.sub(r'[^A-Za-z0-9_-]', '-', str(_fp(g[0]))) or 'x'}"
        seen[base] = seen.get(base, 0) + 1
        ids.append(base if seen[base] == 1 else f"{base}-{seen[base]}")
    return ids


def _coverage_rows(c: dict[str, Any]) -> list[tuple[str, str, str]]:
    """Return `(metric, value, hint)` rows covering every recorded coverage category."""
    sym_hint = "--symbolic attempts all-threads checking (may be incomplete on budgets/unsupported constructs)"
    rows: list[tuple[str, str, str]] = [
        ("Launches recorded", str(c.get("launches", 0)), ""),
        ("Every threadgroup analysed with exact inputs", str(c.get("full", 0)), ""),
    ]
    if c.get("sampled"):
        rows.append(("Part of the threadgroups", _fmt_sampled(c["sampled"]), sym_hint))
    if c.get("time_limited"):
        rows.append(("Cut by time or step limit", _fmt_sampled(c["time_limited"]), f"--sem-time-limit S raises the limit; {sym_hint}"))
    gen, rep = int(c.get("generated_inputs", 0) or 0), int(c.get("represented", 0) or 0)
    rows.append(("Generated inputs", str(gen), "raise AIRLEAN_RECORD_MAX_BYTES or drop --no-snapshot for exact inputs" if gen else ""))
    rows.append(("Represented", str(rep), "MTLREC_DEDUPE_N=0 snapshots every launch" if rep else ""))
    for k, lbl, hint in (
        ("from_cache", "Served from result cache", "--no-cache analyses again"),
        ("apple_replayed", "Apple code, GPU replay only", "validation and sentinel guards"),
        ("inter_dispatch", "Inter-dispatch", ""), ("gpu_validation", "GPU validation", ""),
    ):
        if c.get(k):
            rows.append((lbl, str(c[k]), hint))
    if rf := c.get("replay_failed"):
        rows.append(("GPU replay failed", ", ".join(f"{k}: {v}" for k, v in sorted(rf.items())) if isinstance(rf, dict) else str(rf), ""))
    if c.get("crashed"):
        rows.append(("Recorded process crashed", "yes", "only completed command buffers are trusted; completeness is not claimed"))
    lcc = c.get("lean_cannot_check")
    lcc_hint = "findings stayed SUSPECT; see notes or raise replay limits"
    if isinstance(lcc, dict) and (items := [(k, v) for k, v in sorted(lcc.items()) if v]):
        rows.append(("Lean replay could not check", ", ".join(f"{k}: {v}" for k, v in items), lcc_hint))
    elif lcc and not isinstance(lcc, bool) and (not isinstance(lcc, int) or lcc > 0):
        rows.append(("Lean replay could not check", str(lcc), lcc_hint))
    return rows


def _trust_parts(trust: Any) -> tuple[str, list[str], list[tuple[str, str | None]]] | None:
    if not isinstance(trust, dict) or not trust:
        return None
    decider = str(trust.get("decider") or "")
    theorems = [str(t) for t in (trust.get("theorems") or []) if t]
    raw_a = [str(a) for a in (trust.get("assumptions") or []) if a]
    if isinstance(rs := trust.get("assumption_states"), list) and rs:
        smap: dict[str, str] = {}
        ordered = list(raw_a)
        for item in rs:
            if isinstance(item, dict) and item.get("id"):
                aid, trig = str(item["id"]), item.get("triggered")
                smap[aid] = "triggered" if trig is True else ("not triggered" if trig is False else "unknown")
                if aid not in ordered:
                    ordered.append(aid)
        assumptions = [(aid, smap.get(aid)) for aid in ordered]
    else:
        assumptions = [(aid, None) for aid in raw_a]
    return (decider, theorems, assumptions) if (decider or theorems or assumptions or "assumptions" in trust) else None


def _hw_profile_label(doc: dict[str, Any]) -> tuple[str | None, bool]:
    env = doc.get("environment") or {}
    hp, untested, label = env.get("hardware_profile"), bool(doc.get("untested_hardware") or env.get("untested_hardware")), None
    if isinstance(hp, dict):
        untested = untested or (hp.get("tested") is False)
        pid = str(hp.get("id") or hp.get("name") or "")
        label = f"{pid} ({hp['status']})" if pid and hp.get("status") else (pid or None)
    elif isinstance(hp, str) and hp.strip():
        label = hp.strip()
    return label, untested


def _not_analysed_rows(c: dict[str, Any]) -> list[tuple[str, int, str]]:
    if not isinstance(na := c.get("not_analysed") or {}, dict):
        return []
    anr = c.get("apple_not_replayed")
    awhy = ", ".join(f"{k} {v}" for k, v in sorted(anr.items())) if isinstance(anr, dict) and anr else ""
    out = []
    for reason, count in sorted(na.items()):
        hint = COVERAGE_HINTS.get(reason, "")
        if reason == APPLE_CODE and awhy:
            hint = f"not replayed: {awhy}" + (f"; {hint}" if hint else "")
        out.append((str(reason), int(count), hint))
    return out


def _non_tiered(doc: dict[str, Any], diagnostics: list[dict[str, Any]] | None,
                perf: dict[str, Any] | None) -> tuple[list[dict[str, Any]], dict[str, Any] | None]:
    nt = doc.get("non_tiered") if isinstance(doc.get("non_tiered"), dict) else {}
    return (list(diagnostics) if diagnostics is not None else list(nt.get("diagnostics") or []),
            perf if perf is not None else (nt.get("perf") if isinstance(nt.get("perf"), dict) else None))


def _tier_counts_via_lean(doc: dict[str, Any]) -> dict[str, int]:
    gt = corecmd.ask("reportcmd", "report_lint", doc=_clean_utf8(doc), report="")["ground_truth"]
    return {CONFIRMED: gt["confirmed"], DEFINITE: gt["definite"], SUSPECT: gt["suspect"], "suppressed": gt["suppressed"]}


def markdown_report(
    doc: dict[str, Any], *, diagnostics: list[dict[str, Any]] | None = None,
    perf: dict[str, Any] | None = None, source_root: str | Path | None = None,
) -> str:
    """Render a standalone Markdown report from a schema-v1 `airlean-findings` document."""
    gs, c, env = groups(doc), doc.get("coverage") or {}, doc.get("environment") or {}
    anchors, cnt = _anchor_ids(gs), _tier_counts_via_lean(doc)
    cwd = doc.get("cwd") or (str(source_root) if source_root is not None else ".")
    hw_label, doc_untested = _hw_profile_label(doc)

    lines = [
        f"# AIRLean Report (v{doc.get('airlean_version', '?')})", "",
        f"- **Exit code**: `{doc.get('exit_code', 0)}`",
        f"- **Findings**: {cnt[CONFIRMED]} CONFIRMED, {cnt[DEFINITE]} DEFINITE, {cnt[SUSPECT]} SUSPECT ({cnt['suppressed']} suppressed)",
        f"- **Coverage**: every threadgroup analysed with exact inputs in {c.get('full', 0)} of {c.get('launches', 0)} launches",
    ]
    if env.get("gpu") or env.get("macos"):
        lines.append(f"- **Environment**: {env.get('gpu') or 'unknown GPU'}, macOS {env.get('macos') or '?'} "
                     f"({env.get('macos_build') or '?'}), Python {env.get('python') or '?'}")
    if hw_label:
        lines.append(f"- **Hardware profile**: `{hw_label}`")
    if doc_untested:
        lines.append("- **Untested hardware**: This GPU/macOS build is outside validated hardware profiles; "
                     "findings relying on hardware-measured rules are capped at SUSPECT.")
    if doc.get("notes"):
        lines += ["", "## Notes", ""] + [f"- {n}" for n in doc["notes"]]
    if gs:
        lines += ["", "## Summary", "", "| Tier | Finding | Location | Fingerprint | Count |", "|---|---|---|---|---:|"] + [
            f"| {_md_cell(g[0]['tier'].upper() + (' (suppressed)' if _suppressed(g[0]) else ''))} | "
            f"[`{_md_cell(g[0]['kind'])}` in `{_md_cell(g[0]['kernel'])}`](#{a}) | "
            f"{_md_cell(_where(g[0]))} | `{_md_cell(_fp(g[0]))}` | {len(g)} |" for g, a in zip(gs, anchors)
        ]

    lines += ["", "## Findings", ""] + ([] if gs else ["No findings."])
    for g, anchor in zip(gs, anchors):
        f, det, sup_r, where, fp = g[0], g[0].get("details") or {}, _suppressed(g[0]), _where(g[0]), _fp(g[0])
        flags = [lbl for k, lbl in (("preview", "PREVIEW"), ("untested_hardware", "UNTESTED HARDWARE")) if det.get(k)]
        badge = (f"{f['tier'].upper()} (suppressed: {sup_r})" if sup_r else f["tier"].upper()) + (f" [{', '.join(flags)}]" if flags else "")
        meta = [f"fingerprint `{fp}`"] + ([f"at `{where}`"] if where else []) + ([f["cwe"]] if f.get("cwe") else [])
        if det.get("preview"):
            meta.append(f"preview checker (was {str(det['preview_tier']).upper()})" if det.get("preview_tier") else "preview checker")
        if det.get("untested_hardware"):
            meta.append(f"untested hardware (was {str(det['untested_tier']).upper()})" if det.get("untested_tier") else "untested hardware")
        if len(g) > 1:
            meta.append(f"{len(g)} grouped findings")
        lines += [f'<a id="{_e(anchor)}"></a>', f"### [{badge}] `{f['kind']}` in `{f['kernel']}`", "",
                  " | ".join(meta), "", f.get("message", "")]
        if f.get("thread"):
            who = _fmt_thread(f["thread"]) + (f" and {_fmt_thread(f['other_thread'])}" if f.get("other_thread") else "")
            lines.append(f"- Witness: `{who}`")
        if f.get("address"):
            lines.append(f"- Address: `{f['address']}`")
        if isinstance(py := det.get("python"), dict) and py.get("at"):
            lines.append(f"- Python call site: `{py['at']}`")
        if (tp := _trust_parts(det.get("trust"))) is not None:
            t_bits = ([f"decider `{tp[0]}`"] if tp[0] else []) + (
                ["theorems " + ", ".join(f"`{t}`" for t in tp[1])] if tp[1] else []
            ) + (["assumptions " + ", ".join(f"`{a}` ({s})" if s else f"`{a}`" for a, s in tp[2])] if tp[2] else ["assumptions none"])
            lines.append("- Trust: " + "; ".join(t_bits))
        if src_ex := _source_excerpt(f.get("src") or "", cwd, source_root=source_root):
            lines += ["", "```metal", *(f"{'>' if flt else ' '} {no:4d} | {txt}" for no, txt, flt in src_ex), "```"]
        if air_ex := _air_excerpt(f):
            lines += ["", "```llvm", air_ex, "```"]
        if adv := ADVICE.get(f["kind"]):
            pref = "Suspect (not confirmed — verify before changing code): " if f.get("tier") == "suspect" else ""
            lines += ["", f"**What to do:** {pref}{adv}"]
        if len(g) > 1:
            sibs = g[1:]
            lines += ["", "<details>", f"<summary>{len(sibs)} other grouped finding{'s' if len(sibs) != 1 else ''}</summary>", ""] + [
                f"- `{s['kernel']}`{f' at `{sw}`' if (sw := _where(s)) else ''} (`{_fp(s)}`): {s.get('message', '')}"
                for s in sibs
            ] + ["", "</details>"]
        lines.append("")

    lines += ["## Coverage", "", "| Metric | Value | Hint |", "|---|---|---|"] + [
        f"| {_md_cell(lbl)} | {_md_cell(val)} | {_md_cell(hint)} |" for lbl, val, hint in _coverage_rows(c)
    ]
    if na_rows := _not_analysed_rows(c):
        lines += ["", "### Not analysed", "", "| Reason | Launches | What to do |", "|---|---:|---|"] + [
            f"| `{_md_cell(r)}` | {n} | {_md_cell(h)} |" for r, n, h in na_rows
        ]
    for k, hdr in (("recording", "Recording gaps"), ("recorder", "Recorder notes")):
        if c.get(k):
            lines += ["", f"### {hdr}", ""] + [f"- {x}" for x in c[k]]
    if isinstance(pna := doc.get("not_analysed"), list) and pna:
        lines += ["", "### Unanalysed launches", ""] + [
            f"- `{i.get('kernel', '?')}`: {i.get('reason') or i.get('how') or i}" if isinstance(i, dict) else f"- {i}"
            for i in pna[:30]
        ]

    diags, pf = _non_tiered(doc, diagnostics, perf)
    if diags or pf:
        lines += ["", "## Operational Diagnostics & Performance (non-tiered)", "",
                  "_Non-tiered operational facts — never assigned a bug tier and never affect exit code._", ""]
        if diags:
            lines += ["### Operational diagnostics", ""] + [f"- `{d.get('channel', 'diagnostic')}`: {d.get('summary', '')}" for d in diags] + [""]
        if pf:
            notes = pf.get("notes") or []
            lines += ["### Performance facts", ""]
            if not notes:
                lines.append("No performance notes recorded.")
            else:
                if times := [n for n in notes if n.get("kind") == "perf-time"]:
                    lines += ["| Kernel | Launches | Median (us) | Total (ms) |", "|---|---:|---:|---:|"] + [
                        f"| `{_md_cell(n.get('kernel', ''))}` | {int((q := n.get('quantity') or {}).get('launches', 0))} | "
                        f"{float(q.get('median_s', 0.0)) * 1e6:.1f} | {float(q.get('total_s', 0.0)) * 1e3:.3f} |"
                        for n in times[:20]
                    ] + [""]
                lines += [f"- `{n.get('kind', '')}` in `{n.get('kernel', '')}`: `{n.get('quantity') or {}}`"
                          for n in notes if n.get("kind") != "perf-time"][:20]
    return "\n".join(lines).rstrip() + "\n"


def render_timeline_svg(doc: dict[str, Any], *, width: int = 920) -> str:
    """Render an offline inline SVG dispatch timeline from an `airlean-findings` document."""
    tier_col = {CONFIRMED: "var(--confirmed)", DEFINITE: "var(--definite)", SUSPECT: "var(--suspect)"}
    tier_rk = {CONFIRMED: 3, DEFINITE: 2, SUSPECT: 1}
    gs, entries, arcs, seq_idx = groups(doc), [], [], {}
    for i, item in enumerate((doc.get("timeline") or doc.get("dispatches") or [])[:40]):
        if isinstance(item, dict):
            try:
                si = int(item.get("seq", i))
            except (TypeError, ValueError):
                si = i
            seq_idx[si] = len(entries)
            entries.append({"seq": si, "kernel": str(item.get("kernel") or f"seq-{si}"),
                            "tier": str(item.get("tier") or "ok").lower(), "kind": str(item.get("kind") or "dispatch"), "anchor": ""})
    for g, anchor in zip(gs, _anchor_ids(gs)):
        f, det = g[0], g[0].get("details") or {}
        tier, kind, kern = str(f.get("tier") or SUSPECT).lower(), str(f.get("kind") or "finding"), str(f.get("kernel") or "kernel")
        seqs: list[tuple[int, str]] = []
        if det.get("seq_a") is not None and det.get("seq_b") is not None:
            try:
                sa, sb = int(det["seq_a"]), int(det["seq_b"])
                seqs = [(sa, str(det.get("kernel_a") or kern)), (sb, str(det.get("kernel_b") or kern))]
                arcs.append((sa, sb, tier, anchor))
            except (TypeError, ValueError):
                pass
        elif det.get("seq") is not None:
            try:
                seqs = [(int(det["seq"]), kern)]
            except (TypeError, ValueError):
                pass
        elif isinstance(f.get("witness"), (list, tuple)) and len(f["witness"]) >= 3:
            try:
                seqs = [(int(f["witness"][2]), kern)]
            except (TypeError, ValueError):
                pass
        else:
            seqs = [(max(seq_idx, default=-1) + 1, kern)]
        for si, kn in seqs:
            if si in seq_idx:
                cur = entries[seq_idx[si]]
                if tier_rk.get(tier, 0) > tier_rk.get(cur["tier"], 0):
                    cur.update({"tier": tier, "kind": kind, "anchor": anchor})
            elif len(entries) < 40:
                seq_idx[si] = len(entries)
                entries.append({"seq": si, "kernel": kn, "tier": tier, "kind": kind, "anchor": anchor})
    if not entries:
        return ""
    entries.sort(key=lambda e: e["seq"])
    pos, n, w, px, tp, bh, gap = {e["seq"]: i for i, e in enumerate(entries)}, len(entries), max(420, int(width)), 28, (36 if arcs else 18), 26, 8
    sw = max(48, (max(120, w - 2 * px) - gap * max(0, n - 1)) // n)
    svg_w, svg_h = max(w, 2 * px + n * sw + gap * max(0, n - 1)), tp + bh + 44
    out = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {svg_w} {svg_h}" width="{svg_w}" height="{svg_h}" role="img" aria-label="Dispatch timeline">',
        f"<title>Dispatch timeline ({n} launches/events)</title>",
        f'<line x1="{px}" y1="{tp + bh + 10}" x2="{svg_w - px}" y2="{tp + bh + 10}" stroke="var(--border)" stroke-width="1.5"/>',
    ]
    for sa, sb, tier, anchor in arcs:
        if sa in pos and sb in pos and sa != sb:
            xa, xb = px + pos[sa] * (sw + gap) + sw // 2, px + pos[sb] * (sw + gap) + sw // 2
            p = f'<path d="M {xa} {tp} Q {(xa + xb) / 2.0:.1f} 6 {xb} {tp}" fill="none" stroke="{tier_col.get(tier, "var(--ok)")}" stroke-width="2" stroke-dasharray="4 3"/>'
            out.append(f'<a href="#{_e(anchor)}">{p}</a>' if anchor else p)
    for i, e in enumerate(entries):
        x, col, lbl = px + i * (sw + gap), tier_col.get(e["tier"], "var(--ok)"), e["kernel"][:max(6, sw // 7)]
        tip = f"seq {e['seq']}: {e['kernel']} ({e['kind']}, {e['tier']})"
        rect = (f'<g><title>{_e(tip)}</title>'
                f'<rect x="{x}" y="{tp}" width="{sw}" height="{bh}" rx="5" fill="{col}" fill-opacity="0.88"/>'
                f'<text x="{x + sw / 2:.1f}" y="{tp + 17}" text-anchor="middle" font-size="11" font-family="ui-monospace, Menlo, monospace" fill="#ffffff">{_e(lbl)}</text>'
                f'<text x="{x + sw / 2:.1f}" y="{tp + bh + 26}" text-anchor="middle" font-size="10" font-family="ui-monospace, Menlo, monospace" fill="var(--muted)">#{e["seq"]}</text></g>')
        out.append(f'<a href="#{_e(e["anchor"])}">{rect}</a>' if e["anchor"] else rect)
    return "\n".join([*out, "</svg>"])


def html_report(
    doc: dict[str, Any], *, diagnostics: list[dict[str, Any]] | None = None,
    perf: dict[str, Any] | None = None, source_root: str | Path | None = None,
) -> str:
    """Render a self-contained single-file HTML5 report (zero external resources)."""
    gs, c, env = groups(doc), doc.get("coverage") or {}, doc.get("environment") or {}
    anchors, cnt = _anchor_ids(gs), _tier_counts_via_lean(doc)
    cwd = doc.get("cwd") or (str(source_root) if source_root is not None else ".")
    ver, code, kinds = _e(doc.get("airlean_version", "?")), int(doc.get("exit_code", 0)), sorted({str(g[0]["kind"]) for g in gs})
    hw_label, doc_untested = _hw_profile_label(doc)

    parts = [
        "<!DOCTYPE html>", '<html lang="en">', "<head>", '<meta charset="utf-8">',
        '<meta name="viewport" content="width=device-width, initial-scale=1">',
        f"<title>AIRLean Report (v{ver}, exit {code})</title>", f"<style>\n{_CSS}\n</style>", "</head>", "<body>",
        "<h1>AIRLean Report</h1>",
        f'<div class="meta">AIRLean {ver} &middot; exit code <code>{code}</code>'
        + (f" &middot; {_e(env.get('gpu'))}" if env.get("gpu") else "")
        + (f" &middot; macOS {_e(env.get('macos'))} ({_e(env.get('macos_build'))})" if env.get("macos") else "")
        + (f" &middot; profile <code>{_e(hw_label)}</code>" if hw_label else "") + "</div>",
        '<div class="cards">',
        f'<div class="card"><div class="label">Confirmed</div><div class="value" style="color:var(--confirmed)">{cnt[CONFIRMED]}</div></div>',
        f'<div class="card"><div class="label">Definite</div><div class="value" style="color:var(--definite)">{cnt[DEFINITE]}</div></div>',
        f'<div class="card"><div class="label">Suspect</div><div class="value" style="color:var(--suspect)">{cnt[SUSPECT]}</div></div>',
        f'<div class="card"><div class="label">Suppressed</div><div class="value">{cnt["suppressed"]}</div></div>',
        f'<div class="card" title="Launches where every threadgroup was analysed with exact inputs">'
        f'<div class="label">Full Coverage</div><div class="value">{int(c.get("full", 0))}/{int(c.get("launches", 0))}</div></div>',
        "</div>",
    ]
    if doc_untested:
        parts.append('<div class="note"><strong>Untested hardware:</strong> This GPU/macOS build is outside '
                     "validated hardware profiles; findings relying on hardware-measured rules are capped at SUSPECT.</div>")
    if doc.get("notes"):
        parts += ["<h2>Run Notes</h2>", *(f'<div class="note">{_e(n)}</div>' for n in doc["notes"])]
    if tl := render_timeline_svg(doc):
        parts += ["<h2>Dispatch Timeline</h2>", f'<div class="timeline">\n{tl}\n</div>']

    parts.append("<h2>Findings</h2>")
    if gs:
        opts = "".join(f'<option value="{_e(k)}">{_e(k)}</option>' for k in kinds)
        parts.append(
            '<div class="toolbar" role="region" aria-label="Filter findings">'
            '<label><input type="checkbox" name="filter-tier" value="confirmed" checked> Confirmed</label>'
            '<label><input type="checkbox" name="filter-tier" value="definite" checked> Definite</label>'
            '<label><input type="checkbox" name="filter-tier" value="suspect" checked> Suspect</label>'
            '<label><input type="checkbox" id="filter-suppressed" checked> Suppressed</label>'
            f'<select id="filter-kind" aria-label="Filter by rule"><option value="">All rules</option>{opts}</select>'
            '<input type="search" id="filter-search" placeholder="Search kernel, rule, message, fingerprint..." aria-label="Search findings">'
            f'<span class="count" id="filter-count">Showing {len(gs)} of {len(gs)} groups</span></div>'
        )
    else:
        parts.append("<p>No findings reported.</p>")

    for g, anchor in zip(gs, anchors):
        f, tier, sup_r, fp, where, det = g[0], str(g[0]["tier"]).lower(), _suppressed(g[0]), _fp(g[0]), _where(g[0]), g[0].get("details") or {}
        tp = _trust_parts(det.get("trust"))
        t_terms = (tp[0], *tp[1], *(a for a, _ in tp[2])) if tp else ()
        sblob = " ".join(str(x) for x in (
            f["kind"], f["kernel"], f.get("message", ""), fp, where, det.get("owner", ""),
            "preview" if det.get("preview") else "", "untested_hardware" if det.get("untested_hardware") else "",
            *t_terms, *(s.get("kernel", "") for s in g[1:]),
        ) if x).lower()
        badges = (
            (f'<span class="badge badge-cwe">{_e(f["cwe"])}</span>' if f.get("cwe") else "")
            + ('<span class="badge badge-preview">PREVIEW</span>' if det.get("preview") else "")
            + ('<span class="badge badge-untested">UNTESTED HARDWARE</span>' if det.get("untested_hardware") else "")
            + (f' <span class="kv">(suppressed: {_e(sup_r)})</span>' if sup_r else "")
        )
        oa = " open" if tier in (CONFIRMED, DEFINITE) and not sup_r else ""
        parts += [
            f'<details class="finding" id="{_e(anchor)}" data-tier="{_e(tier)}" data-kind="{_e(f["kind"])}" '
            f'data-fingerprint="{_e(fp)}" data-suppressed="{"1" if sup_r else "0"}" data-search="{_e(sblob)}"{oa}>',
            f'<summary><span class="badge badge-{_e(tier)}">{_e(tier.upper())}</span> '
            f'<code>{_e(f["kind"])}</code> in <code>{_e(f["kernel"])}</code>{badges}'
            f'<a class="anchor" href="#{_e(anchor)}" title="Permalink to fingerprint {_e(fp)}">#{_e(fp[:8])}</a></summary>',
            '<div class="body">', f'<p class="msg">{_e(f.get("message", ""))}</p>',
        ]
        kv = [f'fingerprint <a href="#{_e(anchor)}"><code>{_e(fp)}</code></a>']
        if where:
            kv.append(f"location <code>{_e(where)}</code>")
        if len(g) > 1:
            kv.append(f"{len(g)} grouped findings")
        if det.get("owner"):
            kv.append(f"owner <code>{_e(det['owner'])}</code>")
        parts.append('<div class="kv">' + " &middot; ".join(kv) + "</div>")
        if det.get("preview"):
            pts = f" (capped from {_e(str(det['preview_tier']).upper())})" if det.get("preview_tier") else ""
            parts.append(f'<div class="kv"><strong>Preview checker:</strong> Finding from a preview rule{pts}.</div>')
        if det.get("untested_hardware"):
            uts = f" (capped from {_e(str(det['untested_tier']).upper())})" if det.get("untested_tier") else ""
            parts.append(f'<div class="kv"><strong>Untested hardware:</strong> Hardware/macOS build is outside validated profiles{uts}.</div>')
        if f.get("thread"):
            who = _fmt_thread(f["thread"]) + (f" and {_fmt_thread(f['other_thread'])}" if f.get("other_thread") else "")
            parts.append(f'<div class="kv">witness: <code>{_e(who)}</code></div>')
        if f.get("address"):
            parts.append(f'<div class="kv">address: <code>{_e(f["address"])}</code></div>')
        if isinstance(py := det.get("python"), dict) and py.get("at"):
            parts.append(f'<div class="kv">python: <code>{_e(py["at"])}</code></div>')
        if tp is not None:
            th = ([f"decider <code>{_e(tp[0])}</code>"] if tp[0] else []) + (
                ["theorems " + ", ".join(f"<code>{_e(t)}</code>" for t in tp[1])] if tp[1] else []
            ) + (["assumptions " + ", ".join(f"<code>{_e(a)}</code> ({_e(s)})" if s else f"<code>{_e(a)}</code>" for a, s in tp[2])] if tp[2] else ["assumptions none"])
            parts.append('<div class="kv trust"><strong>Trust:</strong> ' + " &middot; ".join(th) + "</div>")
        if src_ex := _source_excerpt(f.get("src") or "", cwd, source_root=source_root):
            cl = [f'<span class="fault-line">{no:4d} | {_e(t)}</span>' if flt else f"{no:4d} | {_e(t)}" for no, t, flt in src_ex]
            parts.append('<pre class="code">' + "\n".join(cl) + "</pre>")
        if air_ex := _air_excerpt(f):
            parts.append(f'<pre class="code">{_e(air_ex)}</pre>')
        if adv := ADVICE.get(f["kind"]):
            pref = "Suspect (not confirmed — verify before changing code): " if f.get("tier") == "suspect" else ""
            parts.append(f'<p class="kv"><strong>What to do:</strong> {_e(pref + adv)}</p>')
        if len(g) > 1:
            sibs = g[1:]
            parts += [
                f'<details class="siblings"><summary>{len(sibs)} other grouped finding{"s" if len(sibs) != 1 else ""}</summary><ul>',
                *(f'<li><code>{_e(s["kernel"])}</code>{f" at <code>{_e(sw)}</code>" if (sw := _where(s)) else ""} '
                  f'(<code>{_e(_fp(s))}</code>): {_e(s.get("message", ""))}</li>' for s in sibs),
                "</ul></details>",
            ]
        parts.append("</div></details>")

    parts += [
        "<h2>Coverage</h2>", "<table><thead><tr><th>Metric</th><th>Value</th><th>What to do</th></tr></thead><tbody>",
        *(f'<tr><th>{_e(lbl)}</th><td>{_e(val)}</td><td class="hint">{_e(h)}</td></tr>' for lbl, val, h in _coverage_rows(c)),
        *(f'<tr><th>Not analysed: <code>{_e(r)}</code></th><td>{n}</td><td class="hint">{_e(h)}</td></tr>' for r, n, h in _not_analysed_rows(c)),
        *(f'<tr><th>Recording gap</th><td colspan="2">{_e(g)}</td></tr>' for g in (c.get("recording") or [])),
        *(f'<tr><th>Recorder note</th><td colspan="2">{_e(n)}</td></tr>' for n in (c.get("recorder") or [])),
        "</tbody></table>",
    ]
    if isinstance(pna := doc.get("not_analysed"), list) and pna:
        parts += [
            f'<details class="siblings"><summary>Unanalysed launches ({len(pna)})</summary><ul>',
            *(f'<li><code>{_e(i.get("kernel", "?"))}</code>: {_e(i.get("reason") or i.get("how") or i)}</li>'
              if isinstance(i, dict) else f"<li>{_e(i)}</li>" for i in pna[:30]),
            "</ul></details>",
        ]

    diags, pf = _non_tiered(doc, diagnostics, perf)
    if diags or pf:
        parts += ["<h2>Operational Diagnostics &amp; Performance (non-tiered)</h2>",
                  '<p class="kv">Non-tiered operational facts &mdash; never assigned a bug tier and never affect exit code.</p>']
        if diags:
            parts += ["<table><thead><tr><th>Channel</th><th>Summary</th></tr></thead><tbody>",
                      *(f"<tr><td><code>{_e(d.get('channel', 'diagnostic'))}</code></td><td>{_e(d.get('summary', ''))}</td></tr>" for d in diags),
                      "</tbody></table>"]
        if pf:
            notes = pf.get("notes") or []
            if times := [n for n in notes if n.get("kind") == "perf-time"]:
                parts += ["<table><thead><tr><th>Kernel</th><th>Launches</th><th>Median (us)</th><th>Total (ms)</th></tr></thead><tbody>",
                          *(f"<tr><td><code>{_e(n.get('kernel', ''))}</code></td><td>{int((q := n.get('quantity') or {}).get('launches', 0))}</td>"
                            f"<td>{float(q.get('median_s', 0.0)) * 1e6:.1f}</td><td>{float(q.get('total_s', 0.0)) * 1e3:.3f}</td></tr>"
                            for n in times[:20]), "</tbody></table>"]
            if others := [n for n in notes if n.get("kind") != "perf-time"]:
                parts += ["<table><thead><tr><th>Kind</th><th>Kernel</th><th>Quantity</th></tr></thead><tbody>",
                          *(f"<tr><td><code>{_e(n.get('kind', ''))}</code></td><td><code>{_e(n.get('kernel', ''))}</code></td>"
                            f"<td><code>{_e(n.get('quantity') or {})}</code></td></tr>" for n in others[:20]), "</tbody></table>"]
    if gs:
        parts.append(f"<script>\n{_FILTER_JS}\n</script>")
    return "\n".join([*parts, "</body>", "</html>", ""])
