"""Self-contained Markdown and single-file HTML reports from a saved findings document
(`airlean report FINDINGS.json --format html:report.html --format markdown:report.md`).

Zero external assets (no external CSS, JS, fonts, or images): works completely offline.
"""
from __future__ import annotations

import html
import os
import re
from pathlib import Path
from typing import Any

from .dispatch import CONFIRMED, DEFINITE, SUSPECT
from .findings import ADVICE
from .output import _fp, _suppressed, _where, groups

_SRC_LINE = re.compile(r"^(?P<path>[^:\n]+):(?P<line>\d+)$")


def _source_excerpt(src: str, cwd: str, context: int = 3) -> list[tuple[int, str, bool]] | None:
    """Return `[(lineno, text, is_fault_line), ...]` around `src` (`path:line`) if readable."""
    m = _SRC_LINE.fullmatch((src or "").strip())
    if not m:
        return None
    raw_path = os.path.expanduser(m["path"])
    p = Path(raw_path)
    if not p.is_absolute():
        base = Path(os.path.expanduser(cwd or "."))
        p = base / p
    if not p.is_file():
        return None
    try:
        lines = p.read_text(encoding="utf-8", errors="replace").splitlines()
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
) -> str:
    """Render a standalone Markdown report from a schema-v1 `airlean-findings` document."""
    gs = groups(doc)
    cnt, sup = _counts(gs)
    c = doc.get("coverage") or {}
    env = doc.get("environment") or {}
    cwd = doc.get("cwd", ".")

    lines = [
        f"# AIRLean Report (v{doc.get('airlean_version', '?')})",
        "",
        f"- **Exit code**: `{doc.get('exit_code', 0)}`",
        f"- **Findings**: {cnt[CONFIRMED]} CONFIRMED, {cnt[DEFINITE]} DEFINITE, {cnt[SUSPECT]} SUSPECT ({sup} suppressed)",
        f"- **Coverage**: {c.get('full', 0)} of {c.get('launches', 0)} launches analysed with exact inputs",
    ]
    if env.get("gpu") or env.get("macos"):
        lines.append(
            f"- **Environment**: {env.get('gpu') or 'unknown GPU'}, macOS {env.get('macos') or '?'} "
            f"({env.get('macos_build') or '?'}), Python {env.get('python') or '?'}"
        )
    if doc.get("notes"):
        lines += ["", "## Notes", ""] + [f"- {n}" for n in doc["notes"]]

    lines += ["", "## Findings", ""]
    if not gs:
        lines.append("No findings.")
    for g in gs:
        f = g[0]
        tier = f["tier"].upper()
        sup_reason = _suppressed(f)
        badge = f"{tier} (suppressed: {sup_reason})" if sup_reason else tier
        where = _where(f)
        fp = _fp(f)
        cwe = f.get("cwe")
        lines.append(f"### [{badge}] `{f['kind']}` in `{f['kernel']}`")
        lines.append("")
        meta = [f"fingerprint `{fp}`"]
        if where:
            meta.append(f"at `{where}`")
        if cwe:
            meta.append(cwe)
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
        py = (f.get("details") or {}).get("python")
        if isinstance(py, dict) and py.get("at"):
            lines.append(f"- Python call site: `{py['at']}`")
        src_ex = _source_excerpt(f.get("src") or "", cwd)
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
            lines += ["", f"**What to do:** {adv}"]
        lines.append("")

    lines += [
        "## Coverage",
        "",
        "| Metric | Value |",
        "|---|---|",
        f"| Launches recorded | {c.get('launches', 0)} |",
        f"| Every threadgroup, exact inputs | {c.get('full', 0)} |",
        f"| Generated inputs | {c.get('generated_inputs', 0)} |",
        f"| Represented | {c.get('represented', 0)} |",
        f"| Inter-dispatch | {c.get('inter_dispatch', '')} |",
        f"| GPU validation | {c.get('gpu_validation', '')} |",
    ]
    na = c.get("not_analysed") or {}
    if na:
        lines += ["", "### Not analysed", ""]
        for reason, count in sorted(na.items()):
            lines.append(f"- `{reason}`: {count}")
    if c.get("recording"):
        lines += ["", "### Recording gaps", ""]
        for gap in c["recording"]:
            lines.append(f"- {gap}")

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
                            f"| `{n.get('kernel', '')}` | {int(q.get('launches', 0))} | "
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
}
@media (prefers-color-scheme: dark) {
  :root {
    --bg: #0d1117; --fg: #e6edf3; --muted: #8b949e; --border: #30363d; --card: #161b22;
    --code-bg: #161b22; --fault-bg: #3d161b; --fault-border: #f85149;
    --confirmed: #f85149; --definite: #f0883e; --suspect: #58a6ff; --ok: #3fb950;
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
.badge { display: inline-block; font-size: 0.75rem; font-weight: 700; padding: 2px 8px; border-radius: 999px; color: #fff; vertical-align: middle; }
.badge-confirmed { background: var(--confirmed); }
.badge-definite { background: var(--definite); }
.badge-suspect { background: var(--suspect); }
.badge-cwe { background: var(--muted); font-weight: 600; margin-left: 6px; }
details.finding { border: 1px solid var(--border); border-radius: 8px; margin: 12px 0; background: var(--card); overflow: hidden; }
details.finding summary { cursor: pointer; padding: 12px 14px; font-weight: 600; list-style: none; }
details.finding .body { padding: 0 14px 14px; border-top: 1px solid var(--border); background: var(--bg); }
.msg { margin: 10px 0; }
.kv { font-size: 0.88rem; color: var(--muted); margin: 4px 0; }
pre.code { background: var(--code-bg); border: 1px solid var(--border); border-radius: 6px; padding: 10px 12px; overflow-x: auto; font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.84rem; margin: 10px 0; }
.fault-line { display: block; background: var(--fault-bg); border-left: 3px solid var(--fault-border); padding-left: 6px; margin-left: -9px; }
table { width: 100%; border-collapse: collapse; margin: 10px 0; font-size: 0.9rem; }
th, td { border: 1px solid var(--border); padding: 7px 10px; text-align: left; }
th { background: var(--card); }
.note { border-left: 4px solid var(--definite); background: var(--card); padding: 8px 12px; margin: 8px 0; border-radius: 4px; }
""".strip()


def _e(x: Any) -> str:
    return html.escape("" if x is None else str(x), quote=True)


def html_report(
    doc: dict[str, Any],
    *,
    diagnostics: list[dict[str, Any]] | None = None,
    perf: dict[str, Any] | None = None,
) -> str:
    """Render a self-contained single-file HTML5 report (zero external resources)."""
    gs = groups(doc)
    cnt, sup = _counts(gs)
    c = doc.get("coverage") or {}
    env = doc.get("environment") or {}
    cwd = doc.get("cwd", ".")
    ver = _e(doc.get("airlean_version", "?"))
    code = int(doc.get("exit_code", 0))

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
            + "</div>"
        ),
        '<div class="cards">',
        f'<div class="card"><div class="label">Confirmed</div><div class="value" style="color:var(--confirmed)">{cnt[CONFIRMED]}</div></div>',
        f'<div class="card"><div class="label">Definite</div><div class="value" style="color:var(--definite)">{cnt[DEFINITE]}</div></div>',
        f'<div class="card"><div class="label">Suspect</div><div class="value" style="color:var(--suspect)">{cnt[SUSPECT]}</div></div>',
        f'<div class="card"><div class="label">Suppressed</div><div class="value">{sup}</div></div>',
        f'<div class="card"><div class="label">Exact Coverage</div><div class="value">{int(c.get("full", 0))}/{int(c.get("launches", 0))}</div></div>',
        "</div>",
    ]

    if doc.get("notes"):
        parts.append("<h2>Run Notes</h2>")
        for n in doc["notes"]:
            parts.append(f'<div class="note">{_e(n)}</div>')

    parts.append("<h2>Findings</h2>")
    if not gs:
        parts.append("<p>No findings reported.</p>")
    for g in gs:
        f = g[0]
        tier = str(f["tier"]).lower()
        sup_reason = _suppressed(f)
        fp = _fp(f)
        where = _where(f)
        cwe_html = f'<span class="badge badge-cwe">{_e(f["cwe"])}</span>' if f.get("cwe") else ""
        sup_html = f' <span class="kv">(suppressed: {_e(sup_reason)})</span>' if sup_reason else ""
        open_attr = " open" if tier in (CONFIRMED, DEFINITE) and not sup_reason else ""
        parts.append(f'<details class="finding"{open_attr}>')
        parts.append(
            f'<summary><span class="badge badge-{_e(tier)}">{_e(tier.upper())}</span> '
            f'<code>{_e(f["kind"])}</code> in <code>{_e(f["kernel"])}</code>{cwe_html}{sup_html}</summary>'
        )
        parts.append('<div class="body">')
        parts.append(f'<p class="msg">{_e(f.get("message", ""))}</p>')
        kv_bits = [f"fingerprint <code>{_e(fp)}</code>"]
        if where:
            kv_bits.append(f"location <code>{_e(where)}</code>")
        if len(g) > 1:
            kv_bits.append(f"{len(g)} grouped findings")
        det = f.get("details") or {}
        if det.get("owner"):
            kv_bits.append(f"owner <code>{_e(det['owner'])}</code>")
        parts.append('<div class="kv">' + " &middot; ".join(kv_bits) + "</div>")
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

        src_ex = _source_excerpt(f.get("src") or "", cwd)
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
            parts.append(f'<p class="kv"><strong>What to do:</strong> {_e(adv)}</p>')
        parts.append("</div></details>")

    parts.append("<h2>Coverage</h2>")
    parts.append("<table><tbody>")
    cov_rows = [
        ("Launches recorded", c.get("launches", 0)),
        ("Every threadgroup analysed with exact inputs", c.get("full", 0)),
        ("Generated inputs", c.get("generated_inputs", 0)),
        ("Represented", c.get("represented", 0)),
        ("Inter-dispatch", c.get("inter_dispatch", "")),
        ("GPU validation", c.get("gpu_validation", "")),
    ]
    for label, val in cov_rows:
        parts.append(f"<tr><th>{_e(label)}</th><td>{_e(val)}</td></tr>")
    for reason, count in sorted((c.get("not_analysed") or {}).items()):
        parts.append(f"<tr><th>Not analysed: <code>{_e(reason)}</code></th><td>{_e(count)}</td></tr>")
    for gap in (c.get("recording") or []):
        parts.append(f"<tr><th>Recording gap</th><td>{_e(gap)}</td></tr>")
    parts.append("</tbody></table>")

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

    parts += ["</body>", "</html>", ""]
    return "\n".join(parts)
