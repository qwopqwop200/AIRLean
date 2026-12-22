"""`airlean dev hunt report`: one static HTML page from the observation database.

out/results/hunt/index.html: the builds and the disk they use, the fix-verification matrix (BUGS.md
id x build), the latest version-differential changes and the run history. No script, no external
resource. The page names unreported bugs: it is private and is never published as it is.
"""
from __future__ import annotations

import html
import json
import time

from airlean.hunt import builds as B
from airlean.hunt import store
from airlean.hunt.verify import suggestion
from airlean.paths import results

STYLE = ("body{font:13px -apple-system,sans-serif;margin:2em}table{border-collapse:collapse;margin:1em 0}"
         "td,th{border:1px solid #ccc;padding:3px 6px;text-align:left;vertical-align:top}"
         ".reproduced{background:#f6d5d5}.not{background:#d5f0d8}.other{background:#f3eccd}")


class _RawCell:
    """Intentional pre-rendered `<td>...</td>` cell (not escaped again by `_table`)."""
    __slots__ = ("html",)

    def __init__(self, raw: str):
        self.html = raw


def _table(head, rows) -> str:
    h = "".join(f"<th>{html.escape(str(x))}</th>" for x in head)
    body = "".join(
        "<tr>" + "".join(c.html if isinstance(c, _RawCell) else f"<td>{html.escape(str(c))}</td>"
                         for c in r) + "</tr>"
        for r in rows
    )
    return f"<table><tr>{h}</tr>{body}</table>"


def _cell(status: str, title: str) -> _RawCell:
    cls = "reproduced" if status == "reproduced" else "not" if status == "not reproduced" else "other"
    return _RawCell(f'<td class="{cls}" title="{html.escape(title)}">{html.escape(status)}</td>')


def write(db=None) -> str:
    con = store.connect(db)
    on_disk = {b["id"]: b for b in B.builds()}
    known = {r["id"]: json.loads(r["manifest"]) for r in con.execute("SELECT * FROM builds")}
    known.update(on_disk)
    used = B.disk_usage(B.ROOT) if B.ROOT.is_dir() else 0
    parts = [f"<h1>AIRLean hunt</h1><p>Private: this page names unreported bugs. Generated "
             f"{time.strftime('%Y-%m-%d %H:%M')}. Builds use {used / 2 ** 30:.2f} GiB of "
             f"{B.budget() / 2 ** 30:.1f} GiB (${B.BUDGET_ENV}).</p>", "<h2>Builds</h2>"]
    parts.append(_table(["build", "channel", "commit", "created", "macOS build", "metallibs", "on disk"],
                        [(b["id"], b.get("channel", ""), b.get("commit", "")[:12], b.get("created", ""),
                          b.get("macos_build", ""), len(b.get("metallibs", {})),
                          f"{B.disk_usage(B.venv(b)) / 2 ** 20:.0f} MiB" if i in on_disk else "evicted")
                         for i, b in sorted(known.items(), key=lambda x: (x[1]["lib"], B.version_key(x[1]["version"])))]))

    obs = store.latest(con, "verify")
    cols = sorted({o["build"] for o in obs}, key=lambda i: (known.get(i, {}).get("lib", ""),
                                                            B.version_key(known.get(i, {}).get("version", "0"))))
    by = {}
    for o in obs:
        by.setdefault(o["subject"], {})[o["build"]] = o
    rows = []
    for subj in sorted(by, key=lambda s: (s[0], int("".join(filter(str.isdigit, s)) or 0))):
        cells = [by[subj].get(c) for c in cols]
        tools = {(o["airlean"], o["macos_build"]) for o in cells if o}
        lib = next((known[c]["lib"] for c in cols if c in known and by[subj].get(c)), "")
        note = suggestion(con, subj, lib) if lib else ""
        if len(tools) > 1:
            note = (note + "; " if note else "") + "AIRLean commit or macOS differ between these runs"
        rows.append([subj] + [_cell(o["status"], f"{o['detail']} | {o['at']} | load {o['load']}") if o else ""
                              for o in cells] + [note])
    parts += ["<h2>Fix verification (BUGS.md section A repros)</h2>", _table(["id", *cols, "note"], rows)]

    diffs = con.execute("SELECT o.*, r.args FROM observations o JOIN runs r ON o.run = r.id "
                        "WHERE r.kind IN ('diff', 'target-diff') ORDER BY o.rowid DESC LIMIT 300").fetchall()
    parts += ["<h2>Version differential (latest 300 changes; leads, not findings)</h2>",
              _table(["build", "case", "change", "detail", "at"],
                     [(d["build"], d["subject"], d["status"], d["detail"], d["at"]) for d in diffs])]
    runs = con.execute("SELECT * FROM runs ORDER BY id DESC LIMIT 50").fetchall()
    parts += ["<h2>Runs</h2>", _table(["run", "kind", "started", "AIRLean", "macOS build", "arguments"],
                                      [(r["id"], r["kind"], r["started"], r["airlean"], r["macos_build"], r["args"])
                                       for r in runs])]
    out = results("hunt", "index.html")
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(f"<!DOCTYPE html><html><head><meta charset='utf-8'><title>AIRLean hunt (private)</title>"
                   f"<style>{STYLE}</style></head><body>{''.join(parts)}</body></html>\n")
    return str(out)

