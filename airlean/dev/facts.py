"""`airlean dev facts`: a facts sheet for one report group of BUGS.md rows.

Facts only, in Markdown: the machine, and for each bug its BUGS.md row, the names in
backticks of its "What" cell, its repro, and the runs `airlean dev versions` saved (versions,
result, observed and expected values, the end of the output). Nothing here runs the GPU.
"""
from __future__ import annotations

import json
import os
import re
from pathlib import Path

from airlean.dev import versions
from airlean.errors import UsageError
from airlean.paths import REPO

OUTPUT_LINES = 60       # output lines shown per run (the end)


def _cell(text: str) -> str:
    return str(text).replace("|", "\\|").replace("\n", " ")


def _value(lines: list, tag: str) -> str:
    return next((ln[len(tag):] for ln in reversed(lines) if ln.startswith(tag)), "")


def runs_of(bug: str, rows: dict) -> tuple[Path | None, list]:
    """(repro, saved runs) of a BUGS.md id; (None, []) when it links no repro."""
    try:
        repro = versions.find_repro(bug, rows)
    except UsageError:
        return None, []
    f = versions.saved(repro)
    return repro, list(json.loads(f.read_text()).values()) if f.exists() else []


def sheet(ids: list, rows: dict, env: dict, runs: dict) -> str:
    """The sheet. runs: {id: (repro path or None, [saved run, ...])}."""
    from airlean.cli.formatting import tidy
    out = [f"# Facts: {', '.join(ids)}", "", "## Machine", ""]
    out += [f"- {k}: {env.get(k)}" for k in ("gpu", "machine", "macos", "macos_build", "metal_compiler", "xcode")]
    for bug in ids:
        row = rows[bug]
        out += ["", f"## {bug}", "", "| BUGS.md field | Value |", "|---|---|",
                f"| section | {row['section']} |"]
        out += [f"| {k} | {v} |" for k, v in row["fields"].items() if k != "#"]
        names = sorted(set(re.findall(r"`([^`]+)`", row["fields"].get("What", ""))))
        out += ["", "Names in the row: " + (", ".join(f"`{n}`" for n in names) or "none")]
        bugs_repo = os.environ.get("AIRLEAN_BUGS_REPO")
        if row["triage"] and not bugs_repo:
            from airlean.errors import UsageError
            raise UsageError(f"{bug}: set AIRLEAN_BUGS_REPO to your clone of qwopqwop200/AIRLean-bugs")
        triage_root = Path(bugs_repo) if bugs_repo else REPO
        for t in row["triage"]:
            files = sorted(f.name for f in (triage_root / t).glob("*") if f.is_file())
            folder = triage_root / t
            label = str(folder.relative_to(REPO)) if folder.is_relative_to(REPO) else t
            out += ["", f"Triage folder `{label}/`: " + (", ".join(f"`{f}`" for f in files) or "missing")]
        repro, saved = runs[bug]
        if repro is None:
            out += ["", "Repro: no repro.py, so no saved runs"]
            continue
        rel = repro.relative_to(REPO) if repro.is_relative_to(REPO) else repro
        out += ["", f"Repro: `{rel}` (exit 1 reproduced, 0 not reproduced, 2 cannot run)", ""]
        if not saved:
            out += [f"Runs: none saved (`airlean dev versions {bug}`)"]
            continue
        out += ["| venv | versions | date | exit | result | observed | expected |", "|---|---|---|---|---|---|---|"]
        out += [f"| {Path(r['venv']).name} | {_cell(r['versions'])} | {r['date']} | {r['exit']} | {r['result']} | "
                f"{_cell(_value(r['output'], 'observed: ') or r['reason'])} | {_cell(_value(r['output'], 'expected: '))} |"
                for r in saved]
        for r in saved:
            out += ["", f"Output, {Path(r['venv']).name} ({r['versions']}), last {OUTPUT_LINES} lines:", "",
                    "```text", *(tidy(ln) for ln in r["output"][-OUTPUT_LINES:]), "```"]
    return "\n".join(out) + "\n"


def main(ids: list, out: str | None = None) -> int:
    from airlean.cli.formatting import host_environment
    rows = versions.bug_rows()
    unknown = [i for i in ids if i not in rows]
    if unknown:
        raise UsageError(f"not a BUGS.md id: {', '.join(unknown)}")
    text = sheet(ids, rows, host_environment(), {i: runs_of(i, rows) for i in ids})
    if out:
        Path(out).parent.mkdir(parents=True, exist_ok=True)
        Path(out).write_text(text)
        print(f"wrote {out}")
    else:
        print(text, end="")
    return 0
