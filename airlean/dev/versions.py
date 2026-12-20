"""`airlean dev versions`: run one triage repro under several interpreters.

Every triage/*/repro.py exits 1 (reproduced), 0 (not reproduced) or 2 (cannot run), through
airlean/dev/repro_contract.py. This runs one repro in each venv (default: .venv and out/venvs/*),
one at a time, and prints a table: venv, library versions, result. Each run's output is kept in
out/results/versions/<triage folder>.json (the latest run per venv), which `airlean dev facts` reads.
"""
from __future__ import annotations

import contextlib
import datetime
import json
import os
import re
import signal
import subprocess
import tempfile
from pathlib import Path

from airlean.errors import TOOL, ToolError, UsageError
from airlean.paths import MAIN, REPO, VENVS, require_checkout, results

RESULT = {1: "reproduced", 0: "not reproduced", 2: "cannot run"}
LIBS = ("mlx", "torch", "tinygrad", "pyobjc-framework-Metal")
KEEP_LINES = 200                # output lines kept per run (the end of the output)
_ID = re.compile(r"\| ([A-Z]+\d+) \|")
_TRIAGE = re.compile(
    r"\]\((?:(?:\.\./)?triage/|https://github\.com/qwopqwop200/AIRLean-bugs/(?:tree|blob)/main/)([\w.-]+)/?(?:repro\.py)?\)"
)
_CELL = re.compile(r"(?<!\\)\|")


def bug_rows(path: Path = REPO / "BUGS.md") -> dict:
    """{id: {"section": "A", "fields": {column: cell}, "triage": [folder, ...]}} for every table
    row of BUGS.md whose first cell is an id (N11, K1, O1 ...). The section is the first row's;
    the fields are the first row's plus the new columns of later rows (the re-check table);
    the triage folders come from every row that links one."""
    if path == REPO / "BUGS.md":
        require_checkout("airlean dev versions/facts/hunt")
    rows, section, header = {}, "", []
    for line in path.read_text().splitlines():
        if line.startswith("## "):
            section = line[3:].split(".")[0]
        elif line.startswith("| #"):
            header = [c.strip() for c in _CELL.split(line)[1:-1]]
        m = _ID.match(line)
        if not m:
            continue
        row = rows.setdefault(m.group(1), {"section": section, "triage": [], "fields": {}})
        for k, v in zip(header, _CELL.split(line)[1:-1]):
            row["fields"].setdefault(k, v.strip())
        row["triage"] += [t for t in _TRIAGE.findall(line) if t not in row["triage"]]
    return rows


def find_repro(arg: str, rows: dict | None = None) -> Path:
    """The repro.py named by `arg`: a file, a triage folder, or a BUGS.md id."""
    p = Path(arg)
    if p.is_dir():
        p = p / "repro.py"
    if p.is_file():
        return p.resolve()
    rows = bug_rows() if rows is None else rows
    if arg not in rows:
        raise UsageError(f"{arg}: not a repro.py, a triage folder or a BUGS.md id")
    bugs_repo = os.environ.get("AIRLEAN_BUGS_REPO")
    if not bugs_repo:
        raise UsageError(f"{arg}: set AIRLEAN_BUGS_REPO to your clone of qwopqwop200/AIRLean-bugs")
    triage_root = Path(bugs_repo)
    found = [triage_root / t / "repro.py" for t in rows[arg]["triage"]]
    found = [f for f in found if f.is_file()]
    if not found:
        raise UsageError(f"{arg}: BUGS.md links no triage folder with a repro.py")
    return found[0]


def venvs(given=None) -> list[Path]:
    """The venv folders to run in: `given`, or .venv and every out/venvs/* with bin/python."""
    if given:
        out = [Path(v) for v in given]
        bad = [str(v) for v in out if not (v / "bin" / "python").exists()]
        if bad:
            raise UsageError(f"no bin/python in {', '.join(bad)}")
        return out
    cands = [MAIN / ".venv"] + (sorted(VENVS.iterdir()) if VENVS.is_dir() else [])
    return [v for v in cands if (v / "bin" / "python").exists()]


def library_versions(python: Path) -> str:
    """'mlx 0.32.5, torch 2.15.0' for the libraries of LIBS installed in `python`'s environment."""
    code = ("import importlib.metadata as m\nfor n in %r:\n    try: print(n, m.version(n))\n"
            "    except m.PackageNotFoundError: pass" % (LIBS,))
    try:
        out = subprocess.run([str(python), "-c", code], capture_output=True, text=True, timeout=60).stdout
    except (OSError, subprocess.TimeoutExpired):
        return "?"
    return ", ".join(out.split("\n")[:-1]).replace("pyobjc-framework-Metal", "pyobjc-Metal") or "none"


def run(repro: Path, venv: Path, timeout: float) -> dict:
    """Run `repro` with `venv`'s Python in a temporary folder (also its TMPDIR, so caches such as
    Inductor's are deleted with it). The result: exit status, its meaning, the reason line."""
    python = venv / "bin" / "python"
    with tempfile.TemporaryDirectory(prefix="airlean-versions-") as tmp:
        env = dict(os.environ, TMPDIR=tmp)
        prev_pp = env.get("PYTHONPATH", "")
        env["PYTHONPATH"] = f"{REPO}{os.pathsep}{prev_pp}" if prev_pp else str(REPO)
        p = subprocess.Popen([str(python), str(repro)], cwd=tmp, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                             errors="replace", start_new_session=True)
        try:
            out, _ = p.communicate(timeout=timeout)
            code = p.returncode
        except subprocess.TimeoutExpired:
            with contextlib.suppress(ProcessLookupError, PermissionError):
                os.killpg(p.pid, signal.SIGKILL)       # the repro's case processes too
            out, _ = p.communicate()
            code = None
    lines = out.splitlines()
    tag = "CANNOT RUN: " if code == 2 else "observed: "
    reason = next((ln[len(tag):] for ln in reversed(lines) if ln.startswith(tag)), "")
    result = (f"timed out after {timeout:g} s" if code is None else RESULT[code] if code in RESULT
              else f"broke the exit contract (exit {code})")
    return {"venv": str(venv), "versions": library_versions(python), "exit": code, "result": result,
            "reason": reason, "date": datetime.date.today().isoformat(), "output": lines[-KEEP_LINES:]}


def saved(repro: Path) -> Path:
    return results("versions", repro.parent.name + ".json")


def save(repro: Path, runs: list) -> None:
    """Merge `runs` into the saved runs of `repro`: the latest run per venv."""
    f = saved(repro)
    old = json.loads(f.read_text()) if f.exists() else {}
    old.update({r["venv"]: r for r in runs})
    f.parent.mkdir(parents=True, exist_ok=True)
    f.write_text(json.dumps(old, indent=1))


def main(arg: str, given_venvs=None, timeout: float = 1800.0) -> int:
    """Print the table; 0, or 4 when a run timed out or broke the contract."""
    repro = find_repro(arg)
    vs = venvs(given_venvs)
    if not vs:
        raise ToolError("no venv found (.venv, out/venvs/*); name them with --venvs")
    print(f"{repro.relative_to(REPO) if repro.is_relative_to(REPO) else repro}")
    runs = []
    for v in vs:
        r = run(repro, v, timeout)
        runs.append(r)
        print(f"  {v.name:16s} {r['versions']:36s} {r['result']}"
              + (f": {r['reason']}" if r["reason"] else ""), flush=True)
    save(repro, runs)
    return TOOL if any(r["exit"] not in RESULT for r in runs) else 0
