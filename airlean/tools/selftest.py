"""`airlean selftest`: AIRLean's own verdicts on this machine, against the ones committed for the
owner's Mac. It runs the GPU gate, scripts/gpu_gate.py, in compare mode: each
case is a known bug, which must be found, or a control, which must give no finding, and its
verdicts must equal its snapshot in tests/golden/gpu/.

By default it runs the gate cases that need only the README install (MLX 0.32.4 in the
repository's .venv): the MLX bug cases, their fixed twins and the MLX controls. `--full` runs
all of them; most of the others need interpreters under out/venvs/ (other MLX and PyTorch
versions, builds of MLX main), and a case that cannot run is a failure, as in the gate.

Exit status as the gate's: 0 every case as committed, 1 a case's verdicts differ, 4 a case
could not run (or the gate could not start).
"""
from __future__ import annotations

import re
import subprocess
import sys

from airlean.errors import FINDINGS, TOOL, ToolError
from airlean.paths import REPO

GATE = REPO / "scripts" / "gpu_gate.py"
DEFAULT_VENV = "mlx0324"        # airlean.bench.VENVS: the repository's .venv, MLX 0.32.4
CASE_LINE = re.compile(r"^(\S+): (unchanged|changed|new|FAILED) ")


def run_gate(cases: list) -> tuple:
    """The gate on `cases` (all when empty), its output shown as it comes: (exit status, lines)."""
    p = subprocess.Popen([sys.executable, str(GATE), *cases], stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True)
    lines = []
    for line in p.stdout:
        print(line, end="", flush=True)
        lines.append(line.rstrip("\n"))
    return p.wait(), lines


def outcomes(lines: list) -> dict:
    """Case id -> pass, differ or could not run, from the gate's per-case lines."""
    word = {"unchanged": "pass", "changed": "differ", "new": "differ", "FAILED": "could not run"}
    return {m[1]: word[m[2]] for m in map(CASE_LINE.match, lines) if m}


def share_block(m: dict, family: str, toolchain: str, result: dict, venvs: set) -> str:
    """The summary to paste into a platform report: the machine, the versions and the outcome
    per case. Only values AIRLean reads from the system and the library versions; no paths."""
    from airlean import __version__
    libs = sorted({m.get(f"venv:{v}", "missing") for v in venvs} - {"missing"})
    by = {w: [c for c, x in result.items() if x == w] for w in ("pass", "differ", "could not run")}
    lines = ["```", f"airlean selftest: airlean {__version__} ({m.get('airlean', 'unknown')})",
             f"chip: {m.get('gpu', 'unknown')}, GPU family {family}",
             f"macOS: {m.get('macos', 'unknown')}",
             f"Metal toolchain: {toolchain}",
             *(f"interpreter: {x}" for x in libs),
             f"{len(result)} cases: {len(by['pass'])} pass, {len(by['differ'])} differ, "
             f"{len(by['could not run'])} could not run",
             *(f"{w}: {' '.join(cs)}" for w, cs in by.items() if cs and w != "pass"), "```"]
    return "\n".join(lines)


def run(full: bool = False, share: bool = False) -> int:
    if not GATE.exists():
        raise ToolError(f"selftest needs the source repository (scripts/gpu_gate.py, tests/golden/gpu/ "
                        f"and its .venv), not found under {REPO}; `airlean doctor --probes` checks an "
                        f"installed package")
    from airlean import bench, doctor
    cases = [] if full else [c.id for c in bench.registry() if c.venv == DEFAULT_VENV]
    m = bench.manifest()
    if not full and " mlx 0.32.4" not in m.get(f"venv:{DEFAULT_VENV}", ""):
        raise ToolError(f"selftest runs its cases with {bench.VENVS[DEFAULT_VENV]}, which needs "
                        f"mlx==0.32.4 (found: {m.get(f'venv:{DEFAULT_VENV}')}); see the README "
                        f"quick start")
    code, lines = run_gate(cases)
    result = outcomes(lines)
    if code == FINDINGS and "differ" not in result.values():    # Python's exit status of a traceback
        print("airlean: tool failure: the gate ended with exit 1 but no case differs: it crashed (see above)",
              file=sys.stderr)
        code = TOOL
    if share:
        try:
            family = doctor.device()[1] or "not Apple"
        except RuntimeError:
            family = "none (no Metal device)"
        tc = doctor.toolchain()
        venvs = {c.venv for c in bench.registry() if c.id in result}
        print("\nPaste this into a platform report (no paths or user names):\n")
        print(share_block(m, family, tc.detail if tc.status == doctor.OK else "missing", result, venvs))
    return code
