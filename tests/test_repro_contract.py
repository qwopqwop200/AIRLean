"""The exit contract of triage/*/repro.py: 1 reproduced, 0 not, 2 cannot run, through
airlean/repro/contract.py, and `airlean versions`, which runs a repro under several venvs."""
from __future__ import annotations

import ast
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pytest

from airlean import cli
from airlean.repro.contract import DRY_ENV, DRY_LINE
from airlean.tools import versions

ROOT = Path(__file__).resolve().parent.parent
REPROS = sorted(ROOT.glob("triage/*/repro.py"))
CONTRACT = "airlean.repro.contract"


def _contract_first(path: Path) -> list[str]:
    """Statements before the contract import that are not the docstring, a stdlib import or the
    sys.path line: nothing may touch a library (or the GPU) before the dry run can stop it."""
    tree = ast.parse(path.read_text())
    bad = []
    for node in tree.body:
        if _guarded_import(node):
            return bad
        names = ([a.name for a in node.names] if isinstance(node, ast.Import) else
                 [node.module] if isinstance(node, ast.ImportFrom) else [])
        if names and all(n.split(".")[0] in sys.stdlib_module_names for n in names):
            continue
        if isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant):
            continue                                            # docstring
        if isinstance(node, ast.Expr) and "sys.path" in ast.unparse(node):
            continue
        bad.append(ast.unparse(node).splitlines()[0])
    return bad + [f"no top-level `from {CONTRACT} import ...` guarded by `except ImportError` (exit 2)"]


def _guarded_import(node) -> bool:
    """`try: from airlean.repro.contract import ...` whose only handler catches ImportError,
    prints a CANNOT RUN line and exits 2 (the contract module docstring)."""
    if not (isinstance(node, ast.Try) and len(node.body) == 1 and isinstance(node.body[0], ast.ImportFrom)
            and node.body[0].module == CONTRACT and len(node.handlers) == 1):
        return False
    h = node.handlers[0]
    body = ast.unparse(h)
    return (h.type is not None and ast.unparse(h.type) == "ImportError" and "CANNOT RUN" in body
            and ast.unparse(h.body[-1]) == "sys.exit(2)")


def test_every_repro_imports_the_contract_first():
    assert len(REPROS) > 10
    bad = {p.parent.name: b for p in REPROS if (b := _contract_first(p))}
    assert not bad


def test_a_repro_outside_the_checkout_exits_2(tmp_path):
    """Copied elsewhere and run isolated (-I -S: no PYTHONPATH, no site-packages, so no editable
    install of AIRLean), the contract import fails: the repro says CANNOT RUN and exits 2, not 1
    from the uncaught ImportError. (The dry-run variable keeps the GPU out if it did import.)"""
    src = ROOT / "triage" / "mlx-gather-qmm-sorted-broadcast-x" / "repro.py"
    f = tmp_path / "a" / "b" / "repro.py"
    f.parent.mkdir(parents=True)
    f.write_text(src.read_text())
    r = subprocess.run([sys.executable, "-I", "-S", str(f)], capture_output=True, text=True, cwd=tmp_path,
                       env=dict(os.environ, **{DRY_ENV: "1"}), timeout=60)
    assert (r.returncode, r.stdout) == (2, "CANNOT RUN: No module named 'airlean'\n"), r.stderr


def test_every_repro_dry_run_exits_2():
    env = dict(os.environ, **{DRY_ENV: "1"})

    def dry(p):
        r = subprocess.run([sys.executable, str(p)], capture_output=True, text=True, env=env, timeout=60)
        return p.parent.name, r.returncode, r.stdout.strip()
    with ThreadPoolExecutor(8) as ex:
        bad = [r for r in ex.map(dry, REPROS) if r[1:] != (2, DRY_LINE)]
    assert not bad


@pytest.mark.parametrize("body, code, line", [
    ("reproduced(True, observed='x=1', expected='x=0')", 1, "REPRODUCED"),
    ("reproduced(False, observed='x=0', expected='x=0')", 0, "NOT REPRODUCED"),
    ("cannot_run('no GPU')", 2, "CANNOT RUN: no GPU"),
    ("need('no_such_module_xyz')", 2, "CANNOT RUN: cannot import no_such_module_xyz"),
    ("raise ValueError('boom')", 2, "CANNOT RUN: uncaught ValueError: boom"),   # never a false 1
])
def test_contract_exit_codes(tmp_path, body, code, line):
    f = tmp_path / "repro.py"
    f.write_text(f"from {CONTRACT} import cannot_run, need, reproduced\n{body}\n")
    env = dict(os.environ, PYTHONPATH=str(ROOT))
    env.pop(DRY_ENV, None)
    r = subprocess.run([sys.executable, str(f)], capture_output=True, text=True, env=env, timeout=60)
    assert r.returncode == code and r.stdout.strip().splitlines()[-1].startswith(line)


def _venv(path: Path) -> Path:
    (path / "bin").mkdir(parents=True)
    py = path / "bin" / "python"
    py.write_text(f'#!/bin/sh\nFAKE_VENV={path.name} exec {sys.executable} "$@"\n')
    py.chmod(0o755)
    return path


def test_versions_table(tmp_path, monkeypatch, capsys):
    monkeypatch.setattr(versions, "results", lambda *p: tmp_path.joinpath("results", *p))
    repro = tmp_path / "triage" / "fake-bug" / "repro.py"
    repro.parent.mkdir(parents=True)
    repro.write_text("import os, sys\ncode = {'a': 1, 'b': 0, 'c': 2, 'd': 7}[os.environ['FAKE_VENV']]\n"
                     "print('observed: 3 wrong' if code < 2 else 'CANNOT RUN: no mlx')\nsys.exit(code)\n")
    vs = [str(_venv(tmp_path / n)) for n in "abc"]
    assert cli.main(["dev", "versions", str(repro.parent), "--venvs", *vs]) == 0
    a, b, c = capsys.readouterr().out.splitlines()[1:]
    assert a.endswith(" reproduced: 3 wrong") and not a.endswith("not reproduced: 3 wrong")
    assert b.endswith(" not reproduced: 3 wrong")
    assert c.endswith("cannot run: no mlx")
    saved = json.loads((tmp_path / "results" / "versions" / "fake-bug.json").read_text())
    assert [saved[v]["exit"] for v in vs] == [1, 0, 2]
    assert [saved[v]["result"] for v in vs] == ["reproduced", "not reproduced", "cannot run"]
    assert saved[vs[2]]["reason"] == "no mlx" and saved[vs[0]]["output"] == ["observed: 3 wrong"]
    # an exit outside the contract is a tool failure, and runs merge per venv
    d = str(_venv(tmp_path / "d"))
    assert cli.main(["dev", "versions", str(repro), "--venvs", d]) == 4
    assert "broke the exit contract (exit 7)" in capsys.readouterr().out
    saved = json.loads((tmp_path / "results" / "versions" / "fake-bug.json").read_text())
    assert set(saved) == {*vs, d}


def test_versions_unknown_repro_is_a_usage_error(capsys):
    assert cli.main(["dev", "versions", "NO_SUCH_BUG"]) == 2
    assert "not a repro.py, a triage folder or a BUGS.md id" in capsys.readouterr().err


def test_bug_rows(tmp_path):
    f = tmp_path / "BUGS.md"
    f.write_text("## A. Open\n\n| # | Library | What |\n|---|---|---|\n"
                 "| N1 | MLX 0.32.5 | `a \\| b` reads past the end ([triage](triage/n1-folder/)) |\n"
                 "| N2 | torch | wrong |\n\n## D. Sweep\n\n| # | Checked | Repro |\n|---|---|---|\n"
                 "| N2 | 2026-12-13 | [repro](triage/n2-folder/repro.py) |\n")
    rows = versions.bug_rows(f)
    assert rows["N1"] == {"section": "A", "triage": ["n1-folder"],
                          "fields": {"#": "N1", "Library": "MLX 0.32.5",
                                     "What": "`a \\| b` reads past the end ([triage](triage/n1-folder/))"}}
    assert rows["N2"] == {"section": "A", "triage": ["n2-folder"],
                          "fields": {"#": "N2", "Library": "torch", "What": "wrong", "Checked": "2026-12-13",
                                     "Repro": "[repro](triage/n2-folder/repro.py)"}}
