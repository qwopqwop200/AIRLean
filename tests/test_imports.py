"""Every import in the airlean package resolves, also the ones inside functions that only run on
some paths (a helper moved to tests/ left two such imports behind: `hazard.bindings.air_facts`
and `analyze.run_precision`), and none reaches into tests/: the interpreter (tests/sem_ref) and
the other references are not shipped. GPU-free."""
from __future__ import annotations

import ast
import importlib
import importlib.util
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PKG = ROOT / "airlean"
TESTS = {p.stem for p in (ROOT / "tests").glob("*.py")} | {p.name for p in (ROOT / "tests").iterdir()
                                                           if (p / "__init__.py").exists()}


def _imports():
    """(file, line, module, names) of every import statement in airlean/, relative ones made absolute."""
    for path in sorted(PKG.rglob("*.py")):
        parts = path.relative_to(ROOT).with_suffix("").parts
        pkg = parts[:-1]
        for node in ast.walk(ast.parse(path.read_text())):
            if isinstance(node, ast.Import):
                for a in node.names:
                    yield path.relative_to(ROOT), node.lineno, a.name, ()
            elif isinstance(node, ast.ImportFrom):
                base = pkg[:len(pkg) - node.level + 1] if node.level else ()
                mod = ".".join((*base, *([node.module] if node.module else [])))
                yield path.relative_to(ROOT), node.lineno, mod, tuple(a.name for a in node.names)


def test_airlean_imports_resolve():
    bad = []
    for path, line, mod, names in _imports():
        if not mod.startswith("airlean"):
            continue
        if importlib.util.find_spec(mod) is None:
            bad.append(f"{path}:{line} {mod}")
            continue
        m = importlib.import_module(mod)
        for n in names:
            if not hasattr(m, n) and not (hasattr(m, "__path__") and importlib.util.find_spec(f"{mod}.{n}")):
                bad.append(f"{path}:{line} {mod}.{n}")
    assert bad == []


def test_airlean_does_not_import_the_tests():
    assert [f"{p}:{line} {mod}" for p, line, mod, _ in _imports() if mod.split(".")[0] in TESTS] == []


REMOVED = ("airlean.sem", "airlean.air.ast", "airlean.air.parse", "airlean.air.tojson", "airlean.air.tables")


def test_nothing_imports_the_removed_interpreter_package():
    """`airlean.sem` left the package (now tests/sem_ref), and so did the Python AIR parser
    (`airlean.air.ast`, `parse`, `tojson`: tests/air_ref) and devirtualisation (`air.tables`:
    tests/tables_ref.py). An import of one anywhere in the repo can
    still succeed on a machine whose checkout holds a leftover airlean/sem directory (an editable
    install maps the name there), so a test that imports it passes locally and fails elsewhere:
    `golden_cases.report_text` did until it was found. Look for the name in every Python file."""
    bad = []
    for path in sorted(ROOT.rglob("*.py")):
        if any(p in (".venv", ".lake", "out", "build", ".git") or p.startswith(".") for p in path.relative_to(ROOT).parts[:-1]):
            continue
        for node in ast.walk(ast.parse(path.read_text())):
            names = []
            if isinstance(node, ast.Import):
                names = [a.name for a in node.names]
            elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
                names = [node.module] + [f"{node.module}.{a.name}" for a in node.names]
            bad += [f"{path.relative_to(ROOT)}:{node.lineno} {n}" for n in names
                    if any(n == r or n.startswith(r + ".") for r in REMOVED)]
    assert not bad, bad
