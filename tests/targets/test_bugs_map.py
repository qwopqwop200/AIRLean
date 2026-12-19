"""BUGS.md section C: every false-positive pattern names the tests that keep it removed.

The last column of each row lists pytest node ids in backticks (`tests/f.py::test_x` or
`tests/f.py::test_x[param]`), each followed by ` (gpu)` exactly when the test needs a Metal
device. The tests are found by parsing the test files (no import, no collection), so removing
or renaming a listed test fails this check.
"""
from __future__ import annotations

import ast
import re
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
NODE = re.compile(r"`(tests/[\w/]+\.py)::(\w+)(?:\[([^\]`]+)\])?`( \(gpu\))?")


def section_c_rows() -> list[tuple[str, str]]:
    """(pattern, tests cell) of every row of the section C table."""
    text = (ROOT / "BUGS.md").read_text()
    sec = text.split("\n## C.", 1)[1].split("\n## ", 1)[0]
    rows = [line for line in sec.splitlines() if line.startswith("|")]
    assert rows[0].replace(" ", "").endswith("|Tests|"), rows[0]
    return [(r.split("|")[1].strip(), r.rstrip().rstrip("|").rsplit("|", 1)[1]) for r in rows[2:]]


@lru_cache(maxsize=None)
def _defs(path: str) -> tuple[dict, bool]:
    """({name: decorator source}, module marked gpu) of a test file."""
    src = (ROOT / path).read_text()
    tree = ast.parse(src)
    funcs = {n.name: " ".join(ast.get_source_segment(src, d) for d in n.decorator_list)
             for n in tree.body if isinstance(n, ast.FunctionDef)}
    module_gpu = any(isinstance(n, ast.Assign) and any(getattr(t, "id", "") == "pytestmark" for t in n.targets)
                     and "mark.gpu" in ast.get_source_segment(src, n) for n in tree.body)
    return funcs, module_gpu


def problems(path: str, name: str, param: str | None, gpu_label: bool) -> list[str]:
    if not (ROOT / path).is_file():
        return [f"{path}: no such file"]
    funcs, module_gpu = _defs(path)
    if name not in funcs:
        return [f"{path}::{name}: no such test"]
    decorators = funcs[name]
    out = []
    if param is not None and not all(p in decorators for p in param.split("-")):
        out.append(f"{path}::{name}[{param}]: no such parameter")
    if gpu_label != (module_gpu or "mark.gpu" in decorators):
        out.append(f"{path}::{name}: the (gpu) label does not match the test's gpu marker")
    return out


def test_every_section_c_pattern_names_existing_tests():
    rows = section_c_rows()
    assert len(rows) >= 20, "section C table not found or truncated"
    bad = []
    for pattern, cell in rows:
        ids = NODE.findall(cell)
        if not ids:
            bad.append(f"{pattern}: names no test")
        if len(ids) != cell.count("`") // 2:
            bad.append(f"{pattern}: a backticked entry is not a test node id: {cell.strip()}")
        for path, name, param, gpu in ids:
            bad += [f"{pattern}: {p}" for p in problems(path, name, param or None, bool(gpu))]
    assert not bad, "\n".join(bad)


def test_a_missing_test_is_reported():
    assert problems("tests/targets/test_bugs_map.py", "test_every_section_c_pattern_names_existing_tests",
                    None, False) == []
    assert problems("tests/targets/test_bugs_map.py", "test_gone", None, False) == [
        "tests/targets/test_bugs_map.py::test_gone: no such test"]
    assert problems("tests/hazard/test_hazard.py", "test_air_prefilter_drops_pairs_without_the_interpreter",
                    "stale_binding", False) != []          # gpu test without the label
