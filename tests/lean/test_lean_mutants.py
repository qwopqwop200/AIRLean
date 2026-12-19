"""Tests for scripts/lean_mutants.py."""
from __future__ import annotations

import importlib.util
import json
import sys

import pytest

from airlean.paths import REPO

spec = importlib.util.spec_from_file_location("lean_mutants", REPO / "scripts" / "lean_mutants.py")
LM = sys.modules["lean_mutants"] = importlib.util.module_from_spec(spec)
spec.loader.exec_module(LM)


def test_all_lean_mutant_definitions_are_valid():
    """Every Lean mutant points to an existing file, unique snippet, and test, covering all 12 exes."""
    from airlean.lean import exe as leanexe

    problems = LM.validate_mutants()
    assert problems == [], problems
    groups = {m.group for m in LM.MUTANTS}
    assert groups == {"verdict", "shadow", "deciders"}
    assert len(LM.MUTANTS) >= 55
    assert {m.target_exe for m in LM.MUTANTS} == set(leanexe.EXES.keys())


def test_lean_mutants_list_and_summary(capsys):
    assert LM.main(["--list"]) == 0
    out = capsys.readouterr().out
    assert "guards-sem-oob-inbounds" in out
    assert "shadow-bits-exact-ignore-varies" in out

    rep = LM.summarize([
        LM.MutantResult("a", "verdict", "killed-proof", 1.2, "proof error"),
        LM.MutantResult("b", "verdict", "killed-test", 2.3, "FAILED test"),
        LM.MutantResult("c", "shadow", "survived", 3.4, "passed"),
    ])
    assert rep["total"] == 3
    assert rep["killed"] == 2
    assert rep["killed_proof"] == 1
    assert rep["killed_test"] == 1
    assert rep["survived"] == 1
    assert rep["kill_rate"] == round(2 / 3, 4)


def test_lean_mutants_cli_fails_on_survivor(monkeypatch, capsys):
    monkeypatch.setattr(
        LM, "run_mutants",
        lambda selected, **kw: [LM.MutantResult(selected[0].name, selected[0].group, "survived", 0.1, "passed")],
    )
    rc = LM.main(["--only", "guards-sem-oob-inbounds", "--json"])
    assert rc == 1
    data = json.loads(capsys.readouterr().out)
    assert data["survived"] == 1


@pytest.mark.slow
@pytest.mark.lean
def test_lean_mutants_all_killed():
    """Full Lean decider and taint-shadow mutant campaign achieves 100% kill rate."""
    results = LM.run_mutants(list(LM.MUTANTS))
    rep = LM.summarize(results)
    assert rep["survived"] == 0, [r for r in results if r.status == "survived"]
