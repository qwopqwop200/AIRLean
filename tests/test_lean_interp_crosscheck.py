"""Tests for independent Lean proof re-check & compiled-vs-interpreter cross-check (D6 / #68)."""
from __future__ import annotations

import importlib.util
import sys

from airlean.paths import REPO

_spec = importlib.util.spec_from_file_location("lean_interp_crosscheck", REPO / "scripts" / "lean_interp_crosscheck.py")
LIC = importlib.util.module_from_spec(_spec)
sys.modules["lean_interp_crosscheck"] = LIC
_spec.loader.exec_module(LIC)


def test_compiled_matches_interpreter_on_golden_deciders():
    total, bad = LIC.compare_deciders()
    assert bad == [], bad
    assert total >= 20
    exes = {exe for exe, _, _ in LIC.golden_cases()}
    assert {"verdictcheck", "coveragecheck", "fuzzcheck", "apicheck", "nancheck",
            "hazardcheck", "overflowcheck"} <= exes


def test_compiled_vs_interpreter_catches_divergence(monkeypatch):
    real_interp = LIC._run_interpreted

    def tampered(root_lean: str, payload: str, timeout: float) -> list[str]:
        lines = real_interp(root_lean, payload, timeout)
        return ['{"tampered": true}'] + lines[1:]

    monkeypatch.setattr(LIC, "_run_interpreted", tampered)
    suite = [c for c in LIC.golden_cases() if c[0] == "coveragecheck"]
    _, bad = LIC.compare_deciders(suite)
    assert len(bad) == 1
    assert "coveragecheck[0]" in bad[0]


def test_lean_workflow_runs_leanchecker_and_interp_crosscheck():
    yml = (REPO / ".github" / "workflows" / "lean.yml").read_text()
    assert "leanchecker AIRLean" in yml
    assert "scripts/lean_interp_crosscheck.py" in yml
    assert yml.count("scripts/lean_interp_crosscheck.py") >= 3
