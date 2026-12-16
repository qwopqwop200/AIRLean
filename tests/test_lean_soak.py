"""Adversarial input soak for Lean executables (scripts/lean_soak.py, #78 E9)."""
from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path

import pytest

from airlean.paths import REPO

spec = importlib.util.spec_from_file_location("lean_soak", REPO / "scripts" / "lean_soak.py")
SOAK = sys.modules["lean_soak"] = importlib.util.module_from_spec(spec)
spec.loader.exec_module(SOAK)

pytestmark = pytest.mark.lean


def test_lean_adversarial_soak_clean():
    """Fast deterministic adversarial soak across all 10 Lean executables: 0 crashes, 0 forged verdicts."""
    rep = SOAK.run_soak(iterations=20, seed=42)
    assert rep.violations == [], rep.violations
    expected_targets = {
        "verdictcheck", "coveragecheck", "hazardcheck", "apicheck",
        "fuzzcheck", "overflowcheck", "nancheck", "leaneval",
        "monitorcheck", "airlean-check",
    }
    assert set(rep.per_target.keys()) == expected_targets
    assert all(n >= 6 for n in rep.per_target.values()), rep.per_target


def test_lean_soak_cli_json(capsys):
    rc = SOAK.main(["--iterations", "10", "--seed", "7", "--json"])
    assert rc == 0
    data = json.loads(capsys.readouterr().out)
    assert data["violations"] == []
    assert data["trials"] > 50


def test_soak_detects_simulated_forged_verified(tmp_path):
    """Negative self-test: if an executable returned 'verified:' on tampered input, soak flags it."""
    fake = tmp_path / "fake-check"
    fake.write_text("#!/bin/sh\necho 'verified: forged'\nexit 0\n")
    fake.chmod(0o755)
    rep = SOAK.SoakReport(seed=0, iterations=6)
    import random
    SOAK._soak_airlean_check(fake, 6, random.Random(0), tmp_path, rep)
    assert any(v.kind == "forged-verified" for v in rep.violations), rep.violations
