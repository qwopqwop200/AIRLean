"""Adversarial input soak for Lean executables (scripts/lean_soak.py)."""
from __future__ import annotations

import importlib.util
import json
import sys

import pytest

from airlean.paths import REPO

spec = importlib.util.spec_from_file_location("lean_soak", REPO / "scripts" / "lean_soak.py")
SOAK = sys.modules["lean_soak"] = importlib.util.module_from_spec(spec)
spec.loader.exec_module(SOAK)

pytestmark = pytest.mark.lean


def test_lean_adversarial_soak_clean():
    """Fast deterministic adversarial soak across all 12 Lean executables: 0 crashes, 0 forged verdicts."""
    from airlean.lean import exe as leanexe

    rep = SOAK.run_soak(iterations=20, seed=42)
    assert rep.violations == [], rep.violations
    assert set(rep.per_target.keys()) == set(leanexe.EXES.keys())
    assert len(rep.per_target) == len(leanexe.EXES)
    assert all(n >= 6 for n in rep.per_target.values()), rep.per_target


def test_soak_selfcheck_catches_bad_schema():
    """L1 negative self-test: a wrong-schema seed fails the unmutated self-check immediately."""
    from airlean.lean import exe as leanexe

    rep = SOAK.SoakReport(seed=0, iterations=1)
    SOAK._selfcheck_json_seeds("coveragecheck", leanexe.require("coveragecheck", "test"), [{"op": "summary"}], rep)
    assert any(v.kind == "seed-selfcheck" for v in rep.violations), rep.violations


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
