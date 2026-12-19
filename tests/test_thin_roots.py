"""Contract tests for thin Lean executable roots (#73 D7)."""
from __future__ import annotations

from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def test_leaneval_root_is_thin():
    src = (ROOT / "lean" / "Cmd" / "LeanEval.lean").read_text()
    lines = src.splitlines()
    assert len(lines) < 80, f"lean/Cmd/LeanEval.lean should be a thin CLI root, got {len(lines)} lines"
    assert "import AIRLean.Sem.EvalDriver" in src
    assert "def recheckPar" not in src
    assert "def finder" not in src
    driver = (ROOT / "lean" / "AIRLean" / "Sem" / "EvalDriver.lean").read_text()
    assert "def recheckPar" in driver
    assert "theorem recheckParVerdict_definite_agreed" in driver


def test_monitorcheck_root_is_thin():
    src = (ROOT / "lean" / "Cmd" / "MonitorCheck.lean").read_text()
    lines = src.splitlines()
    assert len(lines) < 90, f"lean/Cmd/MonitorCheck.lean should be a thin CLI root, got {len(lines)} lines"
    assert "import AIRLean.Sem.MonitorDriver" in src
    assert "def runGroup" not in src
    assert "def Run.add" not in src
    driver = (ROOT / "lean" / "AIRLean" / "Sem" / "MonitorDriver.lean").read_text()
    assert "def runGroup" in driver
    assert "theorem run_add_definite_requires_definite" in driver
