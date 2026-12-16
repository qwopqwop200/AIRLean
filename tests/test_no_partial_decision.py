"""Verify core Lean decision modules contain zero `partial def` (#75 D9)."""
from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

TOTAL_DECISION_MODULES = [
    ROOT / "lean" / "AIRLean" / "Sem" / "Finder.lean",
    ROOT / "lean" / "AIRLean" / "Sem" / "Monitor.lean",
    ROOT / "lean" / "AIRLean" / "Check" / "Replay.lean",
]


def test_core_decision_modules_have_no_partial_def():
    for path in TOTAL_DECISION_MODULES:
        hits = re.findall(r"^\s*partial\s+def\s+(\S+)", path.read_text(), re.M)
        assert hits == [], f"{path.relative_to(ROOT)} still has partial def(s): {hits}"
