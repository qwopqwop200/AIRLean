"""Compiled Lean 4 native test suite (37 suites), forbidden scan, and cross-checks."""
from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.lean import exe as leanexe

ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = ROOT / "lean"


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    extra = f"{Path.home() / '.elan' / 'bin'}:/opt/homebrew/bin:/usr/local/bin"
    env["PATH"] = f"{extra}:{env.get('PATH', '')}"
    return env


def test_airlean_test_native_suite_passes() -> None:
    """All 37 compiled native Lean 4 suites (Waves 1-9, Core 1-6, Verdict, Prove, NativeCli) pass."""
    test_bin = leanexe.path(leanexe.TEST_BIN)
    assert test_bin.is_file(), f"missing {test_bin}"
    proc = subprocess.run([str(test_bin), "native-suite"], capture_output=True, text=True, timeout=60)
    assert proc.returncode == 0, f"native-suite failed:\n{proc.stdout}\n{proc.stderr}"
    assert "native-suite: 37/37 passed" in proc.stdout, proc.stdout


def test_lean_forbidden_clean() -> None:
    """Zero sorry/admit/native_decide/extern/unsafe/implemented_by/csimp/bv_decide/debug.* under lean/."""
    proc = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "lean_forbidden.py"), str(LEAN_DIR)],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert proc.returncode == 0, f"lean_forbidden failed:\n{proc.stdout}\n{proc.stderr}"
    assert "clean:" in proc.stdout


def test_lean_binaries_are_fresh_and_stamped() -> None:
    assert not leanexe.stale(leanexe.PROD_BIN)
    assert not leanexe.stale(leanexe.TEST_BIN)


@pytest.mark.slow
def test_axiom_and_statements_audit() -> None:
    for script in ("AxiomAudit.lean", "StatementsAudit.lean"):
        proc = subprocess.run(
            ["lake", "env", "lean", script],
            cwd=LEAN_DIR,
            env=_lean_env(),
            capture_output=True,
            text=True,
            timeout=300,
        )
        assert proc.returncode == 0, f"{script} failed:\n{proc.stdout}\n{proc.stderr}"
