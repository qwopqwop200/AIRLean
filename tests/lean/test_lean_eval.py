"""The Lean single-thread evaluator (lean/AIRLean/Sem/Eval.lean) on hand-built
programs with stub primitives: `lake exe airlean-test evaltest` (lean/Cmd/EvalTest.lean) prints one `ok NAME` or
`FAIL NAME: ...` line per case (loops, phi swaps, calls, recursion depth, allocas, poison and
undef, budget, scheduler events and their priorities, shared accesses as events, the trace
hook)."""
from __future__ import annotations

import re
import subprocess
from pathlib import Path

import pytest
from conftest import lean_bin


@pytest.fixture(scope="module")
def evaltest() -> Path:
    return lean_bin("evaltest") / "evaltest"


@pytest.mark.lean
def test_eval_cases(evaltest):
    r = subprocess.run([evaltest], capture_output=True, text=True, timeout=60)
    lines = r.stdout.splitlines()
    assert r.returncode == 0 and lines[-1].endswith("failed 0"), r.stdout
    assert len([x for x in lines if x.startswith("ok ")]) >= 39


@pytest.mark.lean
@pytest.mark.slow
def test_eval_speed(evaltest):
    """10^6 loop iterations, 4 steps each. The target is 20M steps/s on
    an idle M4 Pro; the bound here only catches a gross regression (e.g. registers copied per
    step) on a busy machine."""
    r = subprocess.run([evaltest, "bench", "1000000"], capture_output=True, text=True, timeout=60)
    m = re.fullmatch(r"bench ret (\d+) steps=(\d+) ms=\d+ rate=(\d+)", r.stdout.strip())
    assert m, r.stdout
    assert int(m[1]) == (10**6 * (10**6 - 1) // 2) % 2**32 and int(m[2]) == 4 * 10**6 + 2
    assert int(m[3]) > 2_000_000, r.stdout
