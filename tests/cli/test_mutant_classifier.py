"""Unit tests for `classify_proof_kill` in `scripts/lean_mutants.py` and `scripts/prove_mutants.py`."""
from __future__ import annotations

import importlib.util
import subprocess
import sys

import pytest

from airlean.paths import REPO


def _load_script(name: str):
    mod_name = f"_mutant_classifier_test_{name}"
    if mod_name in sys.modules:
        return sys.modules[mod_name]
    spec = importlib.util.spec_from_file_location(mod_name, REPO / "scripts" / f"{name}.py")
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


@pytest.fixture(params=["lean_mutants", "prove_mutants"])
def mod(request):
    return _load_script(request.param)


def test_genuine_proof_kill_lake_and_lean_formats(mod):
    lake_out = (
        "error: AIRLean/Prove/Sound.lean:412:4: Type mismatch\n"
        "  h\n"
        "has type\n"
        "  Bool\n"
        "but is expected to have type\n"
        "  specTyped s = true\n"
        "error: Lean exited with code 1\n"
    )
    status, detail = mod.classify_proof_kill(
        1,
        lake_out,
        mutated_file="lean/AIRLean/Prove/Goal.lean",
        expected_proof_file="lean/AIRLean/Prove/Sound.lean",
    )
    assert status == "killed-proof", detail
    assert "AIRLean/Prove/Sound.lean:412:4" in detail

    lean_out = (
        "AIRLean/Verdict/Guards.lean:280:6: error: unsolved goals\n"
        "⊢ f.tier = CONFIRMED\n"
    )
    status2, detail2 = mod.classify_proof_kill(
        1,
        lean_out,
        mutated_file="lean/AIRLean/Verdict/Guards.lean",
        mutated_lines=(75, 76),
    )
    assert status2 == "killed-proof", detail2
    assert "Guards.lean:280:6" in detail2

    tactic_backtick_out = (
        "error: AIRLean/Prove/Sound.lean:118:20: Tactic `simp` failed: made no progress\n"
    )
    status3, _ = mod.classify_proof_kill(1, tactic_backtick_out)
    assert status3 == "killed-proof"


@pytest.mark.parametrize(
    "bad_output",
    [
        "error: AIRLean/Prove/Goal.lean:55:12: unexpected token 'then'; expected ','\n",
        "error: AIRLean/Prove/Goal.lean:55:12: expected ')'\n",
        "error: AIRLean/Prove/Goal.lean:55:12: unknown identifier 'fooBar'\n",
        "error: AIRLean/Prove/Goal.lean:55:12: unknown constant 'AIRLean.DoesNotExist'\n",
        "error: AIRLean/Prove/Sound.lean:10:2: import failed for module AIRLean.Prove.Goal\n",
    ],
)
def test_parse_and_name_errors_masquerading_as_kills_are_error(mod, bad_output: str):
    status, detail = mod.classify_proof_kill(1, bad_output)
    assert status == "error", detail


@pytest.mark.parametrize(
    "bad_output",
    [
        "error: AIRLean/Prove/Sound.lean:210:4: maximum recursion depth has been reached (maxRecDepth)\n",
        "error: AIRLean/Prove/Sound.lean:210:4: (deterministic) timeout at `whnf`, maximum number of heartbeats\n",
        "error: AIRLean/Prove/Sound.lean:210:4: deterministic timeout at `simp` (type mismatch)\n",
        "error: AIRLean/Prove/Sound.lean:210:4: (kernel) application type mismatch\n",
        "error: AIRLean/Prove/Sound.lean:210:4: PANIC at Lean.Meta.whnf: type mismatch\n",
        "Segmentation fault (core dumped)\nAIRLean/Prove/Sound.lean:1:1: error: type mismatch\n",
        "SIGKILL\nAIRLean/Prove/Sound.lean:1:1: error: unsolved goals\n",
    ],
)
def test_timeout_recursion_kernel_and_crash_masquerades_are_error(mod, bad_output: str):
    status, detail = mod.classify_proof_kill(1, bad_output)
    assert status == "error", detail


@pytest.mark.parametrize("rc", [None, 0, 2, 127, 137, -9, -11])
def test_exit_code_not_one_is_always_error(mod, rc: int | None):
    valid_diag = "error: AIRLean/Prove/Sound.lean:412:4: type mismatch\n"
    status, detail = mod.classify_proof_kill(rc, valid_diag)
    assert status == "error", detail
    assert "expected 1" in detail


def test_error_only_in_mutated_span_or_wrong_proof_file_is_error(mod):
    # Error ONLY inside the mutated definition line itself -> broken mutant, not a proof kill.
    only_mutated_span = (
        "error: AIRLean/Prove/Goal.lean:55:10: Application type mismatch\n"
        "error: Lean exited with code 1\n"
    )
    status, detail = mod.classify_proof_kill(
        1,
        only_mutated_span,
        mutated_file="lean/AIRLean/Prove/Goal.lean",
        mutated_lines=(54, 56),
    )
    assert status == "error", detail
    assert "mutated definition span" in detail

    # When expected_proof_file is set, error only in mutated file is rejected.
    status2, detail2 = mod.classify_proof_kill(
        1,
        only_mutated_span,
        mutated_file="lean/AIRLean/Prove/Goal.lean",
        expected_proof_file="lean/AIRLean/Prove/Sound.lean",
    )
    assert status2 == "error", detail2
    assert "expected proof file" in detail2

    # Unrecognized error with no proof-mismatch marker is rejected.
    unrecognized = "error: AIRLean/Prove/Sound.lean:99:2: something strange happened\n"
    status3, detail3 = mod.classify_proof_kill(1, unrecognized)
    assert status3 == "error", detail3


def test_run_mutant_uses_classify_proof_kill_for_non_proof_crashes(monkeypatch):
    """End-to-end check that `run_mutant` in both scripts maps a maxRecDepth/parse/exit-2 build
    failure to `"error"` instead of `"killed-proof"`."""
    lm = _load_script("lean_mutants")
    m_lm = lm.MUTANTS[0]

    def _fake_lake_parse_err(cmd, **kwargs):
        return subprocess.CompletedProcess(
            cmd, 1, "", "error: AIRLean/Verdict/Guards.lean:75:12: unexpected token 'then'\n"
        )

    monkeypatch.setattr(lm.subprocess, "run", _fake_lake_parse_err)
    res_lm = lm.run_mutant(m_lm, proof_only=True)
    assert res_lm.status == "error", res_lm

    pm = _load_script("prove_mutants")
    m_pm = pm.MUTANTS[0]
    monkeypatch.setattr(
        pm,
        "_lake_build",
        lambda: (1, "error: AIRLean/Prove/Sound.lean:100:2: (kernel) declaration has free variables\n"),
    )
    res_pm = pm.run_mutant(m_pm, proof_only=True)
    assert res_pm["status"] == "error", res_pm
