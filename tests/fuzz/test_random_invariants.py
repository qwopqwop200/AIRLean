"""Tests for exact non-statistical random-op invariants (#59 / C7)."""
from __future__ import annotations

import numpy as np
import pytest

from airlean.fuzz import random_ops as R


def test_range_invariant_exact_pass_and_fail():
    assert R.check_range(np.array([-2.0, 0.0, 5.0], dtype=np.float32), -2.0, 5.0) is None
    assert R.check_range(np.array([-2.0, 5.001], dtype=np.float32), -2.0, 5.0) is not None
    assert R.check_range(np.array([0.0, np.nan], dtype=np.float32), -2.0, 5.0) is not None
    assert R.check_range(np.array([-5, 0, 9], dtype=np.int32), -5, 10, hi_exclusive=True) is None
    assert R.check_range(np.array([-5, 10], dtype=np.int32), -5, 10, hi_exclusive=True) is not None


def test_permutation_invariant_exact_pass_and_fail():
    assert R.check_permutation(np.array([3, 0, 2, 1])) is None
    assert R.check_permutation(np.array([3, 0, 2, 2])) is not None
    assert R.check_permutation(np.array([4, 0, 2, 1])) is not None

    base = np.array([[10, 20, 30], [40, 50, 60]])
    assert R.check_permutation(np.array([[30, 10, 20], [50, 60, 40]]), base, axis=1) is None
    assert R.check_permutation(np.array([[30, 10, 10], [50, 60, 40]]), base, axis=1) is not None


def test_zero_support_invariant_exact_pass_and_fail():
    assert R.check_zero_support(np.array([[1, 3, 1, 4]]), [1, 3, 4]) is None
    assert R.check_zero_support(np.array([[1, 0, 3, 4]]), [1, 3, 4]) is not None
    assert R.check_zero_support(np.array([[4, 1, 3]]), [1, 3, 4], no_replacement=True) is None
    assert R.check_zero_support(np.array([[4, 1, 4]]), [1, 3, 4], no_replacement=True) is not None


def test_same_seed_invariant_exact_pass_and_fail():
    a = np.array([1.0, -0.0, 3.25], dtype=np.float32)
    b = a.copy()
    assert R.check_same_seed(a, b) is None
    b[2] = 3.5
    assert R.check_same_seed(a, b) is not None


def test_lean_observed_random_invariant_rejects_statistical_tests():
    # Every exact invariant confirms when 3/3 GPU + CPU ok + fresh REPRODUCED
    for inv in R.EXACT_INVARIANTS:
        tier, note = R.judge_violation(inv, True, 3, True, "REPRODUCED")
        assert tier == "confirmed", (inv, note)
        # Missing fresh reproduction or CPU fail stays suspect
        assert R.judge_violation(inv, True, 3, True, "CLEAN")[0] == "suspect"
        assert R.judge_violation(inv, True, 3, False, "REPRODUCED")[0] == "suspect"
        assert R.judge_violation(inv, True, 2, True, "REPRODUCED")[0] == "suspect"

    # Statistical / distribution tests can NEVER be confirmed by Lean
    for bogus in ("chi-squared", "ks-test", "mean-variance", "distribution"):
        tier, note = R.judge_violation(bogus, True, 3, True, "REPRODUCED")
        assert tier == "suspect", (bogus, note)
        assert "exact invariant" in note


@pytest.mark.gpu
def test_live_gpu_random_invariants_clean_on_torch_and_mlx():
    pytest.importorskip("torch")
    pytest.importorskip("mlx")
    assert R.run_suite("torch", seed=42, fresh=False) == []
    assert R.run_suite("mlx", seed=42, fresh=False) == []
