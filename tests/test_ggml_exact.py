"""Tests for ggml exact integer-fill designs and strided-vs-contiguous layout checks (#63 / C12)."""
from __future__ import annotations

import pytest

from airlean.paths import ggml_src
from airlean.targets.ggml_audit import exact as GE


def test_exact_spec_classification():
    assert GE.is_exact_spec("ADD|f16:16x8x2x1:pad:q2|f16:16x8x2x1:c:q2") == (True, True)
    assert GE.is_exact_spec("MUL_MAT|bf16:16x8x1x1:c:q1|bf16:16x6x1x1:c:q1") == (True, True)
    # Random float fill `r` is not an exact fill
    assert GE.is_exact_spec("ADD|f16:16x8x2x1:pad:r|f16:16x8x2x1:c:r") == (True, False)
    # Transcendental op is not an exact op
    assert GE.is_exact_spec("SOFT_MAX|f32:16x4x1x1:c:q2") == (False, True)


def test_lean_ggml_exact_decider_confirms_and_rejects():
    # Buggy: exact op + exact fill + CPU consistent + exact_diff > 0 + 3/3 + fresh REPRODUCED -> CONFIRMED
    tier, note = GE.judge_exact(True, True, True, 4, 3, "REPRODUCED")
    assert tier == "confirmed", note

    # Non-exact fill or non-exact op or CPU inconsistent or 0 exact_diff or missing fresh -> SUSPECT
    assert GE.judge_exact(False, True, True, 4, 3, "REPRODUCED")[0] == "suspect"
    assert GE.judge_exact(True, False, True, 4, 3, "REPRODUCED")[0] == "suspect"
    assert GE.judge_exact(True, True, False, 4, 3, "REPRODUCED")[0] == "suspect"
    assert GE.judge_exact(True, True, True, 0, 3, "REPRODUCED")[0] == "suspect"
    assert GE.judge_exact(True, True, True, 4, 2, "REPRODUCED")[0] == "suspect"
    assert GE.judge_exact(True, True, True, 4, 3, "CLEAN")[0] == "suspect"


@pytest.mark.gpu
def test_live_ggml_exact_fill_and_strided_vs_contiguous_on_metal(tmp_path):
    """Live ggml Metal exact integer-fill + strided-vs-contiguous suite on out/build/llama.cpp-b13115."""
    src = ggml_src()
    build = src / "build"
    if not (src.is_dir() and build.is_dir()):
        pytest.skip("local llama.cpp checkout/build not present")
    res = GE.run_exact_suite(
        src, build,
        ops=["ADD", "SUB", "MUL", "MUL_MAT", "SUM", "SUM_ROWS", "CUMSUM", "MEAN", "DUP", "CONT", "CPY"],
        workdir=tmp_path,
    )
    assert res["ran"] >= 20, res
    # Every confirmed finding (if any) must carry a Lean verification note
    for f in res["findings"]:
        if f["tier"] == "confirmed":
            assert "verified" in f["lean"]
