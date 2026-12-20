"""Tests for the Mesa KosmicKrisp Metal driver bug ledger."""
from __future__ import annotations

import pytest

from airlean.paths import REPO
from eval.research.probes import driver_bugs


def test_driver_bug_ledger_documented():
    doc = (REPO / "docs" / "apple-gpu.md").read_text()
    for wa in (
        "KK_WORKAROUND_18",
        "KK_WORKAROUND_19",
        "KK_WORKAROUND_15",
        "KK_WORKAROUND_14",
        "KK_WORKAROUND_9",
    ):
        assert wa in doc


@pytest.mark.gpu
def test_driver_bug_probes_and_diffexec_rules():
    res = driver_bugs.run_all()
    assert res["kk18_barrier_stale_read"]["stale"] == 0
    assert res["kk19_indirect_tg_spill"]["mismatches_vs_direct"] == 0
    assert res["kk15_volatile_coherent"]["mismatches_volatile_coherent"] == 0

    from airlean.tools import doctor
    build = doctor.current_build()
    is_m4_272 = build is not None and build[0] == "Apple9" and build[1].startswith("27.2") and "M4 Pro" in build[3]

    # KK_WORKAROUND_14: safe math preserves NaN; relaxed math folds 0.0 < abs(NaN) on M4 Pro / 27.2.
    kk14 = res["kk14_nan_zero_fold"]
    assert kk14["reproduced_safe"] is False
    if is_m4_272:
        assert kk14["reproduced_relaxed"] is True

    # KK_WORKAROUND_9: loop sole-break reconverges all 32 lanes on M4 Pro / 27.2.
    kk9 = res["kk9_loop_break_reorder"]
    assert kk9["full_mask_lanes"] + kk9["single_bit_lanes"] <= 32
    if is_m4_272:
        assert kk9["full_mask_lanes"] == 32

    # Stage D (--diffexec) must produce zero false CONFIRMED/DEFINITE mismatches across all probes,
    # including KK_WORKAROUND_14 under MTLMathModeRelaxed (now marked APPROX) and KK_WORKAROUND_9.
    audit = driver_bugs.diffexec_audit()
    for name, row in audit.items():
        assert row["dispatches"] >= 1, f"{name} recorded 0 dispatches"
        assert row["clean"], f"{name} produced unexpected findings: {row['confirmed_or_definite']}"
