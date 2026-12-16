"""Tests for identity-sentinel lint and variant query generation (#54 / B3 + L9)."""
from __future__ import annotations

import math
from pathlib import Path

import numpy as np
import pytest

from airlean.air.lint import sentinel_leads
from airlean.dispatch import SUSPECT, Finding
from airlean.fuzz import leanfuzz
from airlean.fuzz.opbase import Case, Mismatch
from airlean.fuzz.sentinel_variant import beyond_sentinel, cases_for_lead

_BUGGY_MAX_PHI_IR = """\
target triple = "air64-apple-macosx26.0.0"

declare float @air.simd_max.f32(float)

define void @sdpa_vector_2pass_1_float_64_64_maskfloat(float %x, i1 %cond) {
entry:
  br i1 %cond, label %loop, label %join
loop:
  br label %join
join:
  %acc = phi float [ %x, %loop ], [ -1.000000e+09, %entry ]
  %m = call float @air.simd_max.f32(float %acc)
  ret void
}
"""

_FIXED_MAX_INF_IR = """\
target triple = "air64-apple-macosx26.0.0"

declare float @air.simd_max.f32(float)

define void @sdpa_vector_2pass_1_float_64_64_maskfloat(float %x, i1 %cond) {
entry:
  br i1 %cond, label %loop, label %join
loop:
  br label %join
join:
  %acc = phi float [ %x, %loop ], [ 0xFFF0000000000000, %entry ]
  %m = call float @air.simd_max.f32(float %acc)
  ret void
}
"""

_BUGGY_MIN_SELECT_IR = """\
target triple = "air64-apple-macosx26.0.0"

declare float @air.simd_min.f32(float)

define void @min_reduce_f32(float %x, i1 %inbounds) {
entry:
  %v = select i1 %inbounds, float %x, float 1.000000e+09
  %m = call float @air.simd_min.f32(float %v)
  ret void
}
"""

_FIXED_MIN_INF_IR = """\
target triple = "air64-apple-macosx26.0.0"

declare float @air.simd_min.f32(float)

define void @min_reduce_f32(float %x, i1 %inbounds) {
entry:
  %v = select i1 %inbounds, float %x, float 0x7FF0000000000000
  %m = call float @air.simd_min.f32(float %v)
  ret void
}
"""

_SMALL_CLAMP_AND_WRONG_SIGN_IR = """\
target triple = "air64-apple-macosx26.0.0"

declare float @air.fmax.f32(float, float)
declare float @air.simd_max.f32(float)
declare float @air.simd_min.f32(float)

define void @clean_ops(float %x, i1 %c) {
entry:
  %relu = call float @air.fmax.f32(float %x, float 0.000000e+00)
  %clamp = call float @air.fmax.f32(float %x, float -1.000000e+00)
  %pos = select i1 %c, float %x, float 1.000000e+09
  %m1 = call float @air.simd_max.f32(float %pos)
  %neg = select i1 %c, float %x, float -1.000000e+09
  %m2 = call float @air.simd_min.f32(float %neg)
  ret void
}
"""

_DIRECT_LITERAL_IR = """\
target triple = "air64-apple-macosx26.0.0"

declare float @air.fmax.f32(float, float)

define void @direct_sentinel(float %x) {
entry:
  %m = call float @air.fmax.f32(float %x, float -1.000000e+09)
  ret void
}
"""


def test_sentinel_lint_buggy_vs_fixed_max_phi():
    buggy = sentinel_leads(_BUGGY_MAX_PHI_IR)["sdpa_vector_2pass_1_float_64_64_maskfloat"]
    assert len(buggy) == 1
    f = buggy[0]
    assert f.tier == SUSPECT
    assert f.kind == "lint-lead"
    assert f.details["rule"] == "identity-sentinel"
    assert f.details["dir"] == "max"
    assert f.details["callee"] == "air.simd_max.f32"
    assert math.isclose(f.details["sentinel"], -1e9, rel_tol=1e-6)

    fixed = sentinel_leads(_FIXED_MAX_INF_IR)["sdpa_vector_2pass_1_float_64_64_maskfloat"]
    assert fixed == []


def test_sentinel_lint_buggy_vs_fixed_min_select():
    buggy = sentinel_leads(_BUGGY_MIN_SELECT_IR)["min_reduce_f32"]
    assert len(buggy) == 1
    f = buggy[0]
    assert f.tier == SUSPECT
    assert f.details["dir"] == "min"
    assert math.isclose(f.details["sentinel"], 1e9, rel_tol=1e-6)

    fixed = sentinel_leads(_FIXED_MIN_INF_IR)["min_reduce_f32"]
    assert fixed == []


def test_sentinel_lint_ignores_small_clamps_and_wrong_sign():
    assert sentinel_leads(_SMALL_CLAMP_AND_WRONG_SIGN_IR)["clean_ops"] == []


def test_sentinel_lint_direct_literal():
    got = sentinel_leads(_DIRECT_LITERAL_IR)["direct_sentinel"]
    assert len(got) == 1
    assert got[0].tier == SUSPECT
    assert got[0].details["dir"] == "max"
    assert math.isclose(got[0].details["sentinel"], -1e9, rel_tol=1e-6)


def test_beyond_sentinel_and_cases_for_lead():
    lo = beyond_sentinel(-1e9, "max", "float32")
    assert lo is not None and lo < -1e9 and math.isfinite(lo)
    assert lo == -float(2 ** 30)

    hi = beyond_sentinel(1e9, "min", "float32")
    assert hi is not None and hi > 1e9 and math.isfinite(hi)
    assert hi == float(2 ** 30)

    assert beyond_sentinel(-float("inf"), "max", "float32") is None
    assert beyond_sentinel(-1e9, "max", "float16") is None

    sdpa_lead = sentinel_leads(_BUGGY_MAX_PHI_IR)["sdpa_vector_2pass_1_float_64_64_maskfloat"][0]
    cases = cases_for_lead(sdpa_lead, lib="torch")
    assert len(cases) == 1
    c = cases[0]
    assert c.op == "sdpa"
    assert c.params["mask"] == "additive"
    assert c.inputs["k"].shape[-2] >= 1024
    assert c.inputs["q"].shape[-2] <= 8
    assert float(np.max(c.inputs["m"])) < -1e9

    min_lead = sentinel_leads(_BUGGY_MIN_SELECT_IR)["min_reduce_f32"][0]
    mcases = cases_for_lead(min_lead, lib="torch")
    assert len(mcases) == 1
    assert mcases[0].op == "min"
    from airlean.fuzz import ops
    assert ops.get("torch", mcases[0].op) is not None
    assert ops.get("mlx", mcases[0].op) is not None
    assert float(np.min(mcases[0].inputs["x"])) > 1e9

    # Non-sentinel lead yields no variant cases.
    other = Finding(kind="lint-lead", tier=SUSPECT, kernel="k", message="x",
                    details={"source": "lint", "rule": "barrier-uniformity"})
    assert cases_for_lead(other, lib="torch") == []


def test_lean_fuzzcheck_sdpa_exact_uniform_mask():
    """kSdpa in Lean confirms a finite-sentinel failure (got=0 vs expected=2.5) and accepts got=2.5."""
    from airlean.fuzz import ops
    spec = ops.get("torch", "sdpa")
    q = np.zeros((1, 2, 1, 64), dtype=np.float32)
    k = np.zeros((1, 2, 1024, 64), dtype=np.float32)
    v = np.full((1, 2, 1024, 64), 2.5, dtype=np.float32)
    m = np.full((1, 2, 1, 1024), -float(2 ** 30), dtype=np.float32)
    case = Case("sdpa", "torch", "float32", {"q": q, "k": k, "v": v, "m": m},
                params={"scale": 0.125, "mask": "additive"})
    refs = spec.ref(case.inputs, case.params, case)
    sample = [((0, 0, 0, 0), 0.0, 2.5, 1e-3)]
    mm_bad = Mismatch("value", n_bad=128, n_total=128, got=0.0, exp=2.5,
                      where=[0, 0, 0, 0], sample=sample)
    ok_bad, note_bad, *_ = leanfuzz.decide(spec, case, [np.zeros((1, 2, 1, 64), dtype=np.float32)], refs, mm_bad)
    assert ok_bad is True and "verified:" in note_bad

    sample_ok = [((0, 0, 0, 0), 2.5, 2.5, 1e-3)]
    mm_ok = Mismatch("value", n_bad=0, n_total=128, got=2.5, exp=2.5,
                     where=[0, 0, 0, 0], sample=sample_ok)
    ok_ok, *_ = leanfuzz.decide(spec, case, [np.full((1, 2, 1, 64), 2.5, dtype=np.float32)], refs, mm_ok)
    assert ok_ok is False


@pytest.mark.gpu
def test_live_b_torch201745_detection():
    """End-to-end live check: B-torch201745 detects pytorch#201745 at CONFIRMED on torch215."""
    from airlean import bench
    if not Path(bench.VENVS["torch215"]).exists():
        pytest.skip("out/venvs/torch215 not installed")
    case = next(c for c in bench.registry() if c.id == "B-torch201745")
    res = bench.execute(case, timeout=120, workers=1)
    assert res.status == bench.DETECTED
    assert res.tier == "CONFIRMED"
    assert res.known == "pytorch#201745"
    assert res.labelled_known is True
