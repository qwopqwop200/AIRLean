"""Tests for PR-14 (V17b, V20, V21, V22):

* V20: `Sem/SpecUlp.lean` certified `Rat` interval oracle (no host `libm` dependency in `evalCall`),
  preserving DEFINITE findings on well-separated transcendental thresholds and SUSPECT on straddling
  or out-of-domain calls.
* V17b: `Nan/BirthRun.lean` `"afn"` fast-math flag handling on `fdiv` and per-line module lookup
  for `.ext` call fast-math flags (`air.divide.*`) without modifying `POp.ext`.
* V21: `Nan/Birth.lean` `ExtBOp` soundness (`birthExt_*`) and `Nan/ShadowRun.lean` non-tier-changing
  precursor diagnostic tags (`"unstable-branch"`, `"overflow-precursor"`).
* V22: `Bounds/Chain.lean` compositional bounds (`rmsBound`, `lnBound`, conditional `sdpaBound`)
  and `AxiomAudit.lean` / `docs/lean.md` registration.
"""
from __future__ import annotations

import math
from pathlib import Path

import numpy as np
import pytest
from air_ref import air_file
from air_ref.parse import parse_module
from test_precision import HDR, LOAD, MD, STORE
from test_sem_ir import DL

from airlean.checks import nan as nan_checks
from airlean.checks.precision import shadow_run
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.lean import nan as nanlean
from airlean.lean import stageb as leanstageb

ROOT = Path(__file__).resolve().parents[2]

DECLS = """
declare float @air.fast_exp.f32(float)
declare float @air.exp2.f32(float)
declare float @air.log.f32(float)
declare float @air.sin.f32(float)
declare float @air.fast_sin.f32(float)
declare float @air.sqrt.f32(float)
declare float @air.rsqrt.f32(float)
declare float @air.tanh.f32(float)
declare float @air.asinh.f32(float)
declare float @air.acosh.f32(float)
declare float @air.atanh.f32(float)
declare float @air.sinpi.f32(float)
declare float @air.cospi.f32(float)
declare float @air.tanpi.f32(float)
declare float @air.fast_asinh.f32(float)
declare float @air.fast_acosh.f32(float)
declare float @air.fast_atanh.f32(float)
declare float @air.fast_sinpi.f32(float)
declare float @air.pow.f32(float, float)
declare float @air.atan2.f32(float, float)
declare float @air.divide.f32(float, float)
declare half @air.exp.f16(half)
declare half @air.asinh.f16(half)
declare half @air.sinpi.f16(half)
"""


def _launch(body: str, inp: tuple[float, ...], *, n_out: int = 4):
    x = np.array(inp, np.float32)
    n = len(x)
    m = parse_module(DL + HDR + body + "\n}\n" + DECLS + MD, "pr14.ll")
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(n, 1, 1),
        threads_per_threadgroup=(n, 1, 1),
        buffers=[
            BufferBinding(0, 4 * n_out, data=bytes(4 * n_out), data_valid=True),
            BufferBinding(1, x.nbytes, data=x.tobytes(), data_valid=True),
        ],
    )
    return m, d


# ---------------------------------------------------------------------------
# V20: Sem/SpecUlp.lean Rat interval oracle
# ---------------------------------------------------------------------------


def test_v20_speculp_has_no_host_libm_calls():
    """`Sem/SpecUlp.lean` must not call host `Float` / `libm` functions."""
    src = (ROOT / "lean" / "AIRLean" / "Sem" / "SpecUlp.lean").read_text(encoding="utf-8")
    for forbidden in ("_root_.Float", "Float.math1", "Float.math2", "Float.toF64", "Float.ofF64", "Float.finf"):
        assert forbidden not in src, f"unexpected host Float reference `{forbidden}` in SpecUlp.lean"


@pytest.mark.parametrize(
    "call_ir,inp,thresh,expect_oob",
    [
        # Well-separated fast_exp(2.0) ~= 7.389 > 5.0 -> OOB write at index 10 is DEFINITE
        ("%r = call float @air.fast_exp.f32(float %x)", (2.0,), "5.0", True),
        # Clean twin: fast_exp(2.0) > 10.0 is false -> stays in-bounds at index 0
        ("%r = call float @air.fast_exp.f32(float %x)", (2.0,), "10.0", False),
        # log(20.0) ~= 2.9957 > 2.5 -> DEFINITE OOB
        ("%r = call float @air.log.f32(float %x)", (20.0,), "2.5", True),
        # sin(1.0) ~= 0.8415 > 0.5 -> DEFINITE OOB
        ("%r = call float @air.sin.f32(float %x)", (1.0,), "0.5", True),
        # rsqrt(0.25) = 2.0 > 1.5 -> DEFINITE OOB
        ("%r = call float @air.rsqrt.f32(float %x)", (0.25,), "1.5", True),
        # tanh(2.0) ~= 0.964 > 0.5 -> DEFINITE OOB
        ("%r = call float @air.tanh.f32(float %x)", (2.0,), "0.5", True),
        # pow(2.0, 3.0) = 8.0 > 5.0 -> DEFINITE OOB
        ("%r = call float @air.pow.f32(float %x, float 3.0)", (2.0,), "5.0", True),
        # atan2(1.0, 1.0) ~= 0.7854 > 0.5 -> DEFINITE OOB
        ("%r = call float @air.atan2.f32(float %x, float 1.0)", (1.0,), "0.5", True),
        # Extended precise transcendentals (asinh/acosh/atanh/sinpi/cospi/tanpi): buggy + clean pairs
        ("%r = call float @air.asinh.f32(float %x)", (2.0,), "1.0", True),
        ("%r = call float @air.asinh.f32(float %x)", (2.0,), "2.0", False),
        ("%r = call float @air.acosh.f32(float %x)", (2.0,), "1.0", True),
        ("%r = call float @air.acosh.f32(float %x)", (2.0,), "2.0", False),
        ("%r = call float @air.atanh.f32(float %x)", (0.5,), "0.25", True),
        ("%r = call float @air.atanh.f32(float %x)", (0.5,), "0.75", False),
        ("%r = call float @air.sinpi.f32(float %x)", (0.25,), "0.5", True),
        ("%r = call float @air.sinpi.f32(float %x)", (0.25,), "0.875", False),
        ("%r = call float @air.cospi.f32(float %x)", (0.25,), "0.5", True),
        ("%r = call float @air.cospi.f32(float %x)", (0.25,), "0.875", False),
        ("%r = call float @air.tanpi.f32(float %x)", (0.25,), "0.5", True),
        ("%r = call float @air.tanpi.f32(float %x)", (0.25,), "1.5", False),
    ],
)
def test_v20_speculp_rat_oracle_definite_and_clean_pairs(call_ir, inp, thresh, expect_oob):
    body = (
        LOAD
        + f"  {call_ir}\n"
        + f"  %c = fcmp ogt float %r, {thresh}\n"
        + "  %idx = select i1 %c, i32 10, i32 0\n"
        + "  %p = getelementptr inbounds float, float addrspace(1)* %out, i32 %idx\n"
        + "  store float 1.0, float addrspace(1)* %p, align 4\n"
        + "  ret void"
    )
    m, d = _launch(body, inp, n_out=4)
    findings = leanstageb.run_dispatch(air_file(m), d).findings
    oobs = [f for f in findings if f.kind == "oob-write"]
    if expect_oob:
        assert oobs and any(f.tier == DEFINITE for f in oobs), findings
    else:
        assert not oobs, findings


def test_v20_speculp_straddling_or_out_of_domain_stays_suspect():
    """Fast sin outside [-pi, pi] and straddling exp2 threshold must fail closed to SUSPECT."""
    # fast_sin(4.0): |4.0| > pi, MSL §7.4 gives no ULP guarantee -> must NOT be DEFINITE
    body_ood = (
        LOAD
        + "  %r = call float @air.fast_sin.f32(float %x)\n"
        + "  %c = fcmp olt float %r, 0.0\n"
        + "  %idx = select i1 %c, i32 10, i32 0\n"
        + "  %p = getelementptr inbounds float, float addrspace(1)* %out, i32 %idx\n"
        + "  store float 1.0, float addrspace(1)* %p, align 4\n"
        + "  ret void"
    )
    m, d = _launch(body_ood, (4.0,), n_out=4)
    findings = leanstageb.run_dispatch(air_file(m), d).findings
    assert not any(f.tier == DEFINITE for f in findings), findings

    # exp2(log2(3.0)) straddles integer 3.0 -> fptosi cannot collapse -> must NOT be DEFINITE
    body_straddle = (
        LOAD
        + "  %r = call float @air.exp2.f32(float %x)\n"
        + "  %i = fptosi float %r to i32\n"
        + "  %idx = add i32 %i, 8\n"
        + "  %p = getelementptr inbounds float, float addrspace(1)* %out, i32 %idx\n"
        + "  store float 1.0, float addrspace(1)* %p, align 4\n"
        + "  ret void"
    )
    m2, d2 = _launch(body_straddle, (float(np.float32(math.log2(3.0))),), n_out=4)
    findings2 = leanstageb.run_dispatch(air_file(m2), d2).findings
    assert not any(f.tier == DEFINITE for f in findings2), findings2


def test_v20_speculp_half_precision():
    """Half-precision `air.exp.f16` encloses soundly via `encloseRat .half`."""
    body = (
        LOAD
        + "  %h = fptrunc float %x to half\n"
        + "  %r = call half @air.exp.f16(half %h)\n"
        + "  %c = fcmp ogt half %r, 0xH4500\n"  # exp(2.0) ~= 7.39 > 5.0 (0x4500)
        + "  %idx = select i1 %c, i32 10, i32 0\n"
        + "  %p = getelementptr inbounds float, float addrspace(1)* %out, i32 %idx\n"
        + "  store float 1.0, float addrspace(1)* %p, align 4\n"
        + "  ret void"
    )
    m, d = _launch(body, (2.0,), n_out=4)
    findings = leanstageb.run_dispatch(air_file(m), d).findings
    assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in findings), findings


@pytest.mark.parametrize(
    "call_ir,inp,thresh",
    [
        # fast_asinh/fast_acosh/fast_atanh/fast_sinpi have unbounded/cross-gen error -> SUSPECT
        ("%r = call float @air.fast_asinh.f32(float %x)", (2.0,), "1.0"),
        ("%r = call float @air.fast_acosh.f32(float %x)", (2.0,), "1.0"),
        ("%r = call float @air.fast_atanh.f32(float %x)", (0.5,), "0.25"),
        ("%r = call float @air.fast_sinpi.f32(float %x)", (0.25,), "0.5"),
        # Near zero crossings (sinpi(0), cospi(0.5)) and out-of-domain (acosh(0.5), atanh(1.0)) -> SUSPECT
        ("%r = call float @air.sinpi.f32(float %x)", (0.0,), "-0.5"),
        ("%r = call float @air.cospi.f32(float %x)", (0.5,), "-0.5"),
        ("%r = call float @air.acosh.f32(float %x)", (0.5,), "0.0"),
        ("%r = call float @air.atanh.f32(float %x)", (1.0,), "0.0"),
    ],
)
def test_v20_speculp_extended_fast_and_unsafe_domains_fail_closed(call_ir, inp, thresh):
    """Fast inverse hyperbolic / *pi variants and near-zero / out-of-domain inputs fail closed."""
    body = (
        LOAD
        + f"  {call_ir}\n"
        + f"  %c = fcmp ogt float %r, {thresh}\n"
        + "  %idx = select i1 %c, i32 10, i32 0\n"
        + "  %p = getelementptr inbounds float, float addrspace(1)* %out, i32 %idx\n"
        + "  store float 1.0, float addrspace(1)* %p, align 4\n"
        + "  ret void"
    )
    m, d = _launch(body, inp, n_out=4)
    findings = leanstageb.run_dispatch(air_file(m), d).findings
    assert not any(f.tier == DEFINITE for f in findings), findings


@pytest.mark.parametrize(
    "callee,inp,thresh_hex",
    [
        ("@air.asinh.f16", (2.0,), "0xH3C00"),   # asinh(2.0) ~= 1.4436 > 1.0
        ("@air.sinpi.f16", (0.25,), "0xH3800"),  # sinpi(0.25) ~= 0.7071 > 0.5
    ],
)
def test_v20_speculp_extended_half_precision(callee, inp, thresh_hex):
    """Half-precision `asinh` and `sinpi` enclose soundly via `encloseRat .half`."""
    body = (
        LOAD
        + "  %h = fptrunc float %x to half\n"
        + f"  %r = call half {callee}(half %h)\n"
        + f"  %c = fcmp ogt half %r, {thresh_hex}\n"
        + "  %idx = select i1 %c, i32 10, i32 0\n"
        + "  %p = getelementptr inbounds float, float addrspace(1)* %out, i32 %idx\n"
        + "  store float 1.0, float addrspace(1)* %p, align 4\n"
        + "  ret void"
    )
    m, d = _launch(body, inp, n_out=4)
    findings = leanstageb.run_dispatch(air_file(m), d).findings
    assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in findings), findings


# ---------------------------------------------------------------------------
# V17b: Nan/BirthRun.lean fast-math flag propagation (without modifying POp.ext)
# ---------------------------------------------------------------------------


def test_v17b_pop_ext_unchanged():
    """TRAP #6 guard: `POp.ext` constructor must retain its 3-field signature."""
    eval_src = (ROOT / "lean" / "AIRLean" / "Sem" / "Eval.lean").read_text(encoding="utf-8")
    assert "| ext (name : String) (ret : Ty) (args : Array Opnd)" in eval_src


def test_v17b_birthrun_fdiv_afn_and_ext_call_flags():
    """`fdiv afn` and `call fast/afn @air.divide.f32` propagate `"fast": True` in `--births`."""
    # 1) fdiv afn -> fast: True, cause: "overflow (fast-math)"
    body_afn = LOAD + "  %v = fdiv afn float %x, 0.0078125\n" + STORE
    m_afn, d_afn = _launch(body_afn, (3.0e38,))
    r_afn = nanlean.observe(air_file(m_afn), d_afn, "births", "all")
    assert r_afn["stopped"] is None and r_afn["births"]
    assert r_afn["births"][0].get("fast") is True
    births_afn, _ = nan_checks.nan_births(d_afn, air_file(m_afn))
    assert births_afn and births_afn[0]["cause"] == "overflow (fast-math)"

    # 2) Plain IEEE fdiv -> fast absent, cause: "overflow"
    body_ieee = LOAD + "  %v = fdiv float %x, 0.0078125\n" + STORE
    m_ieee, d_ieee = _launch(body_ieee, (3.0e38,))
    r_ieee = nanlean.observe(air_file(m_ieee), d_ieee, "births", "all")
    assert r_ieee["stopped"] is None and r_ieee["births"]
    assert "fast" not in r_ieee["births"][0]
    births_ieee, _ = nan_checks.nan_births(d_ieee, air_file(m_ieee))
    assert births_ieee and births_ieee[0]["cause"] == "overflow"

    # 3) call fast @air.divide.f32 -> fast: True via module line map (without modifying POp.ext)
    body_div_fast = LOAD + "  %v = call fast float @air.divide.f32(float %x, float 0.0078125)\n" + STORE
    m_df, d_df = _launch(body_div_fast, (3.0e38,))
    r_df = nanlean.observe(air_file(m_df), d_df, "births", "all")
    assert r_df["stopped"] is None and r_df["births"]
    assert r_df["births"][0].get("fast") is True
    births_df, _ = nan_checks.nan_births(d_df, air_file(m_df))
    assert births_df and births_df[0]["cause"] == "overflow (fast-math)"

    # 4) call afn @air.divide.f32 -> fast: True
    body_div_afn = LOAD + "  %v = call afn float @air.divide.f32(float %x, float 0.0078125)\n" + STORE
    m_da, d_da = _launch(body_div_afn, (3.0e38,))
    r_da = nanlean.observe(air_file(m_da), d_da, "births", "all")
    assert r_da["stopped"] is None and r_da["births"]
    assert r_da["births"][0].get("fast") is True

    # 5) Plain call @air.divide.f32 -> fast absent, cause: "overflow"
    body_div_plain = LOAD + "  %v = call float @air.divide.f32(float %x, float 0.0078125)\n" + STORE
    m_dp, d_dp = _launch(body_div_plain, (3.0e38,))
    r_dp = nanlean.observe(air_file(m_dp), d_dp, "births", "all")
    assert r_dp["stopped"] is None and r_dp["births"]
    assert "fast" not in r_dp["births"][0]
    births_dp, _ = nan_checks.nan_births(d_dp, air_file(m_dp))
    assert births_dp and births_dp[0]["cause"] == "overflow"


# ---------------------------------------------------------------------------
# V21: Nan/Birth.lean ExtBOp + Nan/ShadowRun.lean precursor tags
# ---------------------------------------------------------------------------


def test_v21_nancheck_extbop_causes_and_refusals():
    """`nancheck` classifies extended `ExtBOp` causes and refuses impossible NaNs."""
    b = nanlean.bits
    reqs = [
        # air.divide 0/0 (FTZ)
        {
            "op": "birth", "inst": "call", "callee": "air.divide.f32", "kind": "float",
            "fast": False, "ftz": True,
            "operands": [[b(0.0)], [b(1e-40)]], "result": [b(math.nan)],
        },
        # fdiv fast reciprocal overflow (0 / non-zero -> NaN)
        {
            "op": "birth", "inst": "fdiv", "callee": "", "kind": "float",
            "fast": True, "ftz": True,
            "operands": [[b(0.0)], [b(3.0e38)]], "result": [b(math.nan)],
        },
        # air.rsqrt of negative -> rsqrt of a negative
        {
            "op": "birth", "inst": "call", "callee": "air.rsqrt.f32", "kind": "float",
            "fast": False, "ftz": True,
            "operands": [[b(-4.0)]], "result": [b(math.nan)],
        },
        # air.rsqrt of positive -> NaN refused (None)
        {
            "op": "birth", "inst": "call", "callee": "air.rsqrt.f32", "kind": "float",
            "fast": False, "ftz": True,
            "operands": [[b(4.0)]], "result": [b(math.nan)],
        },
        # air.convert.f.f16.f.f32 NaN refused (None)
        {
            "op": "birth", "inst": "call", "callee": "air.convert.f.f16.f.f32", "kind": "half",
            "fast": False, "ftz": True,
            "operands": [[b(1.0)]], "result": [b(math.nan)],
        },
        # air.log.f32 of negative -> log of a negative
        {
            "op": "birth", "inst": "call", "callee": "air.log.f32", "kind": "float",
            "fast": False, "ftz": True,
            "operands": [[b(-1.0)]], "result": [b(math.nan)],
        },
        # air.log.f32 of FTZ zero -> log of zero (FTZ)
        {
            "op": "birth", "inst": "call", "callee": "air.log.f32", "kind": "float",
            "fast": False, "ftz": True,
            "operands": [[b(1e-40)]], "result": [b(-math.inf)],
        },
    ]
    ans = nanlean.ask(reqs)
    assert [a["cause"] for a in ans] == [
        "0/0 (FTZ)",
        "fast-math reciprocal overflow",
        "rsqrt of a negative",
        None,
        None,
        "log of a negative",
        "log of zero (FTZ)",
    ]


def test_v21_shadowrun_unstable_branch_precursor():
    """Rounding absorption flips `fcmp ogt %v, 0.0` vs exact shadow -> `"unstable-branch"` tag."""
    body_flip = (
        LOAD
        + "  %a = fadd float %x, 1.0e8\n"
        + "  %b = fsub float %a, 1.0e8\n"
        + "  %c = fcmp ogt float %b, 0.0\n"
        + "  %v = select i1 %c, float 1.0, float 0.0\n"
        + STORE
    )
    m, d = _launch(body_flip, (0.3, 1.7, 2.9, 3.3))
    r = nanlean.observe(air_file(m), d, "precision")
    assert r["stopped"] is None
    tags = [p for p in r["precursors"] if p["tag"] == "unstable-branch"]
    assert len(tags) == 1
    assert tags[0]["op"] == "fcmp"
    assert tags[0]["kind"] == "float"
    assert tags[0]["count"] == 4
    assert tags[0]["detail"] == "computed-false-exact-true"
    # Non-tier-changing: precision.shadow_run findings remain SUSPECT
    fs, _ = shadow_run(air_file(m), d)
    assert all(f.tier == SUSPECT for f in fs)

    # Clean twin: no rounding flip -> zero unstable-branch precursors
    body_clean = (
        LOAD
        + "  %a = fadd float %x, 1.0\n"
        + "  %b = fsub float %a, 1.0\n"
        + "  %c = fcmp ogt float %b, 0.0\n"
        + "  %v = select i1 %c, float 1.0, float 0.0\n"
        + STORE
    )
    m2, d2 = _launch(body_clean, (0.3, 1.7, 2.9, 3.3))
    r2 = nanlean.observe(air_file(m2), d2, "precision")
    assert not [p for p in r2["precursors"] if p["tag"] == "unstable-branch"]


def test_v21_shadowrun_overflow_precursor():
    """Entering top finite binade or overflowing with finite shadow emits `"overflow-precursor"`."""
    # Case 1: near-max-finite in half (200.0 * 200.0 = 40000.0 >= 2^15 = 32768)
    body_near = (
        LOAD
        + "  %h = fptrunc float %x to half\n"
        + "  %sq = fmul half %h, %h\n"
        + "  %v = fpext half %sq to float\n"
        + STORE
    )
    m, d = _launch(body_near, (200.0,))
    r = nanlean.observe(air_file(m), d, "precision")
    assert r["stopped"] is None
    ovfs = [p for p in r["precursors"] if p["tag"] == "overflow-precursor"]
    assert len(ovfs) == 1
    assert ovfs[0]["op"] == "fmul" and ovfs[0]["kind"] == "half"
    assert ovfs[0]["detail"] == "near-max-finite"

    # Case 2: finite-shadow overflow in half (300.0 * 300.0 = 90000.0 -> +Inf in half, finite in Rat)
    m_inf, d_inf = _launch(body_near, (300.0,))
    r_inf = nanlean.observe(air_file(m_inf), d_inf, "precision")
    assert r_inf["stopped"] is None
    ovfs_inf = [p for p in r_inf["precursors"] if p["tag"] == "overflow-precursor"]
    assert len(ovfs_inf) == 1
    assert ovfs_inf[0]["op"] == "fmul" and ovfs_inf[0]["kind"] == "half"
    assert ovfs_inf[0]["detail"] == "finite-shadow-overflow"

    # Clean twin: 2.0 * 2.0 = 4.0 -> no overflow-precursor
    m_ok, d_ok = _launch(body_near, (2.0,))
    r_ok = nanlean.observe(air_file(m_ok), d_ok, "precision")
    assert not [p for p in r_ok["precursors"] if p["tag"] == "overflow-precursor"]


# ---------------------------------------------------------------------------
# V22: Bounds/Chain.lean registration & compositional numerical verification
# ---------------------------------------------------------------------------


def test_v22_chain_theorems_audited_and_documented():
    """All PR-14 headline theorems are listed in `AxiomAudit.lean` and `docs/lean.md`."""
    audit = (ROOT / "lean" / "AxiomAudit.lean").read_text(encoding="utf-8")
    doc = (ROOT / "docs" / "lean.md").read_text(encoding="utf-8")
    expected = [
        ("AIRLean.Sem.SpecUlp.decodeRat_ordKey_mono", "decodeRat_ordKey_mono"),
        ("AIRLean.Sem.SpecUlp.encloseRat_sound", "encloseRat_sound"),
        ("AIRLean.Sem.SpecUlp.encloseRat_mem_rat", "encloseRat_mem_rat"),
        ("AIRLean.Nan.birthExt_impossible", "birthExt_impossible"),
        ("AIRLean.Nan.birthExt_cause", "birthExt_cause"),
        ("AIRLean.Nan.birthExt_domain_cause", "birthExt_domain_cause"),
        ("AIRLean.Nan.ShadowRun.unstableBranchLane_exact_false", "unstableBranchLane_exact_false"),
        ("AIRLean.Bounds.rmsG_sound", "rmsG_sound"),
        ("AIRLean.Bounds.rmsBound_sound", "rmsBound_sound"),
        ("AIRLean.Bounds.lnG_sound", "lnG_sound"),
        ("AIRLean.Bounds.lnBound_sound", "lnBound_sound"),
        ("AIRLean.Bounds.sdpaDs_sound", "sdpaDs_sound"),
        ("AIRLean.Bounds.sdpaChain_sound", "sdpaChain_sound"),
        ("AIRLean.Bounds.sdpaBound_sound", "sdpaBound_sound"),
    ]
    for fq, short in expected:
        assert fq in audit, f"missing `{fq}` in AxiomAudit.lean"
        assert short in doc, f"missing `{short}` in docs/lean.md"


def test_v22_bounds_gen_encloses_rmsnorm_layernorm_sdpa():
    """Compositional `rmsBound`, `lnBound`, and `sdpaBound` enclose float16/float32 kernels."""
    from airlean.fuzz import bounds_gen

    rng = np.random.default_rng(14)
    u32 = 2.0 ** -24
    u16 = 2.0 ** -11
    tau16 = 2.0 ** -24

    # 1) RMSNorm (float32 accum -> float16 output)
    x64 = rng.standard_normal(64)
    w64 = rng.standard_normal(64)
    eps = 1e-5
    x16 = x64.astype(np.float16).astype(np.float64)
    w16 = w64.astype(np.float16).astype(np.float64)
    S = float(np.sum(x16 * x16))
    r_exact = x16 * w16 / math.sqrt(S / 64.0 + eps)
    # Simulate float32 accum -> float16 output
    x32 = x16.astype(np.float32)
    rms32 = np.float32(1.0) / np.sqrt(np.mean(x32 * x32, dtype=np.float32) + np.float32(eps))
    y16 = ((x32 * rms32).astype(np.float16) * w16.astype(np.float16)).astype(np.float64)
    b_rms = bounds_gen.rms_bound(64.0, u32, u16, S, 0.0, eps, tau16, np.abs(r_exact))
    assert np.all(np.abs(y16 - r_exact) <= b_rms)

    # 2) LayerNorm (float32 accum -> float16 output)
    b64 = rng.standard_normal(64).astype(np.float16).astype(np.float64)
    mean64 = float(np.mean(x16))
    S2 = float(np.sum((x16 - mean64) ** 2))
    A = float(np.sum(np.abs(x16)))
    rs64 = 1.0 / math.sqrt(S2 / 64.0 + eps)
    ln_exact = w16 * ((x16 - mean64) * rs64) + b64
    m32 = np.mean(x32, dtype=np.float32)
    d32 = x32 - m32
    v32 = np.mean(d32 * d32, dtype=np.float32)
    z16 = (d32 * (np.float32(1.0) / np.sqrt(v32 + np.float32(eps)))).astype(np.float16)
    ln16 = (w16.astype(np.float16) * z16 + b64.astype(np.float16)).astype(np.float64)
    b_ln = bounds_gen.ln_bound(
        64.0, u32, u16, A, S2, 0.0, eps, tau16,
        np.abs(x16 - mean64), rs64, np.abs(w16), np.abs(ln_exact),
    )
    assert np.all(np.abs(ln16 - ln_exact) <= b_ln)

    # 3) Conditional SDPA (Dh=32, T=16, bounded logits)
    Dh, T = 32, 16
    scale = 1.0 / math.sqrt(Dh)
    q = rng.standard_normal(Dh).astype(np.float16).astype(np.float64)
    K = rng.standard_normal((T, Dh)).astype(np.float16).astype(np.float64)
    V = rng.standard_normal((T, Dh)).astype(np.float16).astype(np.float64)
    scores64 = (K @ q) * scale
    scores64 = scores64 - np.max(scores64)
    P64 = np.exp(scores64) / np.sum(np.exp(scores64))
    out64 = P64 @ V
    # Float16 QK^T + float32 softmax + float16 PV
    q16, K16, V16 = q.astype(np.float16), K.astype(np.float16), V.astype(np.float16)
    s16 = (K16.astype(np.float32) @ q16.astype(np.float32)) * np.float32(scale)
    s16 = s16 - np.max(s16)
    P32 = np.exp(s16) / np.sum(np.exp(s16))
    out16 = (P32.astype(np.float16) @ V16).astype(np.float64)
    A_scores = scale * np.sum(np.abs(K * q), axis=1)
    ds = bounds_gen.sdpa_ds(float(Dh), u16, A_scores, np.abs(scores64), 0.0)
    E = math.expm1(2.0 * float(np.max(ds)))
    Pv = P64 @ np.abs(V)
    ul = np.maximum(np.abs(out64) * (2.0 * u16), tau16)
    b_sdpa = bounds_gen.sdpa_bound(E, float(T), u16, Pv, ul)
    assert np.all(np.abs(out16 - out64) <= b_sdpa)
