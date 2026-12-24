"""Audit-27 Wave 2B tests: Stage C alloca lifetime/post-return UAF (`dead-object`),
`symbolic-sizes` `pre_sha256`, 25 canonical assumptions, exhaustive `Trust.lean`,
`refineTriggerStates`, `Trust.citedTheorems`, and `ProfileMonotone.lean`.
"""
from __future__ import annotations

import hashlib
import re

import numpy as np
import pytest
from air_ref import air_file
from air_ref.parse import parse_module
from test_sem_ir import DECLS, DL, HDR, MD
from test_symb import IR_DECLS, assert_safe

from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.lean import verdict
from airlean.paths import REPO
from airlean.report.lint_report import CANONICAL_ASSUMPTION_IDS, check_report
from airlean.symb import bv, check_all_threads, check_symbolic_sizes

ASSUMPTIONS_LEAN = REPO / "lean" / "AIRLean" / "Verdict" / "Assumptions.lean"
TRUST_LEAN = REPO / "lean" / "AIRLean" / "Verdict" / "Trust.lean"
PROFILE_MONOTONE_LEAN = REPO / "lean" / "AIRLean" / "Verdict" / "ProfileMonotone.lean"
AXIOM_AUDIT_LEAN = REPO / "lean" / "AxiomAudit.lean"

NEW_ASSUMPTION_IDS = frozenset({
    "A-HOST-CONTRACT",
    "A-IDEAL-REAL",
    "A-PROVE-DISJOINT-BUFS",
    "A-OPAQUE-POINTWISE",
})


def _module(body: str, helpers: str = "", n: int = 4):
    src = DL + helpers + HDR + body + "\n}\n" + IR_DECLS + DECLS + MD
    mod = parse_module(src, "audit27.ll")
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(n, 1, 1),
        threads_per_threadgroup=(n, 1, 1),
        buffers=[
            BufferBinding(0, n * 4, data=np.zeros(n, np.int32).tobytes(), data_valid=True),
            BufferBinding(1, n * 4, data=np.arange(n, dtype=np.int32).tobytes(), data_valid=True),
        ],
    )
    return mod, d


# --------------------------------------------------------------------------- 1. P0-16a: Stage C alloca UAF


@pytest.mark.lean
def test_stagec_lifetime_end_alloca_uaf_buggy_fixed():
    """Stage C detects and proves via `--air` a read after `llvm.lifetime.end` (`dead-object`),
    and reports `safe-for-this-launch` for the fixed twin that reads before `llvm.lifetime.end`."""
    buggy = """entry:
  %a = alloca i32, align 4
  %a8 = bitcast i32* %a to i8*
  call void @llvm.lifetime.start.p0i8(i64 4, i8* %a8)
  store i32 7, i32* %a, align 4
  call void @llvm.lifetime.end.p0i8(i64 4, i8* %a8)
  %v = load i32, i32* %a, align 4
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %p, align 4
  ret void"""
    fixed = """entry:
  %a = alloca i32, align 4
  %a8 = bitcast i32* %a to i8*
  call void @llvm.lifetime.start.p0i8(i64 4, i8* %a8)
  store i32 7, i32* %a, align 4
  %v = load i32, i32* %a, align 4
  call void @llvm.lifetime.end.p0i8(i64 4, i8* %a8)
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %p, align 4
  ret void"""

    mod_b, d_b = _module(buggy)
    r_bug = check_all_threads(air_file(mod_b), d_b, use_cache=False)
    assert r_bug.verdict == "violation-confirmed", (r_bug.verdict, r_bug.stats, r_bug.findings)
    defs = [f for f in r_bug.findings if f.tier == DEFINITE]
    assert defs, r_bug.findings
    assert any(f.details.get("rule") == "dead-object" for f in defs), defs
    for f in defs:
        assert f.details["symbcheck"].startswith("valid"), f.details
        assert f.details["symbcheck_path"] == "air", f.details

    mod_f, d_f = _module(fixed)
    assert_safe(check_all_threads(air_file(mod_f), d_f, use_cache=False))


@pytest.mark.lean
def test_stagec_post_return_alloca_uaf_buggy_fixed():
    """Stage C detects and proves via `--air` a read of a callee's `alloca` after `.ret`,
    and reports `safe-for-this-launch` for the fixed twin returning by value."""
    leak_helper = """
define internal i32* @leak() {
entry:
  %a = alloca i32, align 4
  store i32 11, i32* %a, align 4
  ret i32* %a
}
"""
    buggy = """entry:
  %p = call i32* @leak()
  %v = load i32, i32* %p, align 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %q, align 4
  ret void"""

    safe_helper = """
define internal i32 @no_leak() {
entry:
  %a = alloca i32, align 4
  store i32 11, i32* %a, align 4
  %v = load i32, i32* %a, align 4
  ret i32 %v
}
"""
    fixed = """entry:
  %v = call i32 @no_leak()
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %q, align 4
  ret void"""

    mod_b, d_b = _module(buggy, leak_helper)
    r_bug = check_all_threads(air_file(mod_b), d_b, use_cache=False)
    assert r_bug.verdict == "violation-confirmed", (r_bug.verdict, r_bug.stats, r_bug.findings)
    defs = [f for f in r_bug.findings if f.tier == DEFINITE]
    assert defs, r_bug.findings
    assert any(f.details.get("rule") == "dead-object" for f in defs), defs
    for f in defs:
        assert f.details["symbcheck"].startswith("valid"), f.details
        assert f.details["symbcheck_path"] == "air", f.details

    mod_f, d_f = _module(fixed, safe_helper)
    assert_safe(check_all_threads(air_file(mod_f), d_f, use_cache=False))


# --------------------------------------------------------------------------- 2. P0-16b: pre_sha256


@pytest.mark.lean
def test_stagec_symbolic_sizes_binds_pre_sha256():
    """Stage C `symbolic-sizes` binds the SHA-256 digest of `pre` into `stats.pre_sha256`."""
    body = """entry:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %gid, i32 addrspace(1)* %p, align 4
  ret void"""
    mod, d = _module(body, n=4)
    sym = {"G": ("grid", 0)}

    def pre(V):
        return bv.And(bv.UGT(V["G"], 0), bv.ULE(V["G"], 4))

    with bv.fresh_context():
        V = {n: bv.BitVec(n, 64) for n in sym}
        expected_text = bv.to_query([pre(V)])
    expected_sha = hashlib.sha256(expected_text.encode("utf-8")).hexdigest()

    r = check_symbolic_sizes(air_file(mod), d, sym, pre)
    assert r.verdict == "safe-for-this-launch", (r.verdict, r.stats, r.findings)
    assert r.stats.get("pre_sha256") == expected_sha

    r_none = check_symbolic_sizes(air_file(mod), d, sym, None)
    assert r_none.stats.get("pre_sha256") is None


# --------------------------------------------------------------------------- 3. T1-11: 25 assumptions & lint parity


def test_canonical_assumption_ids_24_and_lint_parity():
    """`Assumptions.lean` and `lint_report.CANONICAL_ASSUMPTION_IDS` declare the exact same 25 IDs."""
    lean_text = ASSUMPTIONS_LEAN.read_text(encoding="utf-8")
    lean_ids = re.findall(r'id\s*:=\s*"(A-[A-Z0-9-]+)"', lean_text)
    assert len(lean_ids) == 25
    assert len(set(lean_ids)) == 25
    assert NEW_ASSUMPTION_IDS <= set(lean_ids)
    assert set(lean_ids) == CANONICAL_ASSUMPTION_IDS

    # Report linter accepts the canonical IDs without flagging unknown-assumption-id.
    doc = {
        "schema": "airlean-findings",
        "schema_version": 1,
        "exit_code": 0,
        "coverage": {"launches": 1, "full": 1},
        "environment": {},
        "findings": [],
    }
    prose = "Assumptions cited: A-HOST-CONTRACT, A-IDEAL-REAL, A-PROVE-DISJOINT-BUFS, and A-OPAQUE-POINTWISE."
    errs = [e for e in check_report(prose, doc) if e["code"] == "unknown-assumption-id"]
    assert errs == [], errs


# --------------------------------------------------------------------------- 4. T1-11: Trust.lean & refineTriggerStates


def test_trust_exhaustive_default_trigger_states_and_cited_theorems():
    """`Trust.lean` explicitly handles all 25 canonical IDs in `defaultTriggerState` (failing closed
    to `.unknown`), and `Trust.citedTheorems` lists every theorem cited across `Trust.forFinding`."""
    trust_text = TRUST_LEAN.read_text(encoding="utf-8")
    audit_text = AXIOM_AUDIT_LEAN.read_text(encoding="utf-8")

    # Exhaustive defaultTriggerState covers all 25 canonical IDs and fails closed to `.unknown`.
    m = re.search(r"def defaultTriggerState.*?(?=\n/--|\nstructure )", trust_text, re.S)
    assert m is not None
    dts_block = m.group(0)
    matched_ids = set(re.findall(r'\|\s*"(A-[A-Z0-9-]+)"', dts_block))
    assert matched_ids == CANONICAL_ASSUMPTION_IDS
    assert re.search(r"\|\s*_\s*=>\s*\.unknown\b", dts_block) is not None
    assert re.search(r"\|\s*_\s*=>\s*\.triggered\b", dts_block) is None

    # Canonical citedTheorems list matches all cited theorem strings and is audited.
    cm = re.search(r"def citedTheorems\s*:\s*List String\s*:=\s*\[(.*?)\]", trust_text, re.S)
    assert cm is not None
    cited_list = re.findall(r'"(AIRLean\.[A-Za-z0-9_.]+)"', cm.group(1))
    assert len(cited_list) == len(set(cited_list)), "duplicate entry in Trust.citedTheorems"
    all_in_trust = set(re.findall(r'"(AIRLean\.[A-Za-z0-9_.]+)"', trust_text))
    assert set(cited_list) == all_in_trust
    audited = set(re.findall(r"\b(AIRLean\.[A-Za-z0-9_.]+)\b", audit_text))
    missing = sorted(set(cited_list) - audited)
    assert missing == [], f"Trust.citedTheorems missing from AxiomAudit.lean: {missing}"


@pytest.mark.lean
def test_verdictcheck_trust_host_contract_replay_and_refine_trigger_states():
    """Live `verdictcheck` attaches `A-HOST-CONTRACT` for Stage C `symbolic-sizes`, `A-REPLAY` for
    Stage B `sem`, and refines trigger states from `runtime_facts`."""
    ans_sizes, ans_sizes_mode, ans_sem, ans_ref_off, ans_ref_on = verdict.ask([
        {"op": "trust", "source": "symb", "kind": "oob-write", "rule": "symbolic-sizes"},
        {"op": "trust", "source": "symb", "kind": "oob-write", "rule": "out-of-bounds", "mode": "symbolic-sizes"},
        {"op": "trust", "source": "sem", "kind": "oob-read", "rule": "out-of-bounds"},
        {
            "op": "trust",
            "source": "sem",
            "kind": "race-threadgroup",
            "rule": "race-threadgroup",
            "runtime_facts": {"atomics_free": True, "uses_float": False},
        },
        {
            "op": "trust",
            "source": "sem",
            "kind": "race-threadgroup",
            "rule": "race-threadgroup",
            "runtime_facts": {"atomics_free": False, "uses_float": True, "used_math_table": True},
        },
    ])

    assert "A-HOST-CONTRACT" in ans_sizes["trust"]["assumptions"]
    assert "A-HOST-CONTRACT" in ans_sizes_mode["trust"]["assumptions"]
    assert "A-REPLAY" in ans_sem["trust"]["assumptions"]

    states_off = {s["id"]: s["triggered"] for s in ans_ref_off["trust"]["assumption_states"]}
    assert states_off["A-RLX"] is False
    assert states_off["A-APPLE-FLOAT"] is False
    assert states_off["A-REPLAY"] is True
    assert states_off["A-MEM"] is True

    states_on = {s["id"]: s["triggered"] for s in ans_ref_on["trust"]["assumption_states"]}
    assert states_on["A-RLX"] is None
    assert states_on["A-APPLE-FLOAT"] is True


# --------------------------------------------------------------------------- 5. T1-11: ProfileMonotone


def test_profile_monotone_module_theorems_and_hygiene():
    """`Verdict/ProfileMonotone.lean` proves monotonicity & evidence-tier soundness with 0 sorry."""
    assert PROFILE_MONOTONE_LEAN.is_file()
    text = PROFILE_MONOTONE_LEAN.read_text(encoding="utf-8")
    for forbidden in ("sorry", "admit", "native_decide", "axiom ", "partial def"):
        assert forbidden not in text, f"forbidden token {forbidden!r} in ProfileMonotone.lean"
    for expected in (
        "def ProfileLe",
        "theorem profile_supports_monotone",
        "theorem profile_monotone",
        "theorem untested_profile_caps_measured",
        "theorem untested_le_any_profile",
        "theorem empty_profile_caps_measured",
        "theorem testedProfiles_wellFormed",
        "theorem verified_nax_layout_implies_tensorNax",
    ):
        assert expected in text, f"missing {expected!r} in ProfileMonotone.lean"
