"""Golden verdict snapshots (tests/golden/*.json, built by tests/golden_cases.py), GPU-free.

Runs in the fast suite (about 20 s, launches in parallel worker processes); `pytest -m golden`
runs it alone. A failure names the case and each changed finding, tier, reason or exact-input
flag. If the change is intended, refresh with `python scripts/golden_update.py CASE` and
explain it in CHANGELOG.md, "Changes to findings". The known-bug cases must also agree with their manifest
(tests/fixtures/regress/manifest.json): the buggy kernel flagged, the fixed kernel clean.
"""
from __future__ import annotations

import os

import pytest

import golden_cases as G

pytestmark = pytest.mark.golden


def _param(name):
    return pytest.param(name, id=name, marks=[pytest.mark.toolchain] if G.needs_toolchain(name) else [])


@pytest.fixture(scope="module")
def snapshots(request):
    """Compute every selected (and not skipped) case at once, in parallel."""
    names = [it.callspec.params["name"] for it in request.session.items
             if it.module is request.module and hasattr(it, "callspec")
             and not any(m.name == "skip" for m in it.iter_markers())]
    max_w = 1 if os.environ.get("PYTEST_XDIST_WORKER") else min(8, os.cpu_count() or 1)
    return G.compute_many(names, workers=max_w)


@pytest.mark.parametrize("name", [_param(n) for n in G.case_names()])
def test_golden(name, snapshots):
    got = snapshots[name]
    assert not isinstance(got, str), f"golden case {name}: {got}"
    if not (G.GOLDEN / f"{name}.json").exists():
        pytest.fail(f"golden case {name}: no snapshot; run python scripts/golden_update.py {name}")
    changes = G.diff(G.load(name), got)
    assert not changes, (f"golden case {name} changed:\n  " + "\n  ".join(changes)
                         + f"\nIf intended: python scripts/golden_update.py {name}, and explain it in CHANGELOG.md (Changes to findings).")
    wrong = manifest_problems(name, got) if name.startswith("regress_") else []
    assert not wrong, f"golden case {name} disagrees with tests/fixtures/regress/manifest.json: {wrong}"


def manifest_problems(name: str, snap: dict) -> list[str]:
    """A known-bug case against tests/fixtures/regress/manifest.json, so that no refresh can
    accept a wrong verdict: the buggy kernel has a CONFIRMED/DEFINITE finding of an expected
    kind, the fixed kernel none, and both are analysed. The launch-limit case is checked by
    tests/targets/test_regression_known.py."""
    c = G._manifest(name)
    if "buggy_ll" not in c:
        return []
    out = []
    for x in snap["launches"]:
        bugs = sorted({f["kind"] for f in x["findings"] if f["tier"] in ("confirmed", "definite")})
        if x["not_analysed"]:
            out.append(f"{x['launch']}: not analysed: {x['not_analysed']}")
        elif x["launch"] == "buggy" and not set(bugs) & set(c["expect"]):
            out.append(f"buggy: no CONFIRMED/DEFINITE {' or '.join(c['expect'])} ({c['upstream']})")
        elif x["launch"] == "fixed" and bugs:
            out.append(f"fixed: CONFIRMED/DEFINITE {', '.join(bugs)} ({c['upstream']})")
    return out


def test_manifest_check_sees_a_wrong_verdict():
    name = "regress_mlx4772_layer_norm"           # expects oob-write
    snap = G.load(name)
    assert manifest_problems(name, snap) == []
    buggy, fixed = snap["launches"]
    assert manifest_problems(name, {"launches": [dict(buggy, findings=[]), fixed]}) == [
        "buggy: no CONFIRMED/DEFINITE oob-write (ml-explore/mlx#4772)"]
    assert manifest_problems(name, {"launches": [buggy, dict(fixed, findings=buggy["findings"])]}) == [
        "fixed: CONFIRMED/DEFINITE oob-write (ml-explore/mlx#4772)"]
    assert manifest_problems(name, {"launches": [buggy, dict(fixed, not_analysed="x")]}) == [
        "fixed: not analysed: x"]


def test_every_snapshot_has_a_case():
    stale = {p.stem for p in G.GOLDEN.glob("*.json")} - set(G.case_names()) - {"ledger"}   # scripts/ledger.py
    assert not stale, f"snapshots without a case: {sorted(stale)}"


def test_time_limited_outcomes_are_not_compared():
    f = {"kind": "oob-read", "tier": "definite", "kernel": "k", "line": 3}
    base = {"launch": "l", "kernel": "k", "inputs_exact": True, "not_analysed": None,
            "time_limited": False, "findings": [f]}
    cut = dict(base, time_limited=True, findings=[], not_analysed="x")
    # B12: a non-time-limited snapshot MUST NOT silently pass when a new run times out
    assert G.diff({"launches": [base]}, {"launches": [cut]}) == [
        "launch l: time_limited False -> True (run timed out before matching snapshot)"
    ]
    # A snapshot that was itself recorded as time-limited still ignores time-dependent fields
    assert G.diff({"launches": [cut]}, {"launches": [base]}) == []
    assert G.diff({"launches": [cut]}, {"launches": [dict(base, inputs_exact=False)]}) == [
        "launch l: inputs_exact True -> False"]
    assert G.diff({"launches": [base]}, {"launches": [dict(base, findings=[])]}) == [
        "launch l: - oob-read definite k:3"]
