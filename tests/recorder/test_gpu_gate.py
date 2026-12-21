"""GPU-free checks of the GPU gate's snapshot (scripts/gpu_gate.py) and the ledger diff
(scripts/ledger.py)."""
from __future__ import annotations

import importlib.util
import os
import time
from pathlib import Path
from types import SimpleNamespace as NS

import pytest

from airlean.dev import bench
from airlean.dispatch import CONFIRMED, DEFINITE, Dispatch, Finding
from airlean.engine import loadwait
from airlean.lean import exe as leanexe

SCRIPTS = Path(__file__).resolve().parents[2] / "scripts"


def _script(name):
    spec = importlib.util.spec_from_file_location(name, SCRIPTS / f"{name}.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def _rep(seq, elapsed, findings=()):
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1), seq=seq)
    return NS(dispatch=d, inputs_exact=True, unsupported=None, error=None, elapsed=elapsed, findings=list(findings))


def test_gate_snapshot_names_launches_and_marks_time_limited_cases():
    gate = _script("gpu_gate")
    oob = Finding(kind="oob-read", tier=CONFIRMED, kernel="k", line=0, message="",
                  details={"source": "gpu-validation", "inputs_exact": True, "raw": "invalid read"})
    rep = Finding(kind="race", tier=CONFIRMED, kernel="k", line=0, message="",
                  details={"source": gate.NONDETERMINISM, "inputs_exact": True, "buffers": [1]})
    seen = {"analysis": [(NS(findings=[oob, rep]), [_rep(2, 120.0), _rep(1, 1.0, [oob])], 120)],
            "diff": [], "probes": []}
    snap = gate.snapshot(NS(id="C-x", path="san", params={}), NS(status="fp", findings=[]), seen)
    head, first, second = snap["launches"]
    assert head == {"launch": "case", "status": "fp", "time_limited": True, "definite_found": True,
                    "findings": [{"kind": "oob-read", "tier": CONFIRMED, "kernel": "k", "line": 0}],
                    "nondeterministic": [{"kind": "race", "tier": CONFIRMED, "kernel": "k", "line": 0}]}
    assert (first["launch"], first["time_limited"], len(first["findings"])) == ("k", False, 1)
    assert (second["launch"], second["time_limited"]) == ("k#2", True)


def test_gate_compare_skips_repeat_races_and_racy_case_details():
    gate = _script("gpu_gate")
    f = {"kind": "oob-read", "tier": DEFINITE, "kernel": "k", "line": 3}
    head = {"launch": "case", "status": "detected", "time_limited": False, "definite_found": True,
            "findings": [f], "nondeterministic": [dict(f, kind="race")]}
    launch = {"launch": "k", "inputs_exact": True, "time_limited": False, "findings": [f]}
    old = {"case": "K1", "launches": [head, launch]}
    lost_repeat = {"case": "K1", "launches": [dict(head, nondeterministic=[]), launch]}
    assert gate.compare(old, lost_repeat) == []
    lost_definite = {"case": "K1", "launches": [head, dict(launch, inputs_exact=False, findings=[])]}
    assert gate.compare(old, lost_definite) == ["launch k: - oob-read definite k:3",
                                                "launch k: inputs_exact True -> False"]
    racy = next(iter(gate.RACY))
    assert gate.compare(dict(old, case=racy), dict(lost_definite, case=racy)) == []
    gone = dict(lost_definite, case=racy, launches=[dict(head, definite_found=False, findings=[])])
    assert gate.compare(dict(old, case=racy), gone) == ["launch case: definite_found True -> False"]


def test_ledger_diff_names_changed_numbers_and_findings():
    ledger = _script("ledger")
    f = {"kind": "oob-read", "tier": DEFINITE, "kernel": "k", "line": 3}
    old = {"r": {"launches": 10, "analysed_share": 1.0, "counts": {"definite oob-read": 1}, "findings": [f]}}
    new = {"r": dict(old["r"], analysed_share=0.9, counts={}, findings=[])}
    assert ledger.diff(old, new) == ["r: analysed_share 1.0 -> 0.9", "r: - oob-read definite k:3"]
    assert ledger.diff(old, {}) == ["r: missing"]


def test_gate_max_load_is_the_limit_of_its_case_processes(monkeypatch):
    """--max-load sets AIRLEAN_MAX_LOAD, which the case process inherits (a gate case once slept
    26 minutes at load 40 under --max-load 200: its large-stride probes waited on a default of 8).
    Without it nothing waits for the load."""
    gate = _script("gpu_gate")
    monkeypatch.setenv(loadwait.ENV, "")
    monkeypatch.setattr(os, "getloadavg", lambda: (40.0, 40.0, 40.0))
    monkeypatch.setattr(time, "sleep", lambda s: pytest.fail("waited for the load"))
    monkeypatch.setattr(leanexe, "lake", lambda: None)
    monkeypatch.setattr(bench, "precheck", lambda c, m: None)
    monkeypatch.setattr(bench, "manifest", dict)     # its subprocess waits sleep
    seen = []
    monkeypatch.setattr(gate, "run_child", lambda case, timeout: seen.append(os.environ[loadwait.ENV]) or "error: x")
    case = gate.gate_cases()[0].id
    gate.main([case])
    gate.main([case, "--max-load", "200"])
    assert seen == ["", "200"]


def test_gate_cases_and_snapshots_match():
    """Every gate case has one snapshot and every snapshot a case, in tests/golden/gpu/ and the
    bug folders' gate/ (airlean.engine.bugdb): with the private root both include its bugs, without it
    neither does. Optional-venv snapshots (candle, tinygrad) are permitted when present."""
    gate = _script("gpu_gate")
    snaps = [p.stem for d in gate.snapshot_dirs() for p in d.glob("*.json")]
    cases = {gate.file_name(c.id) for c in gate.gate_cases()}
    all_cases = {gate.file_name(c.id) for c in gate.gate_cases(include_optional=True)}
    assert sorted(set(snaps)) == sorted(snaps), "a snapshot in two folders"
    assert sorted(set(snaps) - all_cases) == [], "snapshots without a gate case"
    assert sorted(cases - set(snaps)) == [], "gate cases without a snapshot"
    assert "B-torch201745" in cases


def test_gate_sentinel_variant_snapshot_and_include_optional():
    gate = _script("gpu_gate")
    default_ids = {c.id for c in gate.gate_cases()}
    opt_ids = {c.id for c in gate.gate_cases(include_optional=True)}
    assert "B-torch201745" in default_ids
    assert not any(c.venv in gate.OPTIONAL_GATE_VENVS for c in gate.gate_cases())
    assert any(c.venv == "candle" for c in gate.gate_cases(include_optional=True))
    assert any(c.venv == "tinygrad" for c in gate.gate_cases(include_optional=True))
    assert opt_ids > default_ids

    seen = {"analysis": [], "diff": [], "probes": []}
    r = NS(
        status="detected",
        findings=[{"op": "torch.sdpa", "tier": "confirmed", "kind": "numeric", "known": "pytorch#201745"}],
    )
    snap = gate.snapshot(NS(id="B-torch201745", path="sentinel_variant", params={}), r, seen)
    assert snap == {
        "case": "B-torch201745",
        "launches": [
            {"launch": "case", "status": "detected", "time_limited": False},
            {"launch": "torch.sdpa", "tier": "confirmed", "kind": "numeric", "known": "pytorch#201745"},
        ],
    }


def test_gate_run_child_disables_private_bugdb_for_public_snapshots(monkeypatch):
    gate = _script("gpu_gate")
    monkeypatch.delenv("AIRLEAN_PRIVATE_BUGS", raising=False)
    seen = []

    def fake_run(argv, timeout):
        seen.append(os.environ.get("AIRLEAN_PRIVATE_BUGS"))
        return 1, "stopped"

    monkeypatch.setattr(bench, "_run", fake_run)
    gate.run_child("B-torch201745", 30.0)
    assert seen == [""]
    assert "AIRLEAN_PRIVATE_BUGS" not in os.environ
