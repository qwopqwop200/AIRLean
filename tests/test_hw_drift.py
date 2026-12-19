"""Tests for hardware facts drift monitor (E4 / #65)."""
from __future__ import annotations

import copy
import importlib.util
import json
import sys
from pathlib import Path

import pytest

from airlean.paths import REPO

_spec = importlib.util.spec_from_file_location("run_probes", REPO / "eval" / "research" / "run_probes.py")
RP = importlib.util.module_from_spec(_spec)
sys.modules["run_probes"] = RP
_spec.loader.exec_module(RP)


def _baseline() -> dict:
    return json.loads((REPO / "eval" / "research" / "results.json").read_text())


def test_compare_results_clean_on_unchanged_baseline():
    base = _baseline()
    cur = copy.deepcopy(base)
    # Volatile fields like _elapsed_s and host RAM sizes must not trigger drift.
    cur["fp.denormals"]["_elapsed_s"] = 99.9
    cur["limits"]["device"]["maxBufferLength"] = 123456
    drifts = RP.compare_results(base, cur, probe_keys=RP.FAST_DRIFT_PROBES)
    assert drifts == []
    assert RP.format_drifts(drifts) == "hardware facts: ok (0 drifts)"


def test_compare_results_detects_drift_and_exposes_dependent_rules():
    base = _baseline()
    cur = copy.deepcopy(base)
    # Mutate a deterministic measured fact (bf16 uniform conversion anomaly).
    cur["anomalies"]["bf16_uniform_conversion"]["a1_uniform"]["store bfloat(in[0]=1)"] = "0x3f80"
    drifts = RP.compare_results(base, cur, probe_keys=["anomalies"])
    assert len(drifts) == 1
    d = drifts[0]
    assert d["path"] == "anomalies/bf16_uniform_conversion"
    assert "BF16_UNIFORM_CONVERSION" in d["facts"]
    assert "format-signature" in d["rules"]
    assert "docs/apple-gpu.md §4.8" in d["docs"]
    report = RP.format_drifts(drifts)
    assert "BF16_UNIFORM_CONVERSION" in report
    assert "format-signature" in report


def test_compare_results_qualitative_litmus_tolerates_count_jitter():
    base = _baseline()
    cur = copy.deepcopy(base)
    mp = cur["memory.message_passing"]["plain_data+relaxed_atomic_flag"]
    # Perturb nonzero count without changing qualitative presence.
    for k, v in list(mp.items()):
        if isinstance(v, (int, float)) and not isinstance(v, bool) and v > 0:
            mp[k] = v + 7
    assert RP.compare_results(base, cur, probe_keys=["memory.message_passing"]) == []

    # Flipping nonzero stale observation to zero must trigger drift naming race-relaxed-flag.
    for k, v in list(mp.items()):
        if isinstance(v, (int, float)) and not isinstance(v, bool) and v > 0:
            mp[k] = 0
    drifts = RP.compare_results(base, cur, probe_keys=["memory.message_passing"])
    assert drifts
    assert "WEAK_MESSAGE_PASSING" in drifts[0]["facts"]
    assert "race-relaxed-flag" in drifts[0]["rules"]


def test_cli_compare_mode_exits_nonzero_on_drift(tmp_path: Path, monkeypatch, capsys):
    base = _baseline()
    cur_denorm = copy.deepcopy(base["fp.denormals"])
    cur_denorm["f32_safe"]["x+0"] = "2.15239e-42"

    monkeypatch.setattr(RP, "run_isolated", lambda mod, fn, **kw: cur_denorm)
    rc = RP.main(["--compare", "fp.denormals"])
    assert rc == 1
    out = capsys.readouterr().out
    assert "FP32_DENORMALS_FLUSHED" in out
    assert "gpu-interp-mismatch" in out

    # Matching probe returns 0 without mutating baseline.
    monkeypatch.setattr(RP, "run_isolated", lambda mod, fn, **kw: copy.deepcopy(base["fp.denormals"]))
    rc = RP.main(["--compare", "fp.denormals"])
    assert rc == 0
    assert "0 drifts" in capsys.readouterr().out


@pytest.mark.gpu
def test_live_hardware_facts_match_baseline():
    rc = RP.main(["--compare", "execution.partial_threadgroups", "fp.denormals", "fp.nan", "fp.fract_mix_sign"])
    assert rc == 0
