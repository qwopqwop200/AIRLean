"""Wave 5C (Item 2.11): Lean canonical stop-reason codes + orthogonal checks matrix
(`lean/AIRLean/Verdict/StopReasons.lean`) and always-on analyzer telemetry + RSS/solver
attribution + inter-stage `gc.collect()` (`airlean/engine/telemetry.py`, `airlean/engine/pipeline.py`)."""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import time
from pathlib import Path
from types import SimpleNamespace

import pytest

from airlean.dispatch import DEFINITE, Dispatch, Finding
from airlean.engine import pipeline
from airlean.engine.telemetry import (
    CANONICAL_STOP_REASONS,
    CHECK_STAGES,
    CHECK_STATUSES,
    RESOURCE_LIMIT_STOP_REASONS,
    RunTelemetry,
    classify_stop_reason,
    is_resource_limit_stop_reason,
    peak_rss_bytes,
)
from airlean.errors import Unsupported

ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = ROOT / "lean"
STOP_REASONS_LEAN = LEAN_DIR / "AIRLean" / "Verdict" / "StopReasons.lean"


def _lean_exe() -> str:
    found = shutil.which("lean")
    if found:
        return found
    elan = Path.home() / ".elan" / "bin" / "lean"
    if elan.is_file():
        return str(elan)
    pytest.skip("lean executable not found in PATH or ~/.elan/bin")


def _run_lean_eval(snippet: str) -> str:
    env = dict(os.environ)
    lean_lib = LEAN_DIR / ".lake" / "build" / "lib" / "lean"
    env["LEAN_PATH"] = (
        f"{lean_lib}{os.pathsep}{env['LEAN_PATH']}" if env.get("LEAN_PATH") else str(lean_lib)
    )
    src = STOP_REASONS_LEAN.read_text(encoding="utf-8") + "\n" + snippet + "\n"
    proc = subprocess.run(
        [_lean_exe(), "--stdin"],
        cwd=LEAN_DIR,
        env=env,
        input=src,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert proc.returncode == 0, f"lean failed (rc={proc.returncode}):\nstdout={proc.stdout}\nstderr={proc.stderr}"
    return proc.stdout.strip()


def test_lean_stop_reasons_eval_and_parity():
    """Verify via Lean `#eval`:
    1. All 20 `StopReason.code` values are distinct and match Python `CANONICAL_STOP_REASONS`.
    2. `StopReason.fromLegacy` roundtrips every canonical code and maps legacy strings identically to Python.
    3. `StopReason.isResourceLimit` matches Python `RESOURCE_LIMIT_STOP_REASONS` (and `.ok` is false).
    4. `ChecksMatrix.toJson` emits the exact 5 orthogonal stage keys and canonical status strings.
    """
    legacy_samples = [
        ("", "ok"),
        ("ok", "ok"),
        ("buffer too large", "buffer_too_large"),
        ("buffer too large: sparse pages", "buffer_too_large"),
        ("unsupported construct", "unsupported_construct"),
        ("no AIR", "no_air"),
        ("Apple code", "apple_code"),
        ("Apple code (library /System/Library/x): analysed only with --apple-air", "apple_code"),
        ("tensor ops", "tensor_ops"),
        ("tensor ops (OOB not checked)", "tensor_ops"),
        ("interpreter error", "interpreter_error"),
        ("interrupted", "interrupted"),
        ("budget", "budget_exceeded"),
        ("filtered", "filtered"),
        ("code unchanged since the baseline", "unchanged"),
        ("unverified hardware", "unverified_hardware"),
        ("untested hardware", "unverified_hardware"),
        ("timeout", "time_limit"),
        ("time limit reached", "time_limit"),
        ("oom", "oom"),
        ("out of memory", "oom"),
        ("worker oom", "oom"),
        ("stage_b: oom (killed)", "oom"),
        ("step budget", "step_limit"),
        ("scheduler moves", "move_limit"),
        ("trace limit", "trace_limit"),
        ("byte budget", "byte_limit"),
        ("solver timeout", "solver_timeout"),
        ("solver conflict limit", "solver_conflict_limit"),
        ("bloom filter crash", "interpreter_error"),
    ]
    lean_legacy_list = ", ".join(json.dumps(s) for s, _ in legacy_samples)
    snippet = f"""
open AIRLean.Verdict.StopReasons in
#eval IO.println (Lean.Json.compress (Lean.Json.mkObj [
  ("codes", .arr (StopReason.all.map StopReason.toJson).toArray),
  ("resource_limits", .arr ((StopReason.all.filter StopReason.isResourceLimit).map StopReason.toJson).toArray),
  ("roundtrip_ok", .bool (StopReason.all.all (fun r => StopReason.fromLegacy r.code == r))),
  ("legacy_mapped", .arr ([{lean_legacy_list}].map (fun s => (StopReason.fromLegacy s).toJson)).toArray),
  ("matrix", ChecksMatrix.toJson {{
    stageA := .passed,
    stageB := .failed,
    stageC := .incomplete,
    stageD := .notRun,
    interDispatch := .notRequested
  }})
]))
"""
    raw = _run_lean_eval(snippet)
    data = json.loads(raw.splitlines()[-1])

    codes = data["codes"]
    assert len(codes) == 20
    assert len(set(codes)) == 20
    assert tuple(codes) == CANONICAL_STOP_REASONS

    assert set(data["resource_limits"]) == RESOURCE_LIMIT_STOP_REASONS
    assert "ok" not in data["resource_limits"]
    assert data["roundtrip_ok"] is True

    for (legacy_input, expected), lean_got in zip(legacy_samples, data["legacy_mapped"]):
        assert lean_got == expected, f"Lean fromLegacy({legacy_input!r}) = {lean_got!r}, expected {expected!r}"
        py_got = classify_stop_reason(legacy_input)
        assert py_got == lean_got, f"Python/Lean mismatch on {legacy_input!r}: py={py_got!r} vs lean={lean_got!r}"

    assert data["matrix"] == {
        "stage_a": "passed",
        "stage_b": "failed",
        "stage_c": "incomplete",
        "stage_d": "not_run",
        "inter_dispatch": "not_requested",
    }


def test_peak_rss_bytes_positive_and_cross_platform(monkeypatch):
    rss = peak_rss_bytes()
    assert isinstance(rss, int)
    assert rss > 0

    fake_usage = SimpleNamespace(ru_maxrss=4096)
    monkeypatch.setattr("resource.getrusage", lambda _who: fake_usage)
    monkeypatch.setattr("sys.platform", "darwin")
    assert peak_rss_bytes() == 4096

    monkeypatch.setattr("sys.platform", "linux")
    assert peak_rss_bytes() == 4096 * 1024


def test_run_telemetry_stages_solver_resources_and_gc():
    tel = RunTelemetry()
    assert tel.gc_collections == 0

    with tel.stage("stage_b") as st_b:
        time.sleep(0.002)
        st_b.record_solver(clauses=1200, bitblast_ms=1.5, sat_ms=3.25, lrat_ms=0.75)
        st_b.record_solver(clauses=300, bitblast_ms=0.5, sat_ms=1.75, lrat_ms=0.25)
        st_b.record_resource("timeout", "solver timeout", "cadical exceeded 30s")

    assert tel.gc_collections == 1

    with tel.stage("stage_c", gc_after=False) as st_c:
        st_c.record_resource("oom", "out of memory", "worker RSS cap exceeded")

    assert tel.gc_collections == 1
    tel.maybe_gc()
    assert tel.gc_collections == 2

    tel.record_resource("limit", "stage_a", "byte budget", "snapshot cap reached")

    snap = tel.to_dict()
    encoded = json.dumps(snap)
    decoded = json.loads(encoded)

    assert decoded["total_ms"] >= 0.0
    assert decoded["peak_rss_bytes"] > 0
    assert decoded["gc_collections"] == 2
    assert set(decoded["stages"].keys()) == {"stage_b", "stage_c"}

    sb = decoded["stages"]["stage_b"]
    assert sb["duration_ms"] >= 0.0
    assert sb["calls"] == 1
    assert sb["start_rss_bytes"] > 0
    assert sb["end_rss_bytes"] > 0
    assert sb["peak_rss_bytes"] >= sb["start_rss_bytes"]
    assert sb["solver"] == {
        "clauses": 1500,
        "bitblast_ms": 2.0,
        "sat_ms": 5.0,
        "lrat_ms": 1.0,
    }
    assert sb["resource"] == {
        "kind": "timeout",
        "stage": "stage_b",
        "stop_reason": "solver_timeout",
        "detail": "cadical exceeded 30s",
    }

    assert decoded["resources"] == [
        {
            "kind": "timeout",
            "stage": "stage_b",
            "stop_reason": "solver_timeout",
            "detail": "cadical exceeded 30s",
        },
        {
            "kind": "oom",
            "stage": "stage_c",
            "stop_reason": "oom",
            "detail": "worker RSS cap exceeded",
        },
        {
            "kind": "limit",
            "stage": "stage_a",
            "stop_reason": "byte_limit",
            "detail": "snapshot cap reached",
        },
    ]

    with pytest.raises(ValueError, match="invalid resource kind"):
        tel.record_resource("bogus", "stage_b", "oom")


def test_orthogonal_checks_validation_and_monotonic_update():
    tel = RunTelemetry()
    assert tel.checks == {s: "not_run" for s in CHECK_STAGES}

    for st in CHECK_STAGES:
        for status in CHECK_STATUSES:
            tel.set_check(st, status)
            assert tel.checks[st] == status

    with pytest.raises(ValueError, match="invalid check stage"):
        tel.set_check("stage_z", "passed")

    with pytest.raises(ValueError, match="invalid check status"):
        tel.set_check("stage_a", "maybe")

    tel2 = RunTelemetry()
    tel2.set_check("stage_b", "not_requested")
    tel2.update_check("stage_b", "passed")
    assert tel2.checks["stage_b"] == "passed"
    tel2.update_check("stage_b", "incomplete")
    assert tel2.checks["stage_b"] == "incomplete"
    tel2.update_check("stage_b", "passed")
    assert tel2.checks["stage_b"] == "incomplete"
    tel2.update_check("stage_b", "failed")
    assert tel2.checks["stage_b"] == "failed"
    tel2.update_check("stage_b", "incomplete")
    assert tel2.checks["stage_b"] == "failed"

    assert is_resource_limit_stop_reason("time_limit") is True
    assert is_resource_limit_stop_reason("ok") is False


def _dummy_dispatch(kernel: str = "k", *, library_path: str = "", seq: int = 1) -> Dispatch:
    return Dispatch(
        kernel=kernel,
        grid=[4, 1, 1],
        threads_per_threadgroup=[4, 1, 1],
        dispatch_kind="threads",
        library_path=library_path,
        seq=seq,
        origin="test",
    )


def test_pipeline_analyze_dispatch_telemetry_and_stop_reasons(monkeypatch, tmp_path):
    ll_file = tmp_path / "k.ll"
    ll_file.write_text("; dummy air\n", encoding="utf-8")

    monkeypatch.setattr(pipeline, "check_launch", lambda _d: [])
    monkeypatch.setattr(pipeline, "ll_for_dispatch", lambda _d, _idx, _pref=False: (ll_file, "aot-index"))
    monkeypatch.setattr("airlean.lean.stageb.monitor_covers", lambda _res, _d: True)
    monkeypatch.setattr("airlean.lean.stageb.monitor_said", lambda _res: None)

    # 1. Clean pass
    monkeypatch.setattr(
        "airlean.lean.stageb.run_dispatch",
        lambda _ll, _d, **_kw: SimpleNamespace(
            findings=[], unsupported=None, steps=10, threadgroups_run=[(0, 0, 0)], notes=[]
        ),
    )
    rep_ok = pipeline.analyze_dispatch(_dummy_dispatch("k_ok"), None)
    assert rep_ok.stop_reason == "ok"
    assert rep_ok.telemetry is not None
    assert rep_ok.telemetry["checks"]["stage_b"] == "passed"
    assert set(rep_ok.telemetry["stages"]) == {"locate_air", "stage_b", "monitor"}
    assert rep_ok.telemetry["gc_collections"] >= 3
    assert rep_ok.telemetry["peak_rss_bytes"] > 0

    # 2. DEFINITE finding -> checks["stage_b"] == "failed"
    monkeypatch.setattr(
        "airlean.lean.stageb.run_dispatch",
        lambda _ll, _d, **_kw: SimpleNamespace(
            findings=[Finding(kind="oob-read", tier=DEFINITE, kernel="k_bad", line=12, message="oob")],
            unsupported=None,
            steps=12,
            threadgroups_run=[(0, 0, 0)],
            notes=[],
        ),
    )
    rep_fail = pipeline.analyze_dispatch(_dummy_dispatch("k_bad"), None)
    assert rep_fail.stop_reason == "ok"
    assert rep_fail.telemetry is not None
    assert rep_fail.telemetry["checks"]["stage_b"] == "failed"

    # 3. Time-limited -> incomplete + timeout resource attribution
    monkeypatch.setattr(
        "airlean.lean.stageb.run_dispatch",
        lambda _ll, _d, **_kw: SimpleNamespace(
            findings=[], unsupported=None, steps=5000, threadgroups_run=[], notes=["time limit reached"]
        ),
    )
    rep_tl = pipeline.analyze_dispatch(_dummy_dispatch("k_tl"), None)
    assert rep_tl.time_limited is True
    assert rep_tl.stop_reason == "time_limit"
    assert rep_tl.telemetry is not None
    assert rep_tl.telemetry["checks"]["stage_b"] == "incomplete"
    assert any(r["kind"] == "timeout" and r["stop_reason"] == "time_limit" for r in rep_tl.telemetry["resources"])

    # 4. OOM -> incomplete + oom resource attribution
    def _raise_oom(_ll, _d, **_kw):
        raise MemoryError("out of memory in stage_b")

    monkeypatch.setattr("airlean.lean.stageb.run_dispatch", _raise_oom)
    rep_oom = pipeline.analyze_dispatch(_dummy_dispatch("k_oom"), None)
    assert rep_oom.stop_reason == "oom"
    assert rep_oom.telemetry is not None
    assert rep_oom.telemetry["checks"]["stage_b"] == "incomplete"
    assert any(r["kind"] == "oom" and r["stop_reason"] == "oom" for r in rep_oom.telemetry["resources"])

    # 5. Unsupported buffer too large
    def _raise_unsup(_ll, _d, **_kw):
        raise Unsupported("buffer too large: sparse pages")

    monkeypatch.setattr("airlean.lean.stageb.run_dispatch", _raise_unsup)
    rep_big = pipeline.analyze_dispatch(_dummy_dispatch("k_big"), None)
    assert rep_big.stop_reason == "buffer_too_large"
    assert rep_big.telemetry is not None
    assert rep_big.telemetry["checks"]["stage_b"] == "incomplete"

    # 6. Apple code without --apple-air
    monkeypatch.delenv(pipeline.APPLE_AIR_ENV, raising=False)
    rep_apple = pipeline.analyze_dispatch(
        _dummy_dispatch("k_apple", library_path="/System/Library/Frameworks/MPS.metallib"),
        None,
    )
    assert rep_apple.stop_reason == "apple_code"
    assert rep_apple.telemetry is not None
    assert rep_apple.telemetry["checks"]["stage_b"] == "not_run"


def test_pipeline_analyze_all_and_summarize_integration(monkeypatch, tmp_path):
    ll_file = tmp_path / "batch.ll"
    ll_file.write_text("; dummy air\n", encoding="utf-8")

    monkeypatch.setattr(pipeline, "check_launch", lambda _d: [])
    monkeypatch.setattr(pipeline, "ll_for_dispatch", lambda _d, _idx, _pref=False: (ll_file, "aot-index"))
    monkeypatch.setattr("airlean.lean.stageb.monitor_covers", lambda _res, _d: True)
    monkeypatch.setattr("airlean.lean.stageb.monitor_said", lambda _res: None)

    def _fake_run(_ll, d, **_kw):
        if d.kernel == "k1":
            return SimpleNamespace(
                findings=[],
                unsupported=None,
                steps=5,
                threadgroups_run=[(0, 0, 0)],
                notes=[],
            )
        return SimpleNamespace(
            findings=[],
            unsupported=None,
            steps=5000,
            threadgroups_run=[],
            notes=["time limit reached"],
        )

    monkeypatch.setattr("airlean.lean.stageb.run_dispatch", _fake_run)

    tel = RunTelemetry()
    ds = [_dummy_dispatch("k1", seq=1), _dummy_dispatch("k2", seq=2)]
    reps = pipeline.analyze_all(ds, None, telemetry=tel)
    assert len(reps) == 2

    summary = pipeline.summarize(reps, telemetry=tel)
    assert summary["counts"] == {"analyzed": 2}
    assert summary["stop_reasons"] == {"ok": 1, "time_limit": 1}
    assert summary["checks"]["stage_b"] == "incomplete"
    assert summary["checks"]["stage_a"] == "not_run"
    assert summary["telemetry"]["gc_collections"] >= 7
    assert summary["telemetry"]["stages"]["stage_b"]["calls"] == 2
    assert any(
        r["kind"] == "timeout" and r["stop_reason"] == "time_limit"
        for r in summary["telemetry"]["resources"]
    )
    assert json.loads(json.dumps(summary["telemetry"]))["peak_rss_bytes"] > 0

    # summarize without explicit telemetry still builds checks and telemetry cleanly
    summary_no_tel = pipeline.summarize(reps)
    assert summary_no_tel["counts"] == {"analyzed": 2}
    assert summary_no_tel["checks"]["stage_b"] == "incomplete"
    assert summary_no_tel["stop_reasons"] == {"ok": 1, "time_limit": 1}
    assert "telemetry" in summary_no_tel
