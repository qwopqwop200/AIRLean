"""Tests for whole-run --budget, risk ordering, honest cache truncation, and stage progress."""
from __future__ import annotations

import argparse

import pytest
from forged import allow_forged, fault

from airlean import analyze, cli
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.engine import cache
from airlean.engine.pipeline import DispatchReport
from airlean.errors import FINDINGS, UNTRUSTED, exit_code
from airlean.lean.covcheck import BUDGET


def _launch(seq: int, kernel: str = "k", src: str | None = None) -> Dispatch:
    b = BufferBinding(0, 16, alloc_length=16, buffer_id=f"0x{seq + 1}", data=bytes(16), data_valid=True)
    return Dispatch(kernel=kernel, library_kind="source", source=src or f"kernel void {kernel}() {{}}",
                    grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1), buffers=[b],
                    seq=seq, pid=1, epoch=1)


@pytest.mark.parametrize("text,want", [
    ("30", 30.0), ("45s", 45.0), ("10m", 600.0), ("1.5m", 90.0), ("1h", 3600.0), ("1m30s", 90.0),
])
def test_parse_duration_valid(text, want):
    assert cli.parse_duration(text) == pytest.approx(want)


@pytest.mark.parametrize("bad", ["", "0", "0s", "-5s", "abc", "10x"])
def test_parse_duration_rejects_invalid(bad):
    with pytest.raises(argparse.ArgumentTypeError):
        cli.parse_duration(bad)


def test_budget_exhaustion_marks_unreached_launches_and_exits_honestly(monkeypatch):
    ds = [_launch(i, f"k{i}") for i in range(3)]
    ran = []
    now = [100.0]
    monkeypatch.setattr(analyze.time, "monotonic", lambda: now[0])

    def fake_sem_one(args):
        d = args[0]
        ran.append(d.kernel)
        now[0] += 0.20
        return DispatchReport(dispatch=d, ll="k.ll", how="ok", tgs=(1, 1))

    monkeypatch.setattr(analyze, "_sem_one", fake_sem_one)
    res = analyze.run_pipeline(ds, None, analyze.Options(gpu=False, sem=True, hazard=False,
                                                         workers=1, budget=0.15))
    assert len(ran) == 1
    assert res.coverage.full == 1
    assert res.coverage.not_analysed.get(BUDGET) == 2
    assert any("stopped at --budget" in u for u in res.status.untrusted)
    assert exit_code(res.findings, res.status) == UNTRUSTED


def test_budget_exhaustion_still_exits_1_when_definite_finding_found(tmp_path, monkeypatch):
    ll = tmp_path / "k.ll"
    ll.write_text("; air\n")
    ds = [_launch(i, f"k{i}") for i in range(3)]
    now = [100.0]
    monkeypatch.setattr(analyze.time, "monotonic", lambda: now[0])

    def fake_sem_one(args):
        d = args[0]
        now[0] += 0.20
        fs = [fault("oob-read", DEFINITE, d.kernel, "oob", witness=d.key())] if d.seq == 0 else []
        return DispatchReport(dispatch=d, ll=str(ll), how="ok", findings=fs, tgs=(1, 1))

    monkeypatch.setattr(analyze, "_sem_one", fake_sem_one)
    monkeypatch.setattr(analyze, "lean_replay", lambda fs, certs, stats, failures=None: None)
    allow_forged(monkeypatch)
    res = analyze.run_pipeline(ds, None, analyze.Options(gpu=False, sem=True, hazard=False,
                                                         workers=1, budget=0.15))
    assert res.coverage.not_analysed.get(BUDGET) == 2
    assert exit_code(res.findings, res.status) == FINDINGS


def test_risk_ordering_prioritises_changed_then_cached_truncated_then_rest(tmp_path, monkeypatch):
    monkeypatch.setattr(cache, "ROOT", tmp_path / "cache")
    d_rest = _launch(0, "k_rest", "kernel void k_rest() {}")
    d_trunc = _launch(1, "k_trunc", "kernel void k_trunc() {}")
    d_changed = _launch(2, "k_changed", "kernel void k_changed() {}")
    ds = [d_rest, d_trunc, d_changed]

    ctx = cache.context_b(sem_time_limit=60, symb=False, threadgroups=None)
    # Pre-populate cache with a truncated (time_limited=True) entry for k_trunc
    k_trunc_key = cache.launch_key(d_trunc, ctx)
    assert k_trunc_key is not None
    r_trunc = DispatchReport(dispatch=d_trunc, ll="k.ll", how="ok", tgs=(1, 4), time_limited=True)
    cache.put(k_trunc_key, "b", analyze._stored(r_trunc))

    order = []

    def fake_sem_one(args):
        d = args[0]
        order.append(d.kernel)
        return DispatchReport(dispatch=d, ll="k.ll", how="ok", tgs=(1, 1))

    monkeypatch.setattr(analyze, "_sem_one", fake_sem_one)
    changed_code = frozenset({("k_changed", cache.code_hash(d_changed))})
    res = analyze.run_pipeline(ds, None, analyze.Options(
        gpu=False, sem=True, hazard=False, workers=1, cache=True, budget=60.0,
        changed_code=changed_code))
    assert order == ["k_changed", "k_trunc", "k_rest"]
    assert res.coverage.full == 3


def test_budget_clamped_truncated_result_is_not_cached_as_clean(tmp_path, monkeypatch):
    monkeypatch.setattr(cache, "ROOT", tmp_path / "cache")
    d = _launch(0, "k_slow")
    d.grid = (8, 1, 1)
    calls = []

    def fake_sem_one(args):
        calls.append(args[1])  # effective time limit passed
        return DispatchReport(dispatch=args[0], ll="k.ll", how="ok", tgs=(1, 8), time_limited=True)

    monkeypatch.setattr(analyze, "_sem_one", fake_sem_one)
    # Budget (5s) is tighter than sem_time_limit (60s): result is clamped & truncated -> must not be cached
    res = analyze.run_pipeline([d], None, analyze.Options(
        gpu=False, sem=True, hazard=False, workers=1, cache=True, sem_time_limit=60, budget=5.0))
    assert calls and calls[0] < 60
    assert res.coverage.full == 0
    assert len(res.coverage.time_limited) == 1

    # Next full run without --budget must NOT serve that clamped truncated result from cache
    calls.clear()
    analyze.run_pipeline([d], None, analyze.Options(
        gpu=False, sem=True, hazard=False, workers=1, cache=True, sem_time_limit=60))
    assert calls == [60]


def test_progress_stage_shows_counts_and_budget_without_eta(capsys, monkeypatch):
    monkeypatch.setenv("NO_COLOR", "1")
    p = cli.Progress(budget=120.0)
    p.stage("stage A", 2, 10, "launches")
    p.stage("inter-dispatch", 3, 3, "pairs")
    p.stage("symbolic", 1, 4, "launches")
    err = capsys.readouterr().err
    assert "stage A: 2 of 10 launches" in err and "120 s budget" in err
    assert "inter-dispatch: 3 pairs in" in err
    assert "symbolic: 1 of 4 launches" in err
    assert "\x1b[" not in err
