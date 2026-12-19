"""Unit tests for dynamic Stage B RAM gating (lifting the static 8 GiB cap on
high-RAM hosts) and avoiding redundant JSONL re-parsing in Stage D / precision."""
from __future__ import annotations

import sys
from pathlib import Path

from airlean import analyze, dispatch
from airlean.dispatch import BufferBinding, Dispatch
from airlean.record import reader as recording

GIB = 1024 ** 3


def _fake_launch(nbytes: int, *, kernel: str = "k", seq: int = 0) -> Dispatch:
    b = BufferBinding(index=0, length=nbytes, alloc_length=nbytes, data=bytes(min(nbytes, 16)), data_valid=True)
    return Dispatch(kernel=kernel, grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1), buffers=[b], seq=seq)


def test_mem_budget_scales_with_host_ram_and_available_ram(monkeypatch):
    monkeypatch.delenv("AIRLEAN_MEM_BUDGET_MB", raising=False)

    # 48 GiB M4 Pro with 32 GiB available -> 24 GiB (well above the old static 8 GiB cap)
    assert analyze._mem_budget_bytes(total_bytes=48 * GIB, avail_bytes=32 * GIB) == 24 * GIB

    # 48 GiB machine under memory pressure (8 GiB available) -> 75% of available = 6 GiB
    assert analyze._mem_budget_bytes(total_bytes=48 * GIB, avail_bytes=8 * GIB) == 6 * GIB

    # Extreme pressure still keeps the small safety floor (min(total // 4, 2 GiB))
    assert analyze._mem_budget_bytes(total_bytes=48 * GIB, avail_bytes=512 * 1024**2) == 2 * GIB

    # 16 GiB machine with 12 GiB available -> 8 GiB
    assert analyze._mem_budget_bytes(total_bytes=16 * GIB, avail_bytes=12 * GIB) == 8 * GIB

    # Fallback when available RAM cannot be queried -> total // 2
    monkeypatch.setattr(analyze, "_available_ram_bytes", lambda: None)
    assert analyze._mem_budget_bytes(total_bytes=48 * GIB) == 24 * GIB

    # Env override still takes precedence
    monkeypatch.setenv("AIRLEAN_MEM_BUDGET_MB", "4096")
    assert analyze._mem_budget_bytes(total_bytes=48 * GIB, avail_bytes=32 * GIB) == 4 * GIB


def test_available_ram_bytes_live_on_darwin():
    if sys.platform != "darwin":
        return
    avail = analyze._available_ram_bytes()
    assert avail is not None and avail > 0


def test_memory_workers_and_dynamic_in_flight_gating():
    # Two huge 20 GiB-footprint launches (5 GiB buffers * 4) + 12 small launches under 24 GiB budget
    huge1 = _fake_launch(5 * GIB, kernel="h1", seq=0)
    huge2 = _fake_launch(5 * GIB, kernel="h2", seq=1)
    smalls = [_fake_launch(1024, kernel=f"s{i}", seq=i + 2) for i in range(12)]
    mixed = [huge1, huge2, *smalls]

    # Pool is no longer worst-case clamped to 1 worker by the two huge launches
    assert analyze._memory_workers(mixed, 12, budget_bytes=24 * GIB) == 12

    # Dynamic gate: when nothing is in flight, huge1 (20 GiB) starts
    pending = list(mixed)
    assert analyze._pick_next_mem(pending, [], 24 * GIB) == 0
    pending.pop(0)

    # While huge1 (20 GiB) is in flight, huge2 (20 GiB) cannot run, so smalls backfill
    idx = analyze._pick_next_mem(pending, [20 * GIB], 24 * GIB)
    assert idx == 1 and pending[idx].kernel == "s0"

    # Once huge1 finishes and only small launches remain in flight, stop backfilling so huge2
    # (which needs 20 GiB) is not starved: 256 MiB + 20 GiB <= 24 GiB, wait for total to drop
    small_in_flight = [analyze._WORKER_BASE_BYTES] * 17  # 4.25 GiB in flight
    assert analyze._pick_next_mem(pending, small_in_flight, 24 * GIB) is None

    # Once total in-flight drops to 3.75 GiB, huge2 fits and starts immediately
    fewer_in_flight = [analyze._WORKER_BASE_BYTES] * 15  # 3.75 GiB in flight
    assert analyze._pick_next_mem(pending, fewer_in_flight, 24 * GIB) == 0


def test_default_stage_d_does_not_reparse_jsonl(tmp_path: Path, monkeypatch):
    rec_path = tmp_path / "rec.jsonl"
    rec_path.write_text('{"kind":"meta"}\n')
    ll = tmp_path / "bf.ll"
    ll.write_text("define void @k_bf() {\n  %b = fptrunc float %x to bfloat\n  ret void\n}\n")

    d = _fake_launch(4, kernel="k_bf", seq=0)
    res = analyze.Analysis()
    res.air[(d.kernel, analyze.code_id(d))] = str(ll)

    def _forbid_reparse(*_a, **_kw):
        raise AssertionError("Stage D must reuse already-parsed dispatches instead of re-parsing JSONL")

    monkeypatch.setattr(dispatch, "load_jsonl", _forbid_reparse)
    monkeypatch.setattr(recording, "read_dispatches", _forbid_reparse)

    seen = {}

    def _fake_run_diffexec(dlist, opts, out, rec, only, **kw):
        seen["ds"] = dlist
        seen["rec"] = rec
        seen["only"] = only

    monkeypatch.setattr(analyze, "run_diffexec", _fake_run_diffexec)
    analyze._run_diffexec_sample([d], analyze.Options(diffexec_sample=1, diffexec_budget=5.0),
                                 res, rec=str(rec_path), only=None)
    assert seen["ds"] == [d]
    assert seen["rec"] == str(rec_path)
    assert seen["only"] == {d.key()}


def test_run_precision_does_not_reparse_jsonl(tmp_path: Path, monkeypatch):
    rec_path = tmp_path / "rec.jsonl"
    rec_path.write_text('{"kind":"meta"}\n')
    d = _fake_launch(4, kernel="k_p", seq=0)

    def _forbid_reparse(*_a, **_kw):
        raise AssertionError("run_precision must reuse already-parsed dispatches when ds is provided")

    monkeypatch.setattr(recording, "read_dispatches", _forbid_reparse)
    # No source/AIR on d -> skips cleanly without hitting read_dispatches
    res = analyze.Analysis()
    analyze.run_precision([d], analyze.Options(), res, rec=str(rec_path), only=None)
    assert res.stats["precision_runs"] == 0
