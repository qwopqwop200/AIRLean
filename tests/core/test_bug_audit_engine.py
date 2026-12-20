"""Regression tests for confirmed core/engine audit bugs (BUG023-BUG039)."""
from __future__ import annotations

import os
import subprocess
import types
from pathlib import Path

import pytest

from airlean import analyze
from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, BufferBinding, Dispatch, Finding
from airlean.engine import cache, journal, sandbox, shard, verify
from airlean.engine.pipeline import DispatchReport, launch_signature
from airlean.errors import UsageError


def _make_dispatch(
    *,
    seq: int = 0,
    kernel: str = "k",
    source: str = "kernel void k(device int *a [[buffer(0)]]) { a[0] = 1; }",
    buffers: list[BufferBinding] | None = None,
    dispatch_kind: str = "threads",
    nil_buffers: list[int] | None = None,
    library_path: str | None = None,
    library_kind: str = "source",
) -> Dispatch:
    if buffers is None:
        buffers = [
            BufferBinding(
                index=0, length=4, offset=0, buffer_id=f"0x{seq + 1:x}",
                alloc_length=4, data=b"\x01\x00\x00\x00", data_valid=True,
            )
        ]
    return Dispatch(
        seq=seq,
        kernel=kernel,
        source=source if library_kind == "source" else None,
        library_path=library_path,
        library_kind=library_kind,
        dispatch_kind=dispatch_kind,
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        buffers=buffers,
        nil_buffers=list(nil_buffers or ()),
    )


def test_bug023_sem_run_preserves_inexact_launches_when_two_dep_hashes(monkeypatch) -> None:
    """BUG023: when a data-dependent group has >= 2 distinct exact dep hashes AND >= 1 inexact
    launch (_dep_hash is None), _sem_run must keep the inexact bucket in `first` and `rep_of`."""
    d_h1 = _make_dispatch(
        seq=0,
        buffers=[BufferBinding(index=0, length=4, offset=0, buffer_id="0x1", alloc_length=4,
                               data=b"\x01\x00\x00\x00", data_valid=True)],
    )
    d_h2 = _make_dispatch(
        seq=1,
        buffers=[BufferBinding(index=0, length=4, offset=0, buffer_id="0x2", alloc_length=4,
                               data=b"\x02\x00\x00\x00", data_valid=True)],
    )
    d_inexact1 = _make_dispatch(
        seq=2,
        buffers=[BufferBinding(index=0, length=4, offset=0, buffer_id="0x3", alloc_length=4,
                               data=None, data_valid=False)],
    )
    d_inexact2 = _make_dispatch(
        seq=3,
        buffers=[BufferBinding(index=0, length=4, offset=0, buffer_id="0x4", alloc_length=4,
                               data=None, data_valid=False)],
    )
    sig = launch_signature(d_h1)
    assert launch_signature(d_h2) == sig
    assert launch_signature(d_inexact1) == sig
    assert launch_signature(d_inexact2) == sig

    ran: list[tuple] = []

    def fake_sem_one(args):
        d = args[0]
        ran.append(d.key())
        return DispatchReport(dispatch=d, ll=None, how="ok", tgs=(1, 1))

    monkeypatch.setattr(analyze, "_sem_one", fake_sem_one)

    first: dict = {}
    out: list = []
    rep_of: dict = {}
    analyze._sem_run(
        [d_h1, d_h2, d_inexact1, d_inexact2],
        time_limit=10, workers=1, progress=None, symb_budget=None, status=None,
        threadgroups=None, served=None, first=first, out=out,
        dep_map={sig: (0,)}, rep_of=rep_of,
    )

    assert sig in first and first[sig].key() == d_inexact1.key()
    assert len(first) == 3
    assert set(ran) == {d_h1.key(), d_h2.key(), d_inexact1.key()}
    assert rep_of[d_h1.key()] == d_h1.key()
    assert rep_of[d_h2.key()] == d_h2.key()
    assert rep_of[d_inexact1.key()] == d_inexact1.key()
    assert rep_of[d_inexact2.key()] == d_inexact1.key()


def test_bug024_resume_replays_stage_a_for_inexact_and_indirect_when_sem(tmp_path: Path, monkeypatch) -> None:
    """BUG024: --resume must not skip Stage A for inexact or indirect launches when Stage B runs,
    so Stage B receives reconstructed inputs/grid instead of un-reconstructed record-time data."""
    from airlean.gpu import check as gpu_check

    d_exact = _make_dispatch(seq=0, kernel="k_exact")
    d_inexact = _make_dispatch(
        seq=1, kernel="k_inexact",
        buffers=[BufferBinding(index=0, length=4, offset=0, buffer_id="0x2", alloc_length=4,
                               data=None, data_valid=False)],
    )
    d_indirect = _make_dispatch(seq=2, kernel="k_indirect", dispatch_kind="indirect")

    jp = tmp_path / "j.jsonl"
    j = journal.RunJournal(jp, "ctx-bug024", {"path": "/rec", "size": 1, "mtime_ns": 1})
    for d in (d_exact, d_inexact, d_indirect):
        lk = cache.launch_key(d, j.ctx)
        jk = (*d.key(), "lk", lk) if lk is not None else (*d.key(), "ch", cache.code_hash(d))
        j.record("a", jk, {"status": "ok", "inputs_exact": True, "findings": [], "messages": [], "why": ""})

    replayed_todos: list[set] = []

    def fake_check_dispatches(ds, **kw):
        todo = kw.get("only")
        replayed_todos.append(set(todo) if todo is not None else {d.key() for d in ds})
        res = []
        for d in ds:
            if todo is not None and d.key() not in todo:
                continue
            if d.key() == d_inexact.key():
                res.append(gpu_check.GpuCheck(
                    dispatch=d, status="ok", inputs_exact=True, inputs={0: b"\x09\x00\x00\x00"},
                ))
            elif d.key() == d_indirect.key():
                resolved = _make_dispatch(seq=2, kernel="k_indirect", dispatch_kind="threads")
                res.append(gpu_check.GpuCheck(dispatch=resolved, status="ok", inputs_exact=True))
            else:
                res.append(gpu_check.GpuCheck(dispatch=d, status="ok", inputs_exact=True))
        return res

    sem_seen: dict[tuple, Dispatch] = {}

    def fake_sem_parallel(sel, *a, **kw):
        for d in sel:
            sem_seen[d.key()] = d
        return [DispatchReport(dispatch=analyze.without_snapshots(d), ll=None, how="ok", tgs=(1, 1)) for d in sel]

    monkeypatch.setattr(gpu_check, "check_dispatches", fake_check_dispatches)
    monkeypatch.setattr(analyze, "_sem_parallel", fake_sem_parallel)
    monkeypatch.setattr(analyze, "_data_dep_for_repeated", lambda _g: {})

    analyze.analyze_dispatches([d_exact, d_inexact, d_indirect], gpu=True, sem=True, workers=1, journal=j)

    assert len(replayed_todos) == 1
    assert replayed_todos[0] == {d_inexact.key(), d_indirect.key()}
    assert d_exact.key() not in replayed_todos[0]
    assert sem_seen[d_inexact.key()].buffers[0].exact()
    assert sem_seen[d_inexact.key()].buffers[0].data == b"\x09\x00\x00\x00"
    assert sem_seen[d_indirect.key()].dispatch_kind == "threads"

    # When sem=False, all three CAN be served from the journal without Stage A replay.
    replayed_todos.clear()
    analyze.analyze_dispatches([d_exact, d_inexact, d_indirect], gpu=True, sem=False, workers=1, journal=j)
    assert replayed_todos == []


def test_bug025_run_diffexec_caps_before_merge_new(monkeypatch) -> None:
    """BUG025: run_diffexec must apply cap_apple, _cap_untested_builds, and gate_preview to Stage D
    findings BEFORE merge_new so a later-capped Stage D finding cannot displace an uncapped DEFINITE."""
    # Existing uncapped DEFINITE Stage B finding (spec rule "misaligned", Lean-verified)
    stage_b = Finding(
        kind="misaligned", tier=DEFINITE, kernel="k", line=7, message="definite misaligned",
        thread=((0, 0, 0), (0, 0, 0)),
        details={
            "source": "sem", "rule": "misaligned", "alloc": "buffer(0)",
            "offset": 2, "bytes": 4, "size": 16, "align": 4,
            "lean": "verified: replay: thread 0",
        },
    )
    # Stage D CONFIRMED finding for the same key (measured source "diffexec")
    stage_d = Finding(
        kind="misaligned", tier=CONFIRMED, kernel="k", line=7, message="diffexec misaligned",
        details={"source": "diffexec", "observed": True, "round_to": 4},
    )
    monkeypatch.setattr(
        "airlean.gpu.diffexec.diff_dispatches",
        lambda *a, **k: [types.SimpleNamespace(status="compared", findings=[stage_d])],
    )

    res = analyze.Analysis(findings=[stage_b])
    untested_build = [("Apple8", "26.1", "25A100", "Apple M2")]
    analyze.run_diffexec([], analyze.Options(diffexec_max=1, diffexec_time_limit=1), res, builds=untested_build)

    assert len(res.findings) == 1
    assert res.findings[0].tier == DEFINITE
    assert res.findings[0].details.get("source") == "sem"

    # Also verify Apple-origin Stage D finding is capped before merge_new
    d_apple = _make_dispatch(
        seq=0, kernel="k_apple", library_kind="metallib",
        library_path="/System/Library/Frameworks/MetalPerformanceShaders.framework/default.metallib",
    )
    stage_b_non_apple = Finding(
        kind="misaligned", tier=DEFINITE, kernel="k_apple", line=7, message="definite non-apple",
        thread=((0, 0, 0), (0, 0, 0)), witness=(99, 0, 99),
        details={
            "source": "sem", "rule": "misaligned", "alloc": "buffer(0)",
            "offset": 2, "bytes": 4, "size": 16, "align": 4,
            "lean": "verified: replay: thread 0",
        },
    )
    stage_d_apple = Finding(
        kind="misaligned", tier=CONFIRMED, kernel="k_apple", line=7, message="diffexec apple",
        witness=d_apple.key(),
        details={"source": "diffexec", "observed": True, "round_to": 4},
    )
    monkeypatch.setattr(
        "airlean.gpu.diffexec.diff_dispatches",
        lambda *a, **k: [types.SimpleNamespace(status="compared", findings=[stage_d_apple])],
    )
    res2 = analyze.Analysis(findings=[stage_b_non_apple])
    analyze.run_diffexec([d_apple], analyze.Options(diffexec_max=1, diffexec_time_limit=1), res2, builds=[])
    assert len(res2.findings) == 1
    assert res2.findings[0].tier == DEFINITE
    assert res2.findings[0].details.get("source") == "sem"


def test_bug026_stage_a_persists_and_restores_validation_messages(tmp_path: Path, monkeypatch) -> None:
    """BUG026: Stage A cache/journal entries must persist `messages` and restore them on GpuCheck
    so cached/resumed `--triage` sees validation messages without silently failing promotion."""
    from airlean.gpu import check as gpu_check

    d = _make_dispatch(seq=0, kernel="k_val")
    val_msg = "Invalid device load executing compute function \"k_val\" at buffer(0) offset 16"

    jp = tmp_path / "j.jsonl"
    j1 = journal.RunJournal(jp, "ctx-bug026", {"path": "/rec", "size": 1, "mtime_ns": 1})

    monkeypatch.setattr(
        gpu_check, "check_dispatches",
        lambda ds, **kw: [gpu_check.GpuCheck(
            dispatch=ds[0], status="validation", inputs_exact=True, messages=[val_msg],
        )],
    )
    analyze.analyze_dispatches([d], gpu=True, sem=False, workers=1, journal=j1)

    lk = cache.launch_key(d, j1.ctx)
    stored = j1.get("a", (*d.key(), "lk", lk))
    assert stored is not None
    assert stored["messages"] == [val_msg]

    # Resume from disk: Stage A must not re-run and triage must receive the restored messages.
    j2 = journal.RunJournal(jp, "ctx-bug026", {"path": "/rec", "size": 1, "mtime_ns": 1})

    def fail_if_called(*a, **kw):
        raise AssertionError("Stage A should have been served from journal")

    seen_chk: list = []

    def fake_triage(out, sel, reps, gres, **kw):
        seen_chk.append(gres[d.key()])

    monkeypatch.setattr(gpu_check, "check_dispatches", fail_if_called)
    monkeypatch.setattr(analyze, "_sem_parallel", lambda sel, *a, **kw: [
        DispatchReport(dispatch=analyze.without_snapshots(x), ll=None, how="ok", tgs=(1, 1)) for x in sel
    ])
    monkeypatch.setattr(analyze, "_data_dep_for_repeated", lambda _g: {})
    monkeypatch.setattr(analyze, "triage_suspects", fake_triage)
    monkeypatch.setattr(analyze, "confirm_by_fill", lambda *a, **kw: None)

    analyze.analyze_dispatches([d], gpu=True, sem=True, triage=True, workers=1, journal=j2)
    assert len(seen_chk) == 1
    assert seen_chk[0].status == "validation"
    assert seen_chk[0].messages == [val_msg]


def test_bug028_default_journal_path_keys_by_shard_and_scope(tmp_path: Path, monkeypatch) -> None:
    """BUG028: concurrent --shard I/N --resume runs must get distinct default journal paths while
    leaving un-sharded default_journal_path(rec) unchanged."""
    rec = tmp_path / "rec.jsonl"
    rec.write_text("", encoding="utf-8")

    base = journal.default_journal_path(rec)
    s1 = journal.default_journal_path(rec, shard=(1, 4))
    s2 = journal.default_journal_path(rec, shard=(2, 4))
    o1 = journal.default_journal_path(rec, only={(1, 0, 0)})
    o2 = journal.default_journal_path(rec, only={(1, 0, 1)})

    assert base.name.endswith(".jsonl") and ".shard-" not in base.name and ".only-" not in base.name
    assert len({base, s1, s2, o1, o2}) == 5
    assert s1 == journal.default_journal_path(rec, shard=(1, 4))
    assert o1 == journal.default_journal_path(rec, only={(1, 0, 0)})

    # Verify _run_pipeline uses separate default journals for distinct shard/only scopes
    d0 = _make_dispatch(seq=0, kernel="k0")
    d1 = _make_dispatch(seq=1, kernel="k1")
    rec.write_text(d0.to_json() + "\n" + d1.to_json() + "\n", encoding="utf-8")

    seen_journals: list[Path] = []
    orig_analyze = analyze.analyze_dispatches

    def spy_analyze(ds, **kw):
        j = kw.get("journal")
        if j is not None:
            seen_journals.append(j.path)
        return analyze.Analysis()

    monkeypatch.setattr(analyze, "analyze_dispatches", spy_analyze)
    monkeypatch.setattr(analyze, "_hazard", lambda *a, **kw: "")
    monkeypatch.setattr(analyze, "_run_builds", lambda *a, **kw: [])
    monkeypatch.setattr(analyze, "_replay_late_findings", lambda *a, **kw: None)

    for only_keys in ({d0.key()}, {d1.key()}):
        analyze.run_pipeline(
            [d0, d1], rec,
            analyze.Options(gpu=False, sem=False, hazard=False, resume=True, only=only_keys),
        )
    assert len(seen_journals) == 2
    assert seen_journals[0] != seen_journals[1]
    assert seen_journals[0] != base and seen_journals[1] != base
    # Suppress unused variable lint if needed
    assert orig_analyze is not None


def test_bug029_merge_tier_guard_enforces_lean_gap() -> None:
    """BUG029: airlean merge must run findings.lean_gap on strong findings passing verdictcheck
    so unverified/refuted DEFINITE findings cannot survive merge."""
    base_shard = {
        "schema": "airlean-findings", "schema_version": 1, "airlean_version": "0.1.0",
        "exit_code": 1, "notes": [], "stats": {}, "not_analysed": [],
        "coverage": {"launches": 1, "full": 1, "not_analysed": {}},
        "findings": [],
        "shard": {"index": 1, "total": 1, "selected": 1, "total_launches": 1},
    }
    unreplayed_sem = {
        "kind": "oob-read", "tier": DEFINITE, "kernel": "k_sem", "message": "oob", "line": 10,
        "thread": [[0, 0, 0], [0, 0, 0]],
        "details": {"source": "sem", "rule": "out-of-bounds", "alloc": "buffer(0)",
                    "offset": 16, "bytes": 4, "size": 16},
    }
    refuted_sem = {
        "kind": "oob-write", "tier": DEFINITE, "kernel": "k_ref", "message": "oob w", "line": 11,
        "thread": [[0, 0, 0], [0, 0, 0]],
        "details": {"source": "sem", "rule": "out-of-bounds", "alloc": "buffer(0)",
                    "offset": 16, "bytes": 4, "size": 16, "lean": "refuted: no fault"},
    }
    unchecked_lint = {
        "kind": "float-cas-compare", "tier": DEFINITE, "kernel": "k_lint", "message": "cas", "line": 4,
        "details": {"source": "lint", "cmpxchg_line": 4, "predicate": "oeq"},
    }
    unchecked_hazard = {
        "kind": "launch-limit", "tier": DEFINITE, "kernel": "k_haz", "message": "tgmem", "line": 0,
        "details": {"source": "hazard-launch", "what": "threadgroup-memory", "rule": "launch-tg-memory", "static": 70000},
    }

    merged = shard.merge_json_reports([{
        **base_shard,
        "findings": [unreplayed_sem, refuted_sem, unchecked_lint, unchecked_hazard],
    }])
    assert merged["exit_code"] == 0
    assert len(merged["findings"]) == 4
    for f in merged["findings"]:
        assert f["tier"] == SUSPECT, f
        assert str(f["details"].get("lean", "")).startswith("no checker: "), f
    assert sum(merged["coverage"]["lean_no_checker"].values()) == 4

    # A properly Lean-verified DEFINITE stays DEFINITE
    verified_sem = {
        **unreplayed_sem,
        "details": {**unreplayed_sem["details"], "lean": "verified: replay: thread 0"},
    }
    merged_ok = shard.merge_json_reports([{**base_shard, "findings": [verified_sem]}])
    assert merged_ok["exit_code"] == 1
    assert merged_ok["findings"][0]["tier"] == DEFINITE


def test_bug030_cache_launch_key_includes_nil_buffers() -> None:
    """BUG030: cache.launch_key must distinguish dispatches differing only by nil_buffers."""
    ctx = "test-ctx-bug030"
    d_none = _make_dispatch(seq=0, nil_buffers=[])
    d_nil2 = _make_dispatch(seq=0, nil_buffers=[2])
    d_nil3 = _make_dispatch(seq=0, nil_buffers=[3])
    d_nil23 = _make_dispatch(seq=0, nil_buffers=[2, 3])
    d_nil32 = _make_dispatch(seq=0, nil_buffers=[3, 2])

    k_none = cache.launch_key(d_none, ctx)
    k_nil2 = cache.launch_key(d_nil2, ctx)
    k_nil3 = cache.launch_key(d_nil3, ctx)
    k_nil23 = cache.launch_key(d_nil23, ctx)
    k_nil32 = cache.launch_key(d_nil32, ctx)

    assert all(k is not None for k in (k_none, k_nil2, k_nil3, k_nil23, k_nil32))
    assert len({k_none, k_nil2, k_nil3, k_nil23}) == 4
    assert k_nil23 == k_nil32


def test_bug032_journal_rewrites_truncated_tail_before_append(tmp_path: Path) -> None:
    """BUG032: reopening a journal with a truncated trailing line (no newline) must rewrite the
    file cleanly so subsequent record() appends are not concatenated onto the corrupt line."""
    jp = tmp_path / "j.jsonl"
    stamp = {"path": "/rec", "size": 10, "mtime_ns": 1}
    j1 = journal.RunJournal(jp, "ctx-bug032", stamp)
    j1.record("b", (1, 0, 0), {"ok": 1})
    with jp.open("a", encoding="utf-8") as fh:
        fh.write('{"stage":"b","key":[1,0,99],"entry":{"trunc')  # no trailing \n

    j2 = journal.RunJournal(jp, "ctx-bug032", stamp)
    assert j2.get("b", (1, 0, 0)) == {"ok": 1}
    assert jp.read_text(encoding="utf-8").endswith("\n")
    j2.record("b", (1, 0, 1), {"ok": 2})

    j3 = journal.RunJournal(jp, "ctx-bug032", stamp)
    assert j3.get("b", (1, 0, 0)) == {"ok": 1}
    assert j3.get("b", (1, 0, 1)) == {"ok": 2}
    assert j3.resumed_count == 2


def test_bug033_merge_preserves_exit_code_3_without_notes_or_status() -> None:
    """BUG033: a shard report with exit_code == 3 and empty notes/status must stay exit_code == 3."""
    rep = {
        "schema": "airlean-findings", "schema_version": 1, "airlean_version": "0.1.0",
        "exit_code": 3, "notes": [], "stats": {}, "not_analysed": [],
        "coverage": {"launches": 1, "full": 1, "not_analysed": {}},
        "findings": [],
        "shard": {"index": 1, "total": 1, "selected": 1, "total_launches": 1},
    }
    merged = shard.merge_json_reports([rep])
    assert merged["exit_code"] == 3
    assert any("untrusted" in n.lower() for n in merged["notes"])

    # Empty status dict should behave identically
    merged2 = shard.merge_json_reports([{**rep, "status": {}}])
    assert merged2["exit_code"] == 3
    assert any("untrusted" in n.lower() for n in merged2["notes"])


def test_bug034_merge_finding_key_distinguishes_code_and_normalizes_line() -> None:
    """BUG034: _finding_key must include details.code (avoiding JIT kernel name collisions) and
    normalize None vs 0 line numbers."""
    f_a = {
        "kind": "oob-read", "tier": SUSPECT, "kernel": "generated_kernel_0",
        "line": 5, "message": "oob", "details": {"source": "sem", "rule": "out-of-bounds", "code": "code_a"},
    }
    f_b = {
        "kind": "oob-read", "tier": SUSPECT, "kernel": "generated_kernel_0",
        "line": 5, "message": "oob", "details": {"source": "sem", "rule": "out-of-bounds", "code": "code_b"},
    }
    assert shard._finding_key(f_a) != shard._finding_key(f_b)

    f_none = {"kind": "oob-read", "tier": SUSPECT, "kernel": "k", "line": None, "message": "m", "details": {}}
    f_zero = {"kind": "oob-read", "tier": SUSPECT, "kernel": "k", "line": 0, "message": "m", "details": {}}
    assert shard._finding_key(f_none) == shard._finding_key(f_zero)

    rep = {
        "schema": "airlean-findings", "schema_version": 1, "airlean_version": "0.1.0",
        "exit_code": 0, "notes": [], "stats": {}, "not_analysed": [],
        "coverage": {"launches": 2, "full": 2, "not_analysed": {}},
        "findings": [f_a, f_b, f_none, f_zero],
    }
    merged = shard.merge_json_reports([rep])
    codes = [f["details"].get("code") for f in merged["findings"] if f["kernel"] == "generated_kernel_0"]
    assert sorted(codes) == ["code_a", "code_b"]
    k_entries = [f for f in merged["findings"] if f["kernel"] == "k"]
    assert len(k_entries) == 1


def test_bug036_lean_check_non_serve_applies_untrusted_rlimits_and_timeout(tmp_path: Path, monkeypatch) -> None:
    """BUG036: lean_check(serve=False) must apply sandbox.TIMEOUT and sandbox.rlimit_preexec when
    sandbox.untrusted() is True."""
    from airlean.gpu import mathtab
    from airlean.lean import exe as leanexe

    cert = tmp_path / "c.json"
    cert.write_text("{}", encoding="utf-8")

    monkeypatch.setattr(leanexe, "require", lambda *a, **kw: None)
    monkeypatch.setattr(leanexe, "cmd", lambda *a, **kw: ["airlean-check"])
    monkeypatch.setattr(mathtab, "table_file", lambda **kw: None)

    captured: list[dict] = []

    def fake_run(argv, **kw):
        captured.append(kw)
        return subprocess.CompletedProcess(argv, 0, stdout="verified: ok\n", stderr="")

    monkeypatch.setattr(subprocess, "run", fake_run)

    # Untrusted mode: capped timeout + preexec_fn set
    monkeypatch.setattr(sandbox, "untrusted", lambda: True)
    v, why = verify.lean_check(cert, serve=False)
    assert (v, why) == (verify.VERIFIED, "ok")
    assert captured[-1]["timeout"] == sandbox.TIMEOUT
    assert callable(captured[-1]["preexec_fn"])

    # Trusted mode: default timeout + no preexec_fn
    monkeypatch.setattr(sandbox, "untrusted", lambda: False)
    v2, why2 = verify.lean_check(cert, serve=False)
    assert (v2, why2) == (verify.VERIFIED, "ok")
    assert captured[-1]["timeout"] == 3600
    assert captured[-1]["preexec_fn"] is None


def test_bug037_journal_invalidates_on_companion_and_metallib_change(tmp_path: Path, monkeypatch) -> None:
    """BUG037: recording_stamp must cover companion files (.blobs, .events.jsonl, .meta.jsonl)
    and external metallib content, and analyze_dispatches must key journal entries by launch_key."""
    rec = tmp_path / "rec.jsonl"
    rec.write_text("{}\n", encoding="utf-8")
    s0 = journal.recording_stamp(rec)

    # Adding / modifying .blobs, .events.jsonl, .meta.jsonl changes recording_stamp
    blobs = Path(f"{rec}.blobs")
    blobs.write_bytes(b"blob-v1")
    s1 = journal.recording_stamp(rec)
    assert s1 != s0

    blobs.write_bytes(b"blob-v2-longer")
    s2 = journal.recording_stamp(rec)
    assert s2 != s1

    ev = Path(f"{rec}.events.jsonl")
    ev.write_text('{"op":"cb"}\n', encoding="utf-8")
    s3 = journal.recording_stamp(rec)
    assert s3 != s2

    meta = Path(f"{rec}.meta.jsonl")
    meta.write_text('{"phase":"start"}\n', encoding="utf-8")
    s4 = journal.recording_stamp(rec)
    assert s4 != s3

    # External .metallib change invalidates recording_stamp(rec, ds=ds) AND journal key lookup
    mlib = tmp_path / "ext.metallib"
    mlib.write_bytes(b"MTLB-v1")
    d = _make_dispatch(seq=0, kernel="k_mlib", library_kind="metallib", library_path=str(mlib))
    st_v1 = journal.recording_stamp(rec, ds=[d])

    # Modify metallib with same byte length and bumped mtime so hash changes cleanly
    mlib.write_bytes(b"MTLB-v2")
    st_now = mlib.stat()
    os.utime(mlib, ns=(st_now.st_atime_ns, st_now.st_mtime_ns + 1_000_000))
    st_v2 = journal.recording_stamp(rec, ds=[d])
    assert st_v2 != st_v1

    # Even if a journal has the same header stamp, changing the metallib misses the journal key
    jp = tmp_path / "j_mlib.jsonl"
    mlib.write_bytes(b"MTLB-a1")
    st_a = mlib.stat()
    os.utime(mlib, ns=(st_a.st_atime_ns, st_a.st_mtime_ns + 2_000_000))
    j = journal.RunJournal(jp, "ctx-bug037", {"fixed": True})
    calls: list[int] = []

    def fake_sem_one(args):
        calls.append(1)
        return DispatchReport(dispatch=analyze.without_snapshots(args[0]), ll=None, how="ok", tgs=(1, 1))

    monkeypatch.setattr(analyze, "_sem_one", fake_sem_one)
    monkeypatch.setattr(analyze, "_data_dep_for_repeated", lambda _g: {})
    analyze.analyze_dispatches([d], gpu=False, sem=True, workers=1, journal=j)
    assert len(calls) == 1

    # Same metallib hits journal
    analyze.analyze_dispatches([d], gpu=False, sem=True, workers=1, journal=j)
    assert len(calls) == 1

    # Mutated metallib misses journal and re-runs Stage B
    mlib.write_bytes(b"MTLB-b2")
    st_b = mlib.stat()
    os.utime(mlib, ns=(st_b.st_atime_ns, st_b.st_mtime_ns + 3_000_000))
    analyze.analyze_dispatches([d], gpu=False, sem=True, workers=1, journal=j)
    assert len(calls) == 2


def test_bug038_merge_flags_out_of_range_shards_and_preserves_mixed_launches() -> None:
    """BUG038: merge_json_reports must flag out-of-range shard indices and total < 1, guard
    note-clearing, and preserve unsharded launch counts in mixed sharded/unsharded merges."""
    def _rep(index: int, total: int, launches: int = 2, full: int = 1, total_launches: int = 2) -> dict:
        return {
            "schema": "airlean-findings", "schema_version": 1, "airlean_version": "0.1.0",
            "exit_code": 0, "notes": [], "stats": {}, "not_analysed": [],
            "coverage": {"launches": launches, "full": full, "not_analysed": {"filtered": launches - full}},
            "findings": [],
            "shard": {"index": index, "total": total, "selected": full, "total_launches": total_launches},
        }

    # Index 0 and index 3 for total=2 are out of range
    m_oor = shard.merge_json_reports([_rep(0, 2), _rep(1, 2), _rep(2, 2), _rep(3, 2)])
    assert m_oor["exit_code"] == 3
    assert any("out-of-range shard" in n for n in m_oor["notes"])

    # total < 1 is invalid
    m_tot0 = shard.merge_json_reports([_rep(1, 0)])
    assert m_tot0["exit_code"] == 3
    assert any("invalid shard total" in n for n in m_tot0["notes"])

    # Mixed sharded (total_launches=4) + unsharded (launches=10, zero analysed)
    s1 = _rep(1, 2, launches=4, full=2, total_launches=4)
    s2 = _rep(2, 2, launches=4, full=2, total_launches=4)
    unsharded = {
        "schema": "airlean-findings", "schema_version": 1, "airlean_version": "0.1.0",
        "exit_code": 3, "notes": ["none of the 10 launches were analysed"],
        "stats": {}, "not_analysed": [],
        "coverage": {"launches": 10, "full": 0, "not_analysed": {"no AIR": 10}},
        "findings": [],
    }
    m_mixed = shard.merge_json_reports([s1, s2, unsharded])
    assert m_mixed["coverage"]["launches"] == 14
    assert m_mixed["exit_code"] == 3
    assert any("none of the 10 launches were analysed" in n for n in m_mixed["notes"])


def test_bug039_limit_dict_rejects_negative_replay_limits(monkeypatch) -> None:
    """BUG039: _limit_dict must reject negative values from env vars and limits dict with UsageError."""
    monkeypatch.setenv("AIRLEAN_REPLAY_MAX_STEPS", "-1")
    with pytest.raises(UsageError, match=">= 0"):
        verify._limit_dict()
    monkeypatch.delenv("AIRLEAN_REPLAY_MAX_STEPS")

    with pytest.raises(UsageError, match=">= 0"):
        verify._limit_dict({"max_bytes": -5})

    with pytest.raises(UsageError, match="non-negative integer"):
        verify._limit_dict({"max_steps": True})

    assert verify._limit_dict({"max_steps": 0, "max_bytes": 1024}) == {"max_steps": 0, "max_bytes": 1024}
