"""Tests for W8-A: Frama-C 6-mode cache & budget-decoupled promotion, Rattle journal stamp
and seal nonce hardening, Dafny `--compare-assumptions` CI gate, and Prove footprint/minimizer/
vacuity/induction/sometimes helpers. GPU-free."""
from __future__ import annotations

import json
import os
from pathlib import Path

import pytest

from airlean import analyze, cli
from airlean.checks import prove
from airlean.dispatch import SUSPECT, BufferBinding, Dispatch, Finding
from airlean.engine import cache, journal
from airlean.errors import OK, UNTRUSTED, USAGE, ToolError
from airlean.lean import seal
from airlean.report.assumptions_diff import (
    compare_assumption_footprints,
    extract_assumption_footprint,
    format_assumption_diff,
)

# --------------------------------------------------------------------------- 1. Cache lifecycle & promotion


def test_cache_modes_and_not_keyed(tmp_path: Path, monkeypatch):
    assert cache.CACHE_MODES == ("none", "update", "replay", "rebuild", "offline", "cleanup")
    assert "AIRLEAN_CACHE_MODE" in cache.NOT_KEYED

    monkeypatch.setattr(cache, "ROOT", tmp_path / "results")
    cache.reset_accessed_keys()

    # Switching AIRLEAN_CACHE_MODE must never invalidate cache context keys
    monkeypatch.setenv("AIRLEAN_CACHE_MODE", "update")
    ctx_update = cache.context({"stage": "b"})
    monkeypatch.setenv("AIRLEAN_CACHE_MODE", "replay")
    ctx_replay = cache.context({"stage": "b"})
    monkeypatch.setenv("AIRLEAN_CACHE_MODE", "offline")
    ctx_offline = cache.context({"stage": "b"})
    assert ctx_update == ctx_replay == ctx_offline

    # Invalid mode raises ValueError
    monkeypatch.setenv("AIRLEAN_CACHE_MODE", "bogus")
    with pytest.raises(ValueError, match="AIRLEAN_CACHE_MODE"):
        cache.cache_mode()

    k1 = "aa" + "1" * 62
    k2 = "bb" + "2" * 62
    k3 = "cc" + "3" * 62

    # update: writes and reads
    monkeypatch.setenv("AIRLEAN_CACHE_MODE", "update")
    cache.put(k1, "b", {"v": 1})
    assert cache.get(k1) == {"b": {"v": 1}}

    # none: bypasses both read and write
    monkeypatch.setenv("AIRLEAN_CACHE_MODE", "none")
    assert cache.get(k1) == {}
    cache.put(k2, "b", {"v": 2})
    monkeypatch.setenv("AIRLEAN_CACHE_MODE", "update")
    assert cache.get(k2) == {}

    # replay: reads hits, never writes new entries or overwrites
    monkeypatch.setenv("AIRLEAN_CACHE_MODE", "replay")
    assert cache.get(k1) == {"b": {"v": 1}}
    assert cache.get(k2) == {}
    cache.put(k2, "b", {"v": 2})
    cache.put(k1, "b", {"v": 999})
    monkeypatch.setenv("AIRLEAN_CACHE_MODE", "update")
    assert cache.get(k2) == {}
    assert cache.get(k1) == {"b": {"v": 1}}

    # rebuild: ignores reads and overwrites stale entries on write
    cache.put(k1, "a", {"stale": True})
    monkeypatch.setenv("AIRLEAN_CACHE_MODE", "rebuild")
    assert cache.get(k1) == {}
    cache.put(k1, "b", {"v": 2})
    monkeypatch.setenv("AIRLEAN_CACHE_MODE", "update")
    assert cache.get(k1) == {"b": {"v": 2}}

    # offline: read-only, raises CacheMissError on miss, structured miss via lookup()
    monkeypatch.setenv("AIRLEAN_CACHE_MODE", "offline")
    assert cache.get(k1) == {"b": {"v": 2}}
    cache.put(k2, "b", {"v": 2})
    assert cache.lookup(k1, part="b")["hit"] is True
    miss = cache.lookup(k2, part="b")
    assert miss["hit"] is False and miss["mode"] == "offline" and miss["reason"] == "miss"
    with pytest.raises(cache.CacheMissError) as exc_info:
        cache.get(k2)
    assert isinstance(exc_info.value, RuntimeError)
    assert exc_info.value.key == k2
    with pytest.raises(cache.CacheMissError):
        cache.get(k1, part="a")

    # cleanup: tracks accessed keys and sweeps unreferenced entries
    monkeypatch.setenv("AIRLEAN_CACHE_MODE", "update")
    cache.put(k2, "b", {"v": 2})
    cache.put(k3, "b", {"v": 3})
    cache.reset_accessed_keys()
    monkeypatch.setenv("AIRLEAN_CACHE_MODE", "cleanup")
    assert cache.get(k1) == {"b": {"v": 2}}
    assert cache.accessed_keys() == {k1}

    dry = cache.cleanup_cache(dry_run=True)
    assert dry["kept"] == 1 and dry["removed"] == 2 and set(dry["removed_keys"]) == {k2, k3}
    # dry run did not delete files
    assert cache.lookup(k2, mode="update")["hit"] is True

    swept = cache.cleanup_cache()
    assert swept["kept"] == 1 and swept["removed"] == 2 and swept["freed_bytes"] > 0
    assert cache.lookup(k1, mode="update")["hit"] is True
    assert cache.lookup(k2, mode="update")["hit"] is False
    assert cache.lookup(k3, mode="update")["hit"] is False


def test_promote_cached_result_budget_decoupling():
    # Clean finish within budget promotes across changed budget knobs
    clean = {"budget_hit": False, "elapsed_s": 3.5, "steps": 250, "timeout_s": 60.0, "step_limit": 1000, "ok": True}
    assert cache.promote_cached_result(clean, timeout_s=10.0, step_limit=500) == clean
    assert cache.promote_cached_result(clean, timeout_s=120.0, step_limit=2000) == clean
    assert cache.promote_cached_result(clean, timeout_s=None, step_limit=None) == clean
    # Tighter than actual elapsed/steps misses
    assert cache.promote_cached_result(clean, timeout_s=2.0, step_limit=500) is None
    assert cache.promote_cached_result(clean, timeout_s=10.0, step_limit=200) is None

    # Budget hit promotes on equal or tighter budget, misses on strictly looser or unbounded budget
    hit = {"budget_hit": True, "elapsed_s": 10.0, "steps": 1000, "timeout_s": 10.0, "step_limit": 1000}
    assert cache.promote_cached_result(hit, timeout_s=10.0, step_limit=1000) == hit
    assert cache.promote_cached_result(hit, timeout_s=5.0, step_limit=500) == hit
    assert cache.promote_cached_result(hit, timeout_s=20.0, step_limit=1000) is None
    assert cache.promote_cached_result(hit, timeout_s=10.0, step_limit=2000) is None
    assert cache.promote_cached_result(hit, timeout_s=None, step_limit=1000) is None
    assert cache.promote_cached_result(hit, timeout_s=5.0, step_limit=None) is None

    # Budget hit without recorded cached limits fails closed
    assert cache.promote_cached_result({"budget_hit": True}, timeout_s=5.0, step_limit=100) is None
    assert cache.promote_cached_result({}) is None


# --------------------------------------------------------------------------- 2. Journal stamp & seal nonce hardening


def test_journal_recording_stamp_content_sha256_catches_same_size_same_mtime(tmp_path: Path):
    rec = tmp_path / "rec.jsonl"
    rec.write_bytes(b'{"seq":0,"kernel":"alpha"}\n')
    st0 = rec.stat()
    stamp0 = journal.recording_stamp(rec)
    assert "content_sha256" in stamp0
    assert stamp0["size"] == st0.st_size and stamp0["mtime_ns"] == st0.st_mtime_ns

    # Mutate content with identical length and restore exact mtime_ns
    rec.write_bytes(b'{"seq":0,"kernel":"bravo"}\n')
    os.utime(rec, ns=(st0.st_atime_ns, st0.st_mtime_ns))
    stamp1 = journal.recording_stamp(rec)
    assert stamp1["size"] == stamp0["size"] and stamp1["mtime_ns"] == stamp0["mtime_ns"]
    assert stamp1["content_sha256"] != stamp0["content_sha256"]
    assert stamp1 != stamp0

    # Journal invalidates cleanly when content digest changes despite same (size, mtime_ns)
    jp = tmp_path / "j.jsonl"
    j0 = journal.RunJournal(jp, "ctx", stamp0)
    j0.record("b", (1, 0, 0), {"ok": True})
    j1 = journal.RunJournal(jp, "ctx", stamp1)
    assert j1.resumed_count == 0 and j1.get("b", (1, 0, 0)) is None

    # Optional opt-out keeps stat-only compatibility
    stat_only = journal.recording_stamp(rec, include_content_hash=False)
    assert "content_sha256" not in stat_only


def test_seal_require_session_nonce(monkeypatch, tmp_path: Path):
    monkeypatch.delenv(seal.NONCE_ENV, raising=False)
    monkeypatch.delenv(seal.REQUIRE_NONCE_ENV, raising=False)
    assert seal.require_session_nonce() is False
    assert seal.require_session_nonce({"AIRLEAN_SEAL_REQUIRE_NONCE": "1"}) is True
    assert seal.require_session_nonce({"AIRLEAN_SEAL_REQUIRE_NONCE": "true"}) is True
    assert seal.require_session_nonce({"AIRLEAN_SEAL_REQUIRE_NONCE": "0"}) is False

    # Backwards-compatible default: session() without nonce succeeds
    with seal.session() as log_path:
        assert log_path.is_file()

    # Hardened mode: missing nonce raises ToolError
    monkeypatch.setenv(seal.REQUIRE_NONCE_ENV, "1")
    with pytest.raises(ToolError, match="AIRLEAN_SEAL_REQUIRE_NONCE"):
        with seal.session():
            pass

    # Providing an explicit nonce succeeds
    with seal.session(nonce="strict-nonce-1") as log_path:
        assert seal.active_nonce() == "strict-nonce-1"
        assert log_path.is_file()

    # verify_seals and verify_dict_records reject missing nonce when required
    empty_log = tmp_path / "seals.jsonl"
    empty_log.write_text("", encoding="utf-8")
    f = Finding("oob-read", "definite", "k", "oob", line=3, details={"source": "sem"})
    with pytest.raises(ToolError, match="AIRLEAN_SEAL_REQUIRE_NONCE"):
        seal.verify_seals([f], empty_log)
    with pytest.raises(ToolError, match="AIRLEAN_SEAL_REQUIRE_NONCE"):
        seal.verify_dict_records([{"tier": "confirmed", "kind": "large-stride"}], empty_log, source="large-stride")


# --------------------------------------------------------------------------- 3. Assumptions diff & CLI gate


def test_assumptions_diff_extraction_comparison_and_format():
    base_report = {
        "findings": [
            {
                "kernel": "gemm",
                "details": {
                    "trust": {
                        "assumption_states": [
                            {"id": "A-CMD", "triggered": True},
                            {"id": "A-MEASURED", "triggered": False},
                            {"id": "A-RLX", "triggered": None},
                        ]
                    }
                },
            }
        ],
        "assumptions": {"extra_k": {"A-MEM": "not_triggered"}},
    }
    base_fp = extract_assumption_footprint(base_report)
    assert base_fp == {
        "extra_k": {"A-MEM": "not_triggered"},
        "gemm": {"A-CMD": "triggered", "A-MEASURED": "not_triggered", "A-RLX": "unknown"},
    }

    # Identical run -> no regression
    same_diff = compare_assumption_footprints(base_fp, base_fp)
    assert same_diff["regressed"] is False
    assert same_diff["added_triggered"] == []
    assert same_diff["upgraded_to_triggered"] == []
    assert same_diff["violated"] == []
    assert same_diff["removed"] == []
    assert "ok" in format_assumption_diff(same_diff)

    # Regression: added triggered + upgraded to triggered + violated + removed
    cur_report = {
        "findings": [
            {
                "kernel": "gemm",
                "details": {
                    "trust": {
                        "assumption_states": [
                            {"id": "A-CMD", "triggered": True},
                            {"id": "A-MEASURED", "triggered": True},  # upgraded not_triggered -> triggered
                            {"id": "A-SIMD", "triggered": True},      # added triggered
                            {"id": "A-MEM", "violated": True},        # violated
                        ]
                    }
                },
            }
        ]
    }
    cur_fp = extract_assumption_footprint(cur_report)
    diff = compare_assumption_footprints(cur_fp, base_fp)
    assert diff["regressed"] is True
    assert diff["added_triggered"] == [{"target": "gemm", "id": "A-SIMD", "state": "triggered"}]
    assert diff["upgraded_to_triggered"] == [
        {"target": "gemm", "id": "A-MEASURED", "from": "not_triggered", "to": "triggered"}
    ]
    assert diff["violated"] == [{"target": "gemm", "id": "A-MEM", "from": None, "to": "violated"}]
    assert {"target": "gemm", "id": "A-RLX", "baseline_state": "unknown"} in diff["removed"]
    assert {"target": "extra_k", "id": "A-MEM", "baseline_state": "not_triggered"} in diff["removed"]
    rendered = format_assumption_diff(diff)
    assert "REGRESSED" in rendered and "A-SIMD" in rendered and "A-MEASURED" in rendered and "A-MEM" in rendered

    # Adding only a non-triggered assumption or removing an assumption is NOT a regression
    benign_cur = {"gemm": {"A-CMD": "triggered", "A-NEW": "not_triggered"}}
    benign_diff = compare_assumption_footprints(benign_cur, base_fp)
    assert benign_diff["regressed"] is False


def test_cli_compare_assumptions_gate(tmp_path: Path, monkeypatch, capsys):
    # Parser exposes --compare-assumptions on analyze, check, kernel
    p = cli.build_parser()
    for sub_argv in (
        ["analyze", "r.jsonl", "--compare-assumptions", "b.json"],
        ["check", "--compare-assumptions", "b.json", "-c", "pass"],
        ["kernel", "k.metal", "--compare-assumptions", "b.json"],
    ):
        ns = p.parse_args(sub_argv)
        assert ns.compare_assumptions == "b.json"

    rec = tmp_path / "rec.jsonl"
    d = Dispatch(
        kernel="k_assump",
        library_kind="source",
        source="kernel void k_assump(device int *a [[buffer(0)]]) {}",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        buffers=[BufferBinding(0, 4, data=b"\x00" * 4)],
    )
    rec.write_text(d.to_json() + "\n", encoding="utf-8")

    finding = Finding(
        "race",
        SUSPECT,
        "k_assump",
        "advisory race",
        line=10,
        details={
            "source": "sem",
            "trust": {
                "decider": "airlean-check",
                "assumption_states": [
                    {"id": "A-MEM", "triggered": True},
                    {"id": "A-SIMD", "triggered": False},
                ],
            },
        },
    )
    fake_analysis = analyze.Analysis(findings=[finding], coverage=analyze.Coverage(launches=1, full=1))
    monkeypatch.setattr(analyze, "run_pipeline", lambda ds, path, opts: fake_analysis)

    # 1. Missing baseline -> exit 2 (USAGE)
    rc_missing = cli.main(["analyze", str(rec), "--no-gpu", "--no-hazard", "--compare-assumptions", str(tmp_path / "missing.json")])
    assert rc_missing == USAGE

    # 2. Matching baseline -> exit 0, no .actual file written
    ok_base = tmp_path / "ok_base.json"
    ok_base.write_text(json.dumps({"assumptions": {"k_assump": {"A-MEM": "triggered", "A-SIMD": "not_triggered"}}}), encoding="utf-8")
    rc_ok = cli.main(["analyze", str(rec), "--no-gpu", "--no-hazard", "--compare-assumptions", str(ok_base)])
    assert rc_ok == OK
    assert not Path(f"{ok_base}.actual").exists()

    # 3. Regressed baseline -> non-zero exit (UNTRUSTED=3), writes <baseline>.actual
    reg_base = tmp_path / "reg_base.json"
    reg_base.write_text(json.dumps({"assumptions": {"k_assump": {"A-MEM": "not_triggered"}}}), encoding="utf-8")
    fake_analysis_2 = analyze.Analysis(findings=[finding], coverage=analyze.Coverage(launches=1, full=1))
    monkeypatch.setattr(analyze, "run_pipeline", lambda ds, path, opts: fake_analysis_2)
    rc_reg = cli.main(["analyze", str(rec), "--no-gpu", "--no-hazard", "--compare-assumptions", str(reg_base)])
    assert rc_reg == UNTRUSTED
    actual = Path(f"{reg_base}.actual")
    assert actual.is_file()
    actual_doc = json.loads(actual.read_text(encoding="utf-8"))
    assert actual_doc["assumptions"] == {"k_assump": {"A-MEM": "triggered", "A-SIMD": "not_triggered"}}
    captured = capsys.readouterr()
    assert "REGRESSED" in captured.out and "A-MEM" in captured.out


# --------------------------------------------------------------------------- 4. Prove helpers


def test_prove_revolta_footprint_diff():
    assert prove.diff_output_footprints([0, 1, 2], [2, 0, 1]) == {
        "unwritten": [],
        "unexpected": [],
        "exact": True,
    }
    assert prove.diff_output_footprints([1, 3, 5, 3], [2, 3, 6, 2]) == {
        "unwritten": [1, 5],
        "unexpected": [2, 6],
        "exact": False,
    }
    assert prove.diff_output_footprints([], []) == {"unwritten": [], "unexpected": [], "exact": True}


def test_prove_minimize_counterexample():
    calls = 0

    def check_fn(m: dict[str, int]) -> bool:
        nonlocal calls
        calls += 1
        return m["x"] >= 7 and m["z"] <= -3

    shrunk = prove.minimize_counterexample({"x": 1000, "y": 500, "z": -100}, check_fn, max_steps=64)
    assert shrunk == {"x": 7, "y": 0, "z": -3}
    assert check_fn(shrunk) is True
    assert calls <= 65  # 64 search steps + 1 assertion check

    # Respects strict max_steps budget
    budget_calls = 0

    def counting_check(m: dict[str, int]) -> bool:
        nonlocal budget_calls
        budget_calls += 1
        return m["a"] >= 13

    partial = prove.minimize_counterexample({"a": 10000}, counting_check, max_steps=4)
    assert budget_calls == 4
    assert partial["a"] >= 13 and partial["a"] < 10000


def test_prove_vacuity_induction_and_sometimes_helpers():
    spec = "\n".join([
        "kernel copy_u32",
        "grid 4",
        "threadgroup 4",
        "buffer 0 a u32[4]",
        "buffer 1 out u32[4]",
        "require a[0] < 100",
        "ensure out[0] == a[0]",
        "ensure out[1] == a[1]",
        "ensure_written out[0..4]",
        "property out finite",
    ]) + "\n"

    exit_probe = prove.build_exit_vacuity_probe_spec(spec)
    assert "require a[0] < 100" in exit_probe
    assert "ensure out[0]" not in exit_probe
    assert "ensure_written" not in exit_probe
    assert "property out" not in exit_probe
    assert exit_probe.strip().endswith("ensure false")

    sat_probe = prove.build_postcondition_sat_probe_spec(spec)
    assert "require a[0] < 100" in sat_probe
    assert "ensure !((out[0] == a[0]) && (out[1] == a[1]))" in sat_probe

    assert prove.classify_induction_phase(True, True)["phase"] == "proved"
    assert prove.classify_induction_phase(True, True)["proved"] is True
    b = prove.classify_induction_phase(False, True)
    assert b["phase"] == "base_case_failed" and b["sbase"] == "failed" and b["sstep"] == "ok"
    s = prove.classify_induction_phase(True, False)
    assert s["phase"] == "inductive_step_failed" and s["sbase"] == "ok" and s["sstep"] == "failed"
    both = prove.classify_induction_phase(False, False)
    assert both["phase"] == "both_failed" and both["sbase"] == "failed" and both["sstep"] == "failed"

    assert prove.check_sometimes_verdict(True, False) == "satisfied"
    assert prove.check_sometimes_verdict(True, True) == "satisfied"
    assert prove.check_sometimes_verdict(False, True) == "violated"
    assert prove.check_sometimes_verdict(False, False) == "unknown"
