"""Tests for the thin Python boundary: recorder (`interpose.m`), public API, dispatch, exe, and pytest plugin."""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

import airlean
from airlean import (
    BufferBinding,
    Dispatch,
    Finding,
    NotRecordedError,
    Options,
    client,
    errors,
    load_jsonl,
    pytest_plugin,
)
from airlean import analyze as analyze_mod
from airlean.lean import exe as leanexe
from airlean.record import recorder


def test_dispatch_and_load_jsonl_roundtrip(tmp_path: Path) -> None:
    d = Dispatch(
        kernel="add_k",
        grid=(64, 1, 1),
        threads_per_threadgroup=(32, 1, 1),
        buffers=[BufferBinding(index=0, length=256, data=b"\x00" * 256, data_valid=True)],
        seq=1,
    )
    rec = tmp_path / "r.jsonl"
    rec.write_text(d.to_json() + "\n", encoding="utf-8")
    loaded = load_jsonl(str(rec))
    assert len(loaded) == 1 and loaded[0].kernel == "add_k" and loaded[0].grid == (64, 1, 1)


def test_exit_codes_and_api_guard() -> None:
    assert errors.exit_code([]) == errors.OK
    f_def = Finding(kind="oob-write", tier=airlean.DEFINITE, kernel="k", message="oob")
    assert errors.exit_code([f_def]) == errors.FINDINGS
    st_tool = errors.RunStatus(tool_failures=["boom"])
    assert errors.exit_code([], st_tool) == errors.TOOL
    assert errors.exit_code([f_def], st_tool) == errors.FINDINGS
    st_untr = errors.RunStatus(untrusted=["empty"])
    assert errors.exit_code([], st_untr) == errors.UNTRUSTED
    st_int = errors.RunStatus(interrupted=True)
    assert errors.exit_code([], st_int) == errors.UNTRUSTED
    assert any("interrupted" in n for n in st_int.notes())
    assert not client.running()
    with pytest.raises(NotRecordedError):
        airlean.check(lambda: None)


def test_analysis_from_json_handles_int_coverage_and_suppressed_metadata() -> None:
    doc = {
        "findings": [
            {
                "tier": "definite",
                "kind": "oob-write",
                "kernel": "k1",
                "message": "oob",
                "rule": "sem/oob",
                "fingerprint": "abcdef0123456789",
                "suppressed": "known issue",
                "suppressed_bool": True,
                "seq": 3,
                "group": 1,
            },
            {
                "tier": "confirmed",
                "kind": "race",
                "kernel": "k2",
                "message": "race",
                "suppressed": "",
                "suppressed_bool": True,
            },
        ],
        "coverage": {
            "launches": 5,
            "full": 2,
            "sampled": 2,
            "time_limited": 1,
            "apple_replayed": 3,
            "apple_not_replayed": {"unsupported": 1},
        },
        "not_analysed": [["k3", "unsupported"], {"bad": "shape"}, ["only_one"]],
    }
    res = analyze_mod._analysis_from_json(doc, [], Options())
    assert len(res.coverage.sampled) == 2
    assert len(res.coverage.time_limited) == 1
    assert res.coverage.apple_replayed == 3
    assert res.coverage.apple_not_replayed == {"unsupported": 1}
    assert res.not_analysed == [("k3", "unsupported")]
    assert res.findings[0].details["suppressed"] == "known issue"
    assert res.findings[0].details["fingerprint"] == "abcdef0123456789"
    assert res.findings[1].details["suppressed"] is True
    assert errors.exit_code(res.findings) == errors.OK


def test_lean_exe_test_subcmds_and_host_bin() -> None:
    expected = (
        "accesscheck", "evaltest", "memcheck", "recread", "intcheck", "boundsgen", "airparse",
        "grouptest", "floatcheck", "shadowcheck", "symbenum", "drtest", "native-suite",
    )
    assert leanexe.TEST_SUBCMDS == expected
    for name in expected:
        assert leanexe.host_bin(name) == leanexe.TEST_BIN
    for name in leanexe.PROD_SUBCMDS:
        assert leanexe.host_bin(name) == leanexe.PROD_BIN
    with pytest.raises(ValueError):
        leanexe.host_bin("nonexistent-subcmd")


def test_pytest_plugin_terminal_summary_reads_output_and_xdist_results(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    sarif_p = tmp_path / "out.sarif"
    html_p = tmp_path / "out.html"
    sess = tmp_path / "xdist"
    sess.mkdir()
    (sess / "worker-gw0.results.jsonl").write_text(
        json.dumps({"nodeid": "t.py::test_a", "launches": 2, "findings": [], "err": ""}) + "\n",
        encoding="utf-8",
    )

    class _FakeReporter:
        def __init__(self) -> None:
            self.lines: list[str] = []

        def section(self, _title: str) -> None:
            pass

        def write_line(self, line: str) -> None:
            self.lines.append(line)

    class _FakeConfig:
        stash = pytest.Stash()

    st = pytest_plugin._State(
        folder=tmp_path,
        main=str(tmp_path / "idle.jsonl"),
        owned=False,
        fail_on=frozenset({"definite", "confirmed"}),
        keep=False,
        session_dir=sess,
        sarif_out=str(sarif_p),
        html_out=str(html_p),
    )
    cfg = _FakeConfig()
    cfg.stash[pytest_plugin.STATE] = st

    def _fake_ask(_exe, _what, reqs, **_kw):
        op = reqs[0]["op"]
        assert reqs[0]["doc"]["schema_version"] == "findings-v1"
        return [{"ok": True, "output": f"rendered:{op}"}]

    monkeypatch.setattr(leanexe, "ask_json", _fake_ask)
    rep = _FakeReporter()
    pytest_plugin.pytest_terminal_summary(rep, cfg)
    assert sarif_p.read_text(encoding="utf-8") == "rendered:render_sarif"
    assert html_p.read_text(encoding="utf-8") == "rendered:render_html"
    assert any("1 test(s) checked" in ln for ln in rep.lines)


def test_run_pipeline_via_native_lean(tmp_path: Path) -> None:
    rec = tmp_path / "rec.jsonl"
    rec.write_text(json.dumps({"phase": "start", "pid": 1, "epoch": 0}) + "\n", encoding="utf-8")
    res = airlean.run_pipeline([], str(rec), Options(gpu=False, hazard=False))
    assert isinstance(res, airlean.Analysis)
    assert res.bugs() == []


def test_recorder_dylib_builds_and_records_subprocess(tmp_path: Path) -> None:
    dylib = recorder.ensure_built()
    assert dylib.is_file()
    out = tmp_path / "smoke.jsonl"
    env = recorder.recorder_env(out, {"MTLREC_MAX_BYTES": "999", "MTLREC_AFTER": "1"}, max_bytes=0, after=False)
    assert env["MTLREC_MAX_BYTES"] == "0"
    assert "MTLREC_AFTER" not in env
    ds = recorder.record([sys.executable, "-c", "print('ok')"], out, timeout=30)
    assert isinstance(ds, list)
    assert (tmp_path / "smoke.jsonl.meta.jsonl").is_file()
