"""Regression tests for core engine, GPU check, pytest plugin, and kernel helper fixes."""
from __future__ import annotations

from collections import Counter
from pathlib import Path
from types import SimpleNamespace

import pytest

from airlean import pytest_plugin
from airlean.checks import kernel as kcheck
from airlean.dispatch import BufferBinding, Dispatch, Finding
from airlean.engine import config, loadwait, shard
from airlean.errors import ToolError, UsageError
from airlean.gpu import check as gpucheck
from airlean.gpu import noninterference
from airlean.hw import registry as hwreg
from airlean.lean import verdict


def test_shard_merge_preserves_distinct_keys_when_tiers_out_of_order(monkeypatch):
    """P061: _guard_merged_findings must not sort before _merge_findings_dicts zips original keys."""
    monkeypatch.setattr(verdict, "answers", lambda what, reqs: [{"violation": None} for _ in reqs])
    f_suspect = {"tier": "suspect", "kind": "race", "kernel": "k_a", "line": 10, "message": "a", "details": {}}
    f_confirmed = {"tier": "confirmed", "kind": "oob-write", "kernel": "k_b", "line": 20, "message": "b",
                   "details": {"observed": "gpu-validation"}}
    merged = shard._merge_findings_dicts([f_suspect, f_confirmed], Counter())
    assert len(merged) == 2
    by_kernel = {f["kernel"]: f["tier"] for f in merged}
    assert by_kernel == {"k_a": "suspect", "k_b": "confirmed"}


def test_shard_guard_raises_tool_error_on_verdict_error(monkeypatch):
    """P062: rejected Lean guard answers raise ToolError instead of being approved silently."""
    monkeypatch.setattr(verdict, "ask", lambda reqs: [{"error": "bad request"} for _ in reqs])
    f_confirmed = {"tier": "confirmed", "kind": "oob-write", "kernel": "k", "line": 1, "message": "m", "details": {}}
    with pytest.raises(ToolError):
        shard._guard_merged_findings([f_confirmed], Counter())


def test_pytest_plugin_session_doc_reports_exit_4_on_tool_failure():
    """P046: tool failures in pytest plugin produce exit_code 4 (unless findings yield exit 1)."""
    st = pytest_plugin._State(folder=None, main=None, owned=False, fail_on=frozenset({"confirmed", "definite"}),
                              keep=False)
    doc_err = pytest_plugin._build_session_doc(st, [
        {"nodeid": "test_a.py::test_x", "error": "leaneval crashed", "launches": 0, "full": 0, "findings": []},
    ])
    assert doc_err["exit_code"] == 4

    doc_tf = pytest_plugin._build_session_doc(st, [
        {"nodeid": "test_a.py::test_y", "error": None, "tool_failures": ["boom"],
         "notes": ["tool failure: boom"], "launches": 1, "full": 0, "findings": []},
    ])
    assert doc_tf["exit_code"] == 4

    doc_both = pytest_plugin._build_session_doc(st, [
        {"nodeid": "test_a.py::test_z", "error": "boom", "launches": 1, "full": 1,
         "findings": [{"tier": "definite", "kind": "oob-read", "kernel": "k", "line": 1, "message": "m",
                       "details": {}}]},
    ])
    assert doc_both["exit_code"] == 1


def test_noninterference_negative_hi_does_not_wrap():
    """P078: extent strictly below binding offset must not wrap NumPy slice mask[0:hi]."""
    b = BufferBinding(index=0, length=16, offset=32, buffer_id="buf0", extent=(0, 0), extent_src="torch-input")
    res = noninterference._binding_outside_spec(b, 16, {})
    assert res is not None
    mask, _, _ = res
    assert not mask.any()

    b_main = BufferBinding(index=0, length=16, offset=32, buffer_id="buf0")
    b_sib = BufferBinding(index=1, length=16, offset=32, buffer_id="buf0", extent=(0, 8), extent_src="torch-input")
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
                 buffers=[b_main, b_sib])
    live = noninterference._sibling_live_mask(b_main, 16, d, {}, {})
    assert not live.any()


def test_clean_duplicate_exact_launch_does_not_downgrade_chained_consumer(monkeypatch):
    """P077: clean duplicate exact launch must not set cb_fault_seq and downgrade later consumers."""
    from airlean.gpu import runner as gpurunner
    from airlean.gpu.runner import GpuResult

    d1 = Dispatch(pid=1, epoch=0, seq=1, kernel="prod", dispatch_kind="threads", grid=(1, 1, 1),
                  threads_per_threadgroup=(1, 1, 1), command_buffer="cb1", source="kernel void prod() {}",
                  buffers=[BufferBinding(index=0, length=4, buffer_id="b0", data=b"\x01\x00\x00\x00", data_valid=True)])
    d2 = Dispatch(pid=1, epoch=0, seq=2, kernel="prod", dispatch_kind="threads", grid=(1, 1, 1),
                  threads_per_threadgroup=(1, 1, 1), command_buffer="cb1", source="kernel void prod() {}",
                  buffers=[BufferBinding(index=0, length=4, buffer_id="b0", data=b"\x01\x00\x00\x00", data_valid=True)])
    d3 = Dispatch(pid=1, epoch=0, seq=3, kernel="cons", dispatch_kind="threads", grid=(1, 1, 1),
                  threads_per_threadgroup=(1, 1, 1), command_buffer="cb1", source="kernel void cons() {}",
                  buffers=[BufferBinding(index=0, length=4, buffer_id="b0", data=b"\x00\x00\x00\x00", data_valid=False)])

    monkeypatch.setattr(gpucheck, "_producer_uses_atomics", lambda *a, **k: False)
    monkeypatch.setattr(gpucheck, "_writable_indices", lambda *a, **k: {0})
    monkeypatch.setattr(gpucheck, "not_replayable", lambda d: None)
    monkeypatch.setattr(gpucheck, "replay_view", lambda d: (d, True))

    def fake_run_on_gpu(rd, code=None, inputs=None, timeout_s=120, validation=False, isolate=True, outputs=True):
        if rd.kernel == "cons" and validation:
            return GpuResult(status="validation", validation_messages=["msg"])
        return GpuResult(status="ok", buffers_out={0: b"\x02\x00\x00\x00"})

    monkeypatch.setattr(gpurunner, "run_on_gpu", fake_run_on_gpu)
    monkeypatch.setattr(
        gpucheck,
        "validation_findings",
        lambda d, val, exact, plain_status: (
            [Finding(kind="oob-write", tier="confirmed", kernel=d.kernel, message="oob",
                     details={"observed": "gpu-validation", "inputs_exact": exact})]
            if val.status == "validation" else []
        ),
    )

    ops = [SimpleNamespace(kind="dispatch", seq=s, cb="cb1", n=s) for s in (1, 2, 3)]
    events = {(1, 0): SimpleNamespace(pid=1, epoch=0, ops=ops, lost=[], cbs={"cb1": {"committed": True}})}
    res = gpucheck.check_dispatches([d1, d2, d3], events=events, validate=True, workers=1, dedupe=True)
    cons_chk = next(r for r in res if r.dispatch.kernel == "cons")
    assert cons_chk.inputs_exact is True
    assert cons_chk.findings and cons_chk.findings[0].tier == "confirmed"


def test_known_mathtabs_drops_conflicting_hashes_for_same_chip(tmp_path: Path):
    """P080: known_mathtabs returns a chip hash only when all profiles for that chip agree."""
    import json

    base = json.loads((hwreg.PROFILES_DIR / "apple-m4-pro-macos-27.2-26b123.json").read_text(encoding="utf-8"))
    p1 = dict(base, id="apple-m4-pro-macos-27.2-26b123", os_build="26B123", mathtab_sha256="a" * 64)
    p2 = dict(base, id="apple-m4-pro-macos-27.2-26b124", os_build="26B124", mathtab_sha256="b" * 64)
    (tmp_path / "apple-m4-pro-macos-27.2-26b123.json").write_text(json.dumps(p1), encoding="utf-8")
    (tmp_path / "apple-m4-pro-macos-27.2-26b124.json").write_text(json.dumps(p2), encoding="utf-8")
    assert hwreg.known_mathtabs(tmp_path) == {}
    by_b = hwreg.known_mathtabs_by_build(tmp_path)
    assert by_b[(base["chip"], hwreg.norm_build("26b123"))] == "a" * 64
    assert by_b[(base["chip"], hwreg.norm_build("26b124"))] == "b" * 64


def test_kernel_valueless_define_and_config_loadwait_guards(tmp_path: Path, monkeypatch):
    """P146/P141: valueless -D maps to '1'; non-list suppress raises UsageError; bad AIRLEAN_MAX_LOAD -> 0.0."""
    def_map, opts = kcheck._build_compile_options(["FOO", "BAR=2"], None, None, None)
    assert def_map == {"FOO": None, "BAR": "2"}
    assert opts["preprocessorMacros"] == {"FOO": "1", "BAR": "2"}

    bad_toml = tmp_path / "bad.toml"
    bad_toml.write_text('suppress = "not-a-list"\n', encoding="utf-8")
    with pytest.raises(UsageError):
        config.load_suppressions(bad_toml)

    monkeypatch.setenv(loadwait.ENV, "not-a-number")
    assert loadwait.limit() == 0.0
    monkeypatch.setenv(loadwait.ENV, "nan")
    assert loadwait.limit() == 0.0
    monkeypatch.setenv(loadwait.ENV, "-3")
    assert loadwait.limit() == 0.0
