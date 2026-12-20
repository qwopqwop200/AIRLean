"""Targeted regression tests for the CLI, tools, and report bug audit
(BUG004, BUG110-BUG122, BUG124)."""
from __future__ import annotations

import builtins
import json
import subprocess
import tarfile
from pathlib import Path
from types import SimpleNamespace

import pytest
from test_diff import _doc, _finding

from airlean.cli import parser as cli_parser
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch, Finding
from airlean.engine.pipeline import DispatchReport
from airlean.errors import OK, UNTRUSTED, ToolError, UsageError
from airlean.report import diff as report_diff
from airlean.report import explain as report_explain
from airlean.report import export as report_export
from airlean.report import output as report_output
from airlean.tools import clean, doctor, report_fp, selftest, setup

# --------------------------------------------------------------------------- BUG004


def test_bug004_diff_preserves_baseline_suppressed_as_unchanged():
    """`--new-since` baseline suppressions must not be falsely reported as resolved in `airlean diff`."""
    old = _doc([
        _finding("aaaa1111aaaa1111", tier="definite", kind="oob-write", kernel="k_base"),
        _finding("bbbb2222bbbb2222", tier="definite", kind="oob-read", kernel="k_user_sup"),
    ])
    new = _doc([
        _finding(
            "aaaa1111aaaa1111",
            tier="definite",
            kind="oob-write",
            kernel="k_base",
            suppressed="also in the baseline base.json",
        ),
        _finding(
            "bbbb2222bbbb2222",
            tier="definite",
            kind="oob-read",
            kernel="k_user_sup",
            suppressed="accepted in .airlean-suppress.toml",
        ),
        _finding("cccc3333cccc3333", tier="confirmed", kind="race", kernel="k_new"),
    ])

    res = report_diff.diff_documents(old, new)
    assert [x["fingerprint"] for x in res["unchanged"]] == ["aaaa1111aaaa1111"]
    assert [x["fingerprint"] for x in res["resolved"]] == ["bbbb2222bbbb2222"]
    assert [x["fingerprint"] for x in res["added"]] == ["cccc3333cccc3333"]
    assert res["summary"]["unchanged"] == 1
    assert res["summary"]["resolved"] == 1
    assert res["summary"]["added"] == 1

    res_inc = report_diff.diff_documents(old, new, include_suppressed=True)
    assert sorted(x["fingerprint"] for x in res_inc["unchanged"]) == [
        "aaaa1111aaaa1111",
        "bbbb2222bbbb2222",
    ]
    assert res_inc["summary"]["resolved"] == 0


def test_bug004_diff_coverage_excludes_unchanged_baseline_launches():
    """`--changed-since` unchanged-baseline skips must not falsely trip `--fail-on-coverage-drop`."""
    base = _doc([], launches=10, full=10)

    # 7 unchanged + 3 changed (all 3 fully analysed) -> no coverage drop.
    partial_unchanged = _doc(
        [],
        launches=10,
        full=3,
        not_analysed={"code unchanged since the baseline": 7},
    )
    res_part = report_diff.diff_documents(base, partial_unchanged)
    assert res_part["coverage"]["full_ratio"]["new"] == 1.0
    assert res_part["coverage"]["dropped"] is False
    assert report_diff.diff_exit_code(res_part, fail_on_coverage_drop=True) == OK

    # All 10 unchanged -> no changed launches dropped.
    all_unchanged = _doc(
        [],
        launches=10,
        full=0,
        not_analysed={"code unchanged since the baseline": 10},
    )
    res_all = report_diff.diff_documents(base, all_unchanged)
    assert res_all["coverage"]["dropped"] is False
    assert report_diff.diff_exit_code(res_all, fail_on_coverage_drop=True) == OK

    # 7 unchanged + 2 full + 1 unsupported -> real drop on changed launches (2/3 < 1.0).
    real_drop = _doc(
        [],
        launches=10,
        full=2,
        not_analysed={"code unchanged since the baseline": 7, "unsupported": 1},
    )
    res_drop = report_diff.diff_documents(base, real_drop)
    assert res_drop["coverage"]["dropped"] is True
    assert report_diff.diff_exit_code(res_drop, fail_on_coverage_drop=True) == UNTRUSTED

    # 0 launches (without unchanged-baseline skips) still counts as coverage drop.
    zero_run = _doc([], launches=0, full=0)
    res_zero = report_diff.diff_documents(base, zero_run)
    assert res_zero["coverage"]["dropped"] is True
    assert report_diff.diff_exit_code(res_zero, fail_on_coverage_drop=True) == UNTRUSTED


# --------------------------------------------------------------------------- BUG110


def test_bug110_clean_never_follows_symlinked_directories(tmp_path: Path, monkeypatch):
    """`airlean clean` must never traverse symlinked dirs under OUT and delete external files."""
    ext = tmp_path / "external"
    ext.mkdir()
    ext_jsonl = ext / "keep.jsonl"
    ext_jsonl.write_text("{}\n")
    ext_dylib = ext / "libmtlrec.dylib"
    ext_dylib.write_bytes(b"dylib")
    ext_libs = ext / "libs"
    ext_libs.mkdir()
    ext_lib_file = ext_libs / "k.metallib"
    ext_lib_file.write_bytes(b"metal")

    out = tmp_path / "out"
    out.mkdir()
    monkeypatch.setattr(clean, "OUT", out)
    monkeypatch.setattr(clean, "RECORDINGS", out / "recordings")
    monkeypatch.setattr(clean, "CACHE", out / "cache")
    monkeypatch.setattr(clean, "RESULTS", out / "results")

    # Symlinked roots & legacy dirs pointing outside OUT
    (out / "cache").symlink_to(ext)
    (out / "results").symlink_to(ext)
    (out / "suite").symlink_to(ext)
    (out / "record").symlink_to(ext)

    # Real legacy dir containing a symlinked subdirectory
    (out / "regress").mkdir()
    (out / "regress" / "sub").symlink_to(ext)

    # Real recordings dir containing a symlinked folder and a broken symlink child
    rec = out / "recordings"
    rec.mkdir()
    (rec / "check").symlink_to(ext)
    broken = rec / "broken"
    broken.symlink_to(tmp_path / "does_not_exist")

    assert clean.run(recordings=True, cache=True, results=True, yes=True) == OK

    # External target and all files inside it remain untouched
    assert ext_jsonl.is_file()
    assert ext_dylib.is_file()
    assert ext_lib_file.is_file()
    # Direct broken symlink child inside recordings/ is still cleaned up
    assert not broken.is_symlink()


# --------------------------------------------------------------------------- BUG111


def test_bug111_bash_completion_passes_bash_syntax_check():
    """Generated bash completion must parse cleanly under macOS /bin/bash (Bash 3.2, no extglob)."""
    script = cli_parser.generate_completion("bash")
    assert "@(" not in script
    r = subprocess.run(["/bin/bash", "-n"], input=script, text=True, capture_output=True, timeout=30)
    assert r.returncode == 0, r.stderr


# --------------------------------------------------------------------------- BUG112, BUG113, BUG114


def test_bug112_report_fp_none_seq_raises_usage_error(tmp_path: Path, monkeypatch):
    rec = tmp_path / "r.jsonl"
    rec.write_text(Dispatch(kernel="k", seq=0, pid=1).to_json() + "\n")
    hit = Finding("dispatch-race", DEFINITE, "k", "race")
    monkeypatch.setattr(
        report_explain,
        "resolve_fingerprint_finding",
        lambda *a, **kw: (hit, None, None),
    )
    with pytest.raises(UsageError, match="has no dispatch sequence number"):
        report_fp.run(rec, None, fingerprint="abcd1234")


def test_bug113_report_fp_regular_file_out_raises_usage_error(tmp_path: Path):
    rec = tmp_path / "r.jsonl"
    rec.write_text(Dispatch(kernel="k", seq=0, pid=1).to_json() + "\n")
    not_a_dir = tmp_path / "existing_file.txt"
    not_a_dir.write_text("hello")
    with pytest.raises(UsageError, match="not a directory"):
        report_fp.run(rec, 0, out=str(not_a_dir))


def test_bug114_report_fp_dot_out_archive_uses_resolved_name(tmp_path: Path, monkeypatch):
    rec = tmp_path / "r.jsonl"
    rec.write_text(Dispatch(kernel="k", seq=0, pid=1).to_json() + "\n")
    work = tmp_path / "my_fp_dir"
    work.mkdir()

    def _fake_export(_rec, _seq, out, **_kw):
        p = Path(out)
        (p / "buffers").mkdir(parents=True, exist_ok=True)
        (p / "launch.json").write_text(json.dumps({"kernel": "k", "buffers": [], "expect": []}))
        return p

    monkeypatch.setattr(report_export, "export", _fake_export)
    monkeypatch.setattr(doctor, "device", lambda: ("Apple M4 Pro", "Apple9"))
    monkeypatch.setattr(doctor, "toolchain", lambda: doctor.Check(doctor.OK, "Metal toolchain", "Apple metal 1"))
    monkeypatch.chdir(work)

    arch = report_fp.run(rec, 0, out=".", archive=True)
    assert arch == work.resolve().parent / "my_fp_dir.tar.gz"
    assert arch.is_file()
    with tarfile.open(arch, "r:gz") as tf:
        names = tf.getnames()
    assert names
    assert all(not n.startswith("/") for n in names)
    assert all(n.startswith("my_fp_dir/") for n in names)
    assert "my_fp_dir/ISSUE.md" in names


# --------------------------------------------------------------------------- BUG115


def test_bug115_selftest_fixed_control_with_suspect_returns_differ(monkeypatch):
    def _fake_run(cmd, **_kw):
        return subprocess.CompletedProcess(
            cmd,
            returncode=OK,
            stdout="no CONFIRMED/DEFINITE findings (1 SUSPECT)\n",
            stderr="",
        )

    monkeypatch.setattr(selftest.subprocess, "run", _fake_run)
    outcome, detail = selftest._run_wheel_case(Path("metal_oob_fixed.py"), expect_bug=False)
    assert outcome == "differ"
    assert "SUSPECT" in detail

    def _fake_clean(cmd, **_kw):
        return subprocess.CompletedProcess(cmd, returncode=OK, stdout="no findings\n", stderr="")

    monkeypatch.setattr(selftest.subprocess, "run", _fake_clean)
    assert selftest._run_wheel_case(Path("metal_oob_fixed.py"), expect_bug=False) == ("pass", "")


# --------------------------------------------------------------------------- BUG116


def test_bug116_doctor_packed_numeric_probe_import_and_metal41_handling(monkeypatch):
    from airlean.air import compile as air_compile

    # 1. Wheel install missing eval.research -> skips cleanly
    real_import = builtins.__import__

    def _missing_eval(name, *args, **kwargs):
        if name == "eval" or name.startswith("eval.research"):
            exc = ModuleNotFoundError(f"No module named {name!r}", name=name)
            raise exc
        return real_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", _missing_eval)
    assert doctor._packed_numeric_probe() == ([], "skipped (source checkout only)")

    # 2. Broken non-eval import is NOT silently swallowed as wheel skip
    def _broken_dep(name, *args, **kwargs):
        if name == "eval.research.harness":
            raise ModuleNotFoundError("No module named 'some_missing_dep'", name="some_missing_dep")
        return real_import(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", _broken_dep)
    with pytest.raises(ModuleNotFoundError, match="some_missing_dep"):
        doctor._packed_numeric_probe()

    monkeypatch.setattr(builtins, "__import__", real_import)

    # 3. compile_error skips ONLY when toolchain predates Metal 4.1
    fake_gpu_res = SimpleNamespace(status="compile_error", ok=False, error="metal 4.1 syntax error", bufs=[])
    fake_gpu = SimpleNamespace(run=lambda *a, **kw: fake_gpu_res)
    from eval.research import harness as eval_harness

    monkeypatch.setattr(eval_harness, "gpu", lambda: fake_gpu)
    monkeypatch.setattr(air_compile, "std_supported", lambda _std: False)
    assert doctor._packed_numeric_probe() == ([], "skipped (toolchain predates Metal 4.1)")

    monkeypatch.setattr(air_compile, "std_supported", lambda _std: True)
    errs, detail = doctor._packed_numeric_probe()
    assert detail == ""
    assert len(errs) == 1 and "compile_error" in errs[0]


# --------------------------------------------------------------------------- BUG117


def test_bug117_toolchain_checks_tolerate_empty_output(monkeypatch):
    empty_ok = subprocess.CompletedProcess(["xcrun"], returncode=0, stdout="", stderr="")
    monkeypatch.setattr(doctor, "_xcrun", lambda *_a: empty_ok)
    chk = doctor.toolchain()
    assert chk.status == doctor.OK and chk.detail == ""

    monkeypatch.setattr(setup, "_run", lambda *_a, **_kw: empty_ok)
    cl = setup.Checklist()
    assert setup.check_toolchain(cl, offer=False) is True
    assert cl.rows[-1] == (True, "Metal toolchain (xcrun metal)", "")


# --------------------------------------------------------------------------- BUG118


def test_bug118_export_pair_merges_disjoint_and_overlapping_slices(tmp_path: Path, monkeypatch):
    da = Dispatch(
        seq=0,
        kernel="ka",
        dispatch_kind="threads",
        grid=(4, 1, 1),
        threads_per_threadgroup=(4, 1, 1),
        buffers=[
            BufferBinding(
                index=0, length=8, offset=0, buffer_id="0x1", alloc_length=16,
                data=b"AAAAAAAA", data_valid=True,
            ),
            BufferBinding(
                index=1, length=8, offset=8, buffer_id="0x1", alloc_length=16,
                data=b"BBBBBBBB", data_valid=True,
            ),
        ],
    )
    db = Dispatch(
        seq=1,
        kernel="kb",
        dispatch_kind="threads",
        grid=(4, 1, 1),
        threads_per_threadgroup=(4, 1, 1),
        buffers=[
            BufferBinding(
                index=0, length=16, offset=8, buffer_id="0x1", alloc_length=24,
                data=b"XXXXXXXXCCCCCCCC", data_valid=True, data_before=b"YYYYYYYY",
            ),
        ],
    )
    rec = tmp_path / "pair.jsonl"
    rec.write_text(da.to_json() + "\n" + db.to_json() + "\n")

    monkeypatch.setattr(
        report_export,
        "code_of",
        lambda d, _air: ({"kind": "source", "file": f"{d.kernel}.metal", "compile_options": {}}, "kernel void k() {}", None),
    )
    monkeypatch.setattr(report_export, "environment", lambda *_a: {"airlean": "test"})
    monkeypatch.setattr(
        report_export.subprocess,
        "run",
        lambda cmd, **_kw: subprocess.CompletedProcess(cmd, returncode=0, stdout="[]\n", stderr=""),
    )

    out = report_export.export_pair(rec, 0, 1, tmp_path / "bundle", log=lambda _s: None)
    merged = (out / "buffers" / "b0.bin").read_bytes()
    assert merged == b"AAAAAAAABBBBBBBBCCCCCCCC"


# --------------------------------------------------------------------------- BUG119


def test_bug119_explain_and_explain_data_verify_seals_and_tag_code(tmp_path: Path, monkeypatch):
    from airlean.engine import pipeline, verify

    ll = tmp_path / "k.ll"
    ll.write_text("define void @k() { ret void }\n")
    d = Dispatch(
        seq=0,
        pid=1,
        kernel="k",
        source="kernel void k() {}",
        library_kind="source",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
    )
    rec = tmp_path / "r.jsonl"
    rec.write_text(d.to_json() + "\n")

    def _forged_analyze(*_a, **_kw):
        f = Finding(
            kind="oob-read",
            tier=DEFINITE,
            kernel="k",
            line=1,
            message="forged",
            thread=((0, 0, 0), (0, 0, 0)),
            details={"source": "sem", "rule": "out-of-bounds", "offset": 4, "bytes": 4, "size": 4, "lean": "verified"},
        )
        return DispatchReport(dispatch=d, ll=str(ll), how="test", findings=[f])

    monkeypatch.setattr(pipeline, "analyze_dispatch", _forged_analyze)
    monkeypatch.setattr(verify, "lean_replay", lambda *a, **kw: None)

    for fn in (report_explain.explain, report_explain.explain_data):
        with pytest.raises(ToolError, match="unsealed"):
            fn(rec, 0)

    # Also verify tag_code populates details["code"] during _finalize_explain (checked with a SUSPECT finding)
    suspect_f = Finding(kind="oob-read", tier=SUSPECT, kernel="k", line=1, message="m", details={"source": "sem"})
    rep = DispatchReport(dispatch=d, ll=str(ll), how="test", findings=[suspect_f])
    report_explain._finalize_explain(rep, d, rec)
    assert "code" in (rep.findings[0].details or {})


# --------------------------------------------------------------------------- BUG120


def test_bug120_export_interpreter_caps_untested_and_gates_preview(tmp_path: Path, monkeypatch):
    from airlean.engine import pipeline, verify

    ll = tmp_path / "k.ll"
    ll.write_text("define void @k() { ret void }\n")
    d = Dispatch(kernel="k", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1))
    b = report_export.Bundle(
        d=d,
        code={"kind": "source", "file": "k.metal", "compile_options": {}},
        code_file="",
        ll=ll,
        allocs={},
        bindings=[],
        grid=(1, 1, 1),
        checks=[],
        environment={
            "recorded_on": [
                {"gpu_family": "Apple99", "macos": "99.0", "macos_build": "99Z99", "gpu": "Apple M99"},
            ],
        },
    )
    preview_f = Finding(
        kind="infinite-loop",
        tier=DEFINITE,
        kernel="k",
        line=1,
        message="loops",
        thread=((0, 0, 0), (0, 0, 0)),
        details={"source": "sem", "rule": "infinite-loop", "lean": "verified"},
    )
    measured_f = Finding(
        kind="race",
        tier=DEFINITE,
        kernel="k",
        line=1,
        message="relaxed flag race",
        thread=((0, 0, 0), (0, 0, 0)),
        other_thread=((0, 0, 0), (1, 0, 0)),
        details={"source": "sem", "rule": "race-relaxed-flag", "address": 0, "other_line": 2, "lean": "verified"},
    )
    rep = DispatchReport(dispatch=d, ll=str(ll), how="test", findings=[preview_f, measured_f])
    monkeypatch.setattr(report_export, "standalone", lambda _b: d)
    monkeypatch.setattr(pipeline, "analyze_dispatch", lambda *a, **kw: rep)
    monkeypatch.setattr(verify, "lean_replay", lambda *a, **kw: None)

    found = report_export.interpreter(b)
    assert found == []
    assert preview_f.tier == SUSPECT and preview_f.details.get("preview") is True
    assert measured_f.tier == SUSPECT and measured_f.details.get("untested_hardware") is True


# --------------------------------------------------------------------------- BUG121


def test_bug121_causal_slice_keeps_constant_and_aggregate_stores():
    steps = [
        {"line": 1, "instruction": "%p = getelementptr inbounds i32, i32* %base, i64 %i", "value": "0x10", "src": None},
        {"line": 2, "instruction": "store i32 0, i32* %p, align 4 ; zero init", "value": None, "src": None},
        {
            "line": 3,
            "instruction": "store { i32, float } { i32 0, float 1.0 }, { i32, float } addrspace(1)* %q, align 4",
            "value": None,
            "src": None,
        },
        {"line": 4, "instruction": "store i32 %val, i32* %other, align 4", "value": None, "src": None},
    ]

    sl_p = report_explain.causal_slice(steps, "%x = load i32, i32* %p, align 4", fault_line=5)
    assert [(s["line"], s["role"]) for s in sl_p] == [(1, "def"), (2, "store"), (5, "fault")]

    sl_q = report_explain.causal_slice(steps, "%y = load { i32, float }, { i32, float } addrspace(1)* %q", fault_line=6)
    assert [(s["line"], s["role"]) for s in sl_q] == [(3, "store"), (6, "fault")]

    # Storing %val into unrelated %other must NOT pull line 4 into a slice that only needs %val
    sl_val = report_explain.causal_slice(steps, "%z = add i32 %val, 1", fault_line=7)
    assert all(s["line"] != 4 or s["role"] == "context" for s in sl_val)
    assert not any(s["line"] == 4 and s["role"] == "store" for s in sl_val)


# --------------------------------------------------------------------------- BUG122


def test_bug122_sarif_coverage_summary_formats_dict_replay_failed():
    cov = {
        "launches": 4,
        "full": 2,
        "generated_inputs": 1,
        "replay_failed": {"compile": 1, "timeout": 2},
    }
    text = report_output._sarif_coverage_summary(cov)
    assert "replay failed (compile: 1, timeout: 2)" in text

    doc = _doc([], launches=4, full=2)
    doc["coverage"]["replay_failed"] = {"compile": 1, "timeout": 2}
    s = report_output.sarif(doc)
    notes = s["runs"][0]["invocations"][0]["toolExecutionNotifications"]
    assert any("replay failed (compile: 1, timeout: 2)" in n["message"]["text"] for n in notes)


# --------------------------------------------------------------------------- BUG124


def test_bug124_github_summary_escapes_newlines_and_carriage_returns():
    f = _finding(
        "abcd1234abcd1234",
        tier="definite",
        kind="oob-read",
        kernel="kern\nname",
        src="foo\r\nbar.metal:10",
        suppressed="line1\r\nline2|pipe",
    )
    doc = _doc([f], launches=1, full=1)
    md = report_output.summary(doc)
    table_lines = [ln for ln in md.splitlines() if ln.startswith("|")]
    # Header + separator + exactly 1 finding row, all single-line
    assert len(table_lines) == 3
    row = table_lines[2]
    assert row.startswith("| ") and row.endswith(" |")
    assert "line1  line2\\|pipe" in row
    assert "kern name" in row
    assert "foo  bar.metal:10" in row
