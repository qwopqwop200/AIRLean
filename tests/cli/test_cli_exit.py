"""Exit codes (docs/usage.md#exit-codes): one test per code and per precedence rule."""
import types

import pytest

from airlean import analyze, cli
from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, Finding
from airlean.errors import (FINDINGS, OK, TOOL, UNTRUSTED, USAGE, RunStatus, ToolError, UsageError,
                            exit_code)
from forged import allow_forged, fault


def _f(tier):
    # a CONFIRMED/DEFINITE finding carries the evidence the tier guards ask for (airlean/findings.py)
    if tier == CONFIRMED:
        det = dict(source="gpu-validation", inputs_exact=True, raw=["Invalid load"])
        return Finding("oob-read", tier, "k", "m", details=det)
    return fault("oob-read", tier, "k", "m")


def _status(tool=(), untrusted=()):
    return RunStatus(tool_failures=list(tool), untrusted=list(untrusted))


# ---------------------------------------------------------------- exit_code

def test_ok_without_findings_or_problems():
    assert exit_code([]) == OK
    assert exit_code([], _status()) == OK


@pytest.mark.parametrize("tier", [CONFIRMED, DEFINITE])
def test_findings_at_default_fail_on(tier):
    assert exit_code([_f(tier)]) == FINDINGS


def test_suspect_alone_is_below_default_fail_on():
    assert exit_code([_f(SUSPECT)]) == OK


def test_fail_on_is_honoured():
    assert exit_code([_f(SUSPECT)], fail_on={CONFIRMED, DEFINITE, SUSPECT}) == FINDINGS
    assert exit_code([_f(DEFINITE)], fail_on={CONFIRMED}) == OK


def test_tool_failure():
    assert exit_code([], _status(tool=["worker pool died"])) == TOOL


def test_untrusted_run():
    assert exit_code([], _status(untrusted=["program crashed"])) == UNTRUSTED


def test_findings_win_over_tool_failure_and_untrusted_run():
    st = _status(tool=["worker pool died"], untrusted=["program crashed"])
    assert exit_code([_f(DEFINITE)], st) == FINDINGS


def test_tool_failure_wins_over_untrusted_run():
    assert exit_code([], _status(tool=["z3 missing"], untrusted=["timeout"])) == TOOL


def test_untrusted_run_wins_over_suspect_below_fail_on():
    assert exit_code([_f(SUSPECT)], _status(untrusted=["timeout"])) == UNTRUSTED


# ---------------------------------------------------------------- cli.main

def test_argparse_usage_error_exits_2():
    with pytest.raises(SystemExit) as e:
        cli.main(["analyze", "r.jsonl", "--no-such-flag"])
    assert e.value.code == USAGE


def test_usage_error_exits_2(capsys):
    assert cli.main(["check"]) == USAGE
    assert capsys.readouterr().err.startswith("airlean: error: nothing to check")


def _raise(exc):
    def fn(a):
        raise exc
    return fn


def test_tool_error_exits_4_with_one_line(monkeypatch, capsys):
    monkeypatch.setattr(cli, "cmd_analyze", _raise(ToolError("Metal toolchain missing")))
    assert cli.main(["analyze", "r.jsonl"]) == TOOL
    assert capsys.readouterr().err == "airlean: tool failure: Metal toolchain missing\n"


def test_unexpected_crash_exits_4_not_1_with_one_line(monkeypatch, capsys):
    monkeypatch.setattr(cli, "cmd_analyze", _raise(RuntimeError("boom")))
    assert cli.main(["analyze", "r.jsonl"]) == TOOL
    assert capsys.readouterr().err == ("airlean: tool failure: RuntimeError: boom "
                                       "(--debug prints the traceback)\n")


def test_crash_before_the_command_exits_4_not_1(monkeypatch, capsys):
    # reading the configuration runs before the command: a crash there is AIRLean's too
    monkeypatch.setattr(cli.config, "apply", lambda p, argv: _raise(RuntimeError("boom"))(p))
    assert cli.main(["analyze", "r.jsonl"]) == TOOL
    assert capsys.readouterr().err.startswith("airlean: tool failure: RuntimeError: boom")


def test_bad_cache_cap_is_a_usage_error(monkeypatch, capsys):
    monkeypatch.setenv("AIRLEAN_CACHE_MAX_GB", "lots")
    monkeypatch.setattr(cli.paths, "trim_cache", lambda: cli.paths.cache_cap() and 0)  # conftest stubs it
    assert cli.main(["analyze", "r.jsonl"]) == USAGE
    assert capsys.readouterr().err == "airlean: error: AIRLEAN_CACHE_MAX_GB='lots' is not a number of GiB\n"


@pytest.mark.parametrize("argv", [["--debug", "analyze", "r.jsonl"], ["analyze", "--debug", "r.jsonl"]])
@pytest.mark.parametrize("exc", [RuntimeError("boom"), ToolError("boom"), UsageError("boom")])
def test_debug_prints_the_traceback(monkeypatch, capsys, argv, exc):
    monkeypatch.setattr(cli, "cmd_analyze", _raise(exc))
    cli.main(argv)
    err = capsys.readouterr().err
    assert err.startswith("Traceback") and err.endswith("boom\n") and "--debug" not in err


def _analyze(monkeypatch, tmp_path, findings, status):
    rec = tmp_path / "r.jsonl"
    rec.write_text("")
    # one launch, fully analysed: an empty recording is exit 3 (tests/cli/test_program_status.py)
    res = analyze.Analysis(findings=findings, status=status,
                           coverage=analyze.Coverage(launches=1, full=1))
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: res)
    allow_forged(monkeypatch)
    return cli.main(["analyze", str(rec), "--no-hazard"])


@pytest.mark.parametrize("findings,status,code", [
    ([], _status(), OK),
    ([_f(DEFINITE)], _status(), FINDINGS),
    ([], _status(tool=["worker pool died"]), TOOL),
    ([], _status(untrusted=["program crashed"]), UNTRUSTED),
    ([_f(CONFIRMED)], _status(tool=["worker pool died"], untrusted=["program crashed"]), FINDINGS),
])
def test_analyze_maps_result_to_exit_code(monkeypatch, tmp_path, findings, status, code):
    assert _analyze(monkeypatch, tmp_path, findings, status) == code


@pytest.mark.parametrize("fail_on,findings,code", [
    ("confirmed", [_f(DEFINITE)], OK),     # suspect: test_findings_that_fail_the_run_are_printed
    ("Confirmed,DEFINITE", [_f(DEFINITE)], FINDINGS),
])
def test_fail_on_flag(monkeypatch, tmp_path, fail_on, findings, code):
    rec = tmp_path / "r.jsonl"
    rec.write_text("")
    res = analyze.Analysis(findings=findings, coverage=analyze.Coverage(launches=1, full=1))
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: res)
    allow_forged(monkeypatch)
    assert cli.main(["analyze", str(rec), "--no-hazard", "--fail-on", fail_on]) == code


def test_findings_that_fail_the_run_are_printed(monkeypatch, tmp_path, capsys):
    """--fail-on suspect without --all: the SUSPECT finding that gives exit 1 is printed."""
    rec = tmp_path / "r.jsonl"
    rec.write_text("")
    res = analyze.Analysis(findings=[Finding("race", SUSPECT, "kern", "racy")],
                           coverage=analyze.Coverage(launches=1, full=1))
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: res)
    assert cli.main(["analyze", str(rec), "--no-hazard", "--fail-on", "suspect"]) == FINDINGS
    assert "[SUSPECT] race in kern" in capsys.readouterr().out
    assert cli.main(["analyze", str(rec), "--no-hazard"]) == OK
    assert "[SUSPECT]" not in capsys.readouterr().out


def test_fail_on_unknown_tier_is_a_usage_error(capsys):
    with pytest.raises(SystemExit) as e:
        cli.main(["analyze", "r.jsonl", "--fail-on", "definite,sus"])
    assert e.value.code == USAGE and "unknown tier sus" in capsys.readouterr().err


@pytest.mark.parametrize("argv", [["analyze", "r.jsonl", "--max-per-kernel", "-1"],
                                  ["analyze", "r.jsonl", "--repeats", "-3"],
                                  ["analyze", "r.jsonl", "--diffexec-time-limit", "0"],
                                  ["check", "--workers", "-2", "-c", "1"],
                                  ["clean", "--older-than", "-1", "--yes"]])
def test_negative_counts_are_usage_errors(argv, monkeypatch, capsys):
    for name in ("cmd_analyze", "cmd_check", "cmd_clean"):     # never run (clean would delete)
        monkeypatch.setattr(cli, name, _raise(AssertionError("ran")))
    with pytest.raises(SystemExit) as e:
        cli.main(argv)
    assert e.value.code == USAGE and "is not" in capsys.readouterr().err


def test_notes_are_printed_when_findings_win(monkeypatch, tmp_path, capsys):
    st = _status(tool=["worker pool died"], untrusted=["program crashed"])
    assert _analyze(monkeypatch, tmp_path, [_f(DEFINITE)], st) == FINDINGS
    err = capsys.readouterr().err
    assert "airlean: tool failure: worker pool died" in err
    assert "airlean: run not trustworthy: program crashed" in err


# ------------------------------------------- unknown names and crashed runners

def _usage(argv, capsys, *wanted):
    assert cli.main(argv) == USAGE
    err = capsys.readouterr().err
    assert err.startswith("airlean: error: unknown ") and all(w in err for w in wanted), err


def _record_crashes(monkeypatch):
    import airlean.record.recorder as R
    monkeypatch.setattr(R, "record", _raise(RuntimeError("recorder died")))


@pytest.fixture
def out_dirs(monkeypatch, tmp_path):
    """recordings()/results() of the tools under tmp_path."""
    from airlean.fuzz import sanitize
    from airlean.tools import regress, suite
    for mod in (regress, suite, sanitize):
        for name in ("recordings", "results"):
            monkeypatch.setattr(mod, name, lambda *p, _n=name: tmp_path.joinpath(_n, *p))
    monkeypatch.setattr(regress, "find_recording", lambda *p: tmp_path.joinpath("none", *p))
    return tmp_path


def test_regress_unknown_workload(capsys):
    _usage(["dev", "regress", "--lib", "mlx", "--only", "layer_norm_shrt_rows"], capsys,
           "layer_norm_shrt_rows", "layer_norm_short_rows")


def test_regress_record_crash_is_a_tool_failure(monkeypatch, out_dirs):
    _record_crashes(monkeypatch)
    argv = ["dev", "regress", "--lib", "mlx", "--only", "layer_norm_short_rows", "--no-controls"]
    assert cli.main(argv) == TOOL


@pytest.mark.parametrize("oracle,valid", [("diff", "softmax"), ("metamorphic", "softmax"),
                                          ("large-stride", "matmul_gemv_a")])
def test_fuzz_unknown_op(capsys, oracle, valid):
    # long lists name only the closest valid names, and how many there are
    _usage(["dev", "fuzz", "--lib", "mlx", "--oracle", oracle, "--ops", f"{valid},sofmax"], capsys,
           "sofmax", "valid names")


def test_long_name_lists_suggest_close_matches():
    from airlean.errors import UsageError, check_names
    valid = [f"op{i}" for i in range(40)] + ["softmax"]
    with pytest.raises(UsageError, match=r"did you mean: softmax\? \(41 valid names\)"):
        check_names("op", ["sofmax"], valid)


@pytest.mark.parametrize("rc,code", [(0, OK), (1, TOOL)])
def test_fuzz_worker_that_dies_before_a_case_is_a_tool_failure(monkeypatch, tmp_path, rc, code):
    from airlean.fuzz import driver
    monkeypatch.setattr(driver, "_run_worker", lambda *a, **k: (rc, 0.0))
    assert cli.main(["dev", "fuzz", "--lib", "mlx", "--ops", "softmax", "--out", str(tmp_path)]) == code


def test_fuzz_large_stride_probe_error_is_a_tool_failure(monkeypatch, tmp_path, capsys):
    from airlean.fuzz import large_stride
    monkeypatch.setattr(large_stride, "run_family", lambda *a, **k: [
        {"probe": "p", "op": "o", "tier": "error", "reason": "process rc=-9"}])
    argv = ["dev", "fuzz", "--lib", "mlx", "--oracle", "large-stride", "--out", str(tmp_path)]
    assert cli.main(argv) == TOOL
    assert "large-stride probe p did not run: process rc=-9" in capsys.readouterr().err


def test_fuzzsan_unknown_op(capsys):
    _usage(["dev", "fuzzsan", "--lib", "mlx", "--ops", "sofmax"], capsys, "sofmax", "softmax")


def test_fuzzsan_crashes_are_tool_failures(monkeypatch, out_dirs):
    from airlean.fuzz import sanitize
    argv = ["dev", "fuzzsan", "--lib", "mlx", "--ops", "softmax"]
    monkeypatch.setattr(sanitize.subprocess, "run", lambda *a, **k: types.SimpleNamespace(
        returncode=1, stdout="", stderr="No module named 'mlx'"))
    assert cli.main(argv) == TOOL                 # the library does not import
    monkeypatch.setattr(sanitize.subprocess, "run", lambda *a, **k: types.SimpleNamespace(
        returncode=0, stdout="0.32.4\n", stderr=""))
    _record_crashes(monkeypatch)
    assert cli.main(argv) == TOOL                 # an op could not be recorded


def test_suite_record_unknown_test_and_crash(monkeypatch, out_dirs, capsys):
    (out_dirs / "test_fft.py").write_text("")
    argv = ["dev", "suite", "record", "mlx", "--tests-dir", str(out_dirs)]
    _usage(argv + ["test_fft", "test_fftt"], capsys, "test_fftt", "test_fft")
    _record_crashes(monkeypatch)
    assert cli.main(argv + ["test_fft.py"]) == TOOL


@pytest.mark.parametrize("result,code", [
    (_raise(RuntimeError("worker crashed")), TOOL),
    (lambda ds, **kw: analyze.Analysis(status=_status(tool=["worker pool died"])), TOOL),
    (lambda ds, **kw: analyze.Analysis(), OK),
])
def test_suite_analyze_crash_is_a_tool_failure(monkeypatch, out_dirs, result, code):
    rec = out_dirs / "r.jsonl"
    rec.write_text("")
    monkeypatch.setattr(analyze, "analyze_dispatches", result)
    assert cli.main(["dev", "suite", "analyze", str(rec), "--no-hazard"]) == code


def test_analyze_refuses_a_bad_suppression_file_before_analysing(monkeypatch, tmp_path, capsys):
    rec = tmp_path / "r.jsonl"
    rec.write_text("")
    monkeypatch.setattr(analyze, "analyze_dispatches", _raise(AssertionError("analysed")))
    assert cli.main(["analyze", str(rec), "--suppress", str(tmp_path / "none.toml")]) == USAGE
    assert "--suppress" in capsys.readouterr().err
