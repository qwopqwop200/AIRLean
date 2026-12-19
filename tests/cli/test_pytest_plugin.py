"""The pytest plugin (airlean/pytest_plugin.py, docs/api.md): which tests are
checked, when pytest is started again under the recorder, which findings fail a test and what
the summary says. The GPU test runs it on a tiny MLX test file."""
import importlib.metadata
import importlib.util
import textwrap

import pytest

from airlean import analyze, api, client, paths, pytest_plugin
from airlean.dispatch import DEFINITE, SUSPECT, Finding

pytest_plugins = ["pytester"]


@pytest.fixture(autouse=True)
def _clear_outer_xdist_env(monkeypatch):
    """When the outer test suite runs under pytest-xdist (-n), strip xdist worker env vars
    so nested pytester / subprocess pytest runs act as independent top-level sessions."""
    for k in ("PYTEST_XDIST_WORKER", "PYTEST_XDIST_WORKER_COUNT", "PYTEST_XDIST_TESTRUNUID"):
        monkeypatch.delenv(k, raising=False)


def _plugin() -> list:
    """-p for the plugin, unless the installed package registers it already (entry point)."""
    eps = importlib.metadata.entry_points(group="pytest11")
    return [] if any(e.value == "airlean.pytest_plugin" for e in eps) else ["-p", "airlean.pytest_plugin"]


TESTS = """
import pytest

@pytest.mark.airlean
def test_bug():
    pass

@pytest.mark.airlean
def test_suspect():
    pass

@pytest.mark.airlean
def test_fails_itself():
    assert False, "its own failure"

def test_unmarked():
    pass
"""


@pytest.fixture
def restarts(monkeypatch):
    calls = []

    def restart(config):
        calls.append(config)
        pytest.exit("restarted", returncode=0)
    monkeypatch.setattr(pytest_plugin, "_restart", restart)
    return calls


def test_inert_without_the_option_or_a_marker(pytester, restarts):
    pytester.makepyfile("def test_a():\n    pass\n")
    r = pytester.runpytest(*_plugin())
    r.assert_outcomes(passed=1)
    assert not restarts and "AIRLean" not in r.stdout.str()


def test_marked_tests_restart_pytest_after_collection(pytester, restarts):
    pytester.makepyfile(TESTS)
    pytester.runpytest(*_plugin())
    assert len(restarts) == 1


def test_option_restarts_pytest_before_collection(pytester, restarts):
    pytester.makepyfile("def test_a():\n    pass\n")
    r = pytester.runpytest(*_plugin(), "--airlean")
    assert len(restarts) == 1 and "collected" not in r.stdout.str()


def test_bad_fail_on_is_a_usage_error(pytester):
    r = pytester.runpytest(*_plugin(), "--airlean-fail-on", "definite,bogus")
    assert r.ret == pytest.ExitCode.USAGE_ERROR and "bogus" in r.stderr.str()


def test_findings_fail_the_test_and_suspects_are_summarised(pytester, monkeypatch, tmp_path):
    """In a recorded process (faked here): a DEFINITE fails its test; a SUSPECT does not, and is
    in the summary; a test that fails by itself keeps its own failure, with the findings in its
    report. Unmarked tests are not checked."""
    monkeypatch.setattr(client, "running", lambda: True)
    monkeypatch.setenv("MTLREC_OUT", str(tmp_path / "main.jsonl"))
    moves = []
    monkeypatch.setattr(api, "begin", lambda rec: moves.append(rec.name))
    monkeypatch.setattr(api, "end", lambda scratch: None)
    monkeypatch.setattr(api, "move", lambda path: None)
    tiers = iter([DEFINITE, SUSPECT, DEFINITE])

    def analyse(rec, options=None):
        res = analyze.Analysis()
        res.findings = [Finding("oob-read", next(tiers), "k", "read past the end")]
        res.coverage.launches = res.coverage.full = 1
        return res
    monkeypatch.setattr(api, "analyse", analyse)
    pytester.makepyfile(TESTS)
    r = pytester.runpytest(*_plugin())
    r.assert_outcomes(passed=2, failed=2)
    assert moves == ["test-1.jsonl", "test-2.jsonl", "test-3.jsonl"]
    out = r.stdout.str()
    r.stdout.fnmatch_lines(["*_ test_bug _*", "AIRLean: 1 finding(s) in this test's GPU work*",
                            "[[]DEFINITE] oob-read in k: read past the end [[]id *]"])
    assert "its own failure" in out and "Captured airlean call" in out
    assert "::test_suspect: 0 confirmed, 0 definite, 1 suspect; 1 of 1 launches fully analysed" in out
    assert "3 test(s) checked; recordings deleted" in out
    assert not list(paths.recordings("pytest").iterdir())     # the session folder is removed


def test_tool_failure_fails_the_test(pytester, monkeypatch, tmp_path):
    """An analysis that AIRLean could not finish (the command line's exit 4) is no pass: the
    test fails and the summary names why. An incomplete run (exit 3) is only summarised."""
    monkeypatch.setattr(client, "running", lambda: True)
    monkeypatch.setenv("MTLREC_OUT", str(tmp_path / "main.jsonl"))
    for name in ("begin", "end", "move"):
        monkeypatch.setattr(api, name, lambda path: None)
    notes = iter([("tool_failures", "the interpreter worker pool died twice"),
                  ("untrusted", "nothing was recorded")])

    def analyse(rec, options=None):
        res = analyze.Analysis()
        kind, why = next(notes)
        getattr(res.status, kind).append(why)
        return res
    monkeypatch.setattr(api, "analyse", analyse)
    pytester.makepyfile("import pytest\n\n@pytest.mark.airlean\ndef test_a():\n    pass\n\n"
                        "@pytest.mark.airlean\ndef test_b():\n    pass\n")
    r = pytester.runpytest(*_plugin())
    r.assert_outcomes(passed=1, failed=1)
    out = r.stdout.str()
    assert "::test_a: 0 confirmed, 0 definite, 0 suspect; 0 of 0 launches fully analysed; " \
           "tool failure: the interpreter worker pool died twice" in out
    assert "::test_b: 0 confirmed, 0 definite, 0 suspect; 0 of 0 launches fully analysed; " \
           "run not trustworthy: nothing was recorded" in out


def test_a_crash_of_the_analysis_does_not_hide_the_tests_own_failure(pytester, monkeypatch, tmp_path):
    monkeypatch.setattr(client, "running", lambda: True)
    monkeypatch.setenv("MTLREC_OUT", str(tmp_path / "main.jsonl"))
    for name in ("begin", "end", "move"):
        monkeypatch.setattr(api, name, lambda path: None)

    def analyse(rec, options=None):
        raise KeyError("x")
    monkeypatch.setattr(api, "analyse", analyse)
    pytester.makepyfile(TESTS)
    r = pytester.runpytest(*_plugin())
    r.assert_outcomes(passed=1, failed=3)
    out = r.stdout.str()
    assert "its own failure" in out and "could not analyse this test's GPU work: KeyError: 'x'" in out


MLX_TESTS = """
import mlx.core as mx
import pytest

SRC = '''
    uint i = thread_position_in_grid.x;
    out[i] = inp[i + 1] - inp[i];
'''
diff = mx.fast.metal_kernel(name="diff", input_names=["inp"], output_names=["out"], source=SRC)


def run(n):
    x = mx.arange(4096, dtype=mx.float32)
    (y,) = diff(inputs=[x], grid=(n, 1, 1), threadgroup=(256, 1, 1),
                output_shapes=[(4096,)], output_dtypes=[mx.float32])
    mx.eval(y)


@pytest.mark.airlean
def test_oob():
    run(4096)          # the last thread reads inp[4096]


@pytest.mark.airlean
def test_fixed():
    run(4095)


def test_unmarked():
    run(4096)          # not checked
"""


@pytest.mark.gpu
def test_plugin_on_mlx_tests(pytester, monkeypatch, tmp_path):
    # not imported here: pytester drops the modules a test imported, and importing MLX's
    # extension a second time in one process aborts it (a later test_api.py, say)
    if importlib.util.find_spec("mlx") is None:
        pytest.skip("needs MLX")
    monkeypatch.setenv("AIRLEAN_OUT", str(tmp_path / "out"))
    pytester.makepyfile(textwrap.dedent(MLX_TESTS))
    r = pytester.runpytest_subprocess(*_plugin(), "-p", "no:cacheprovider", timeout=300)
    r.assert_outcomes(passed=2, failed=1)
    out = r.stdout.str()
    r.stdout.fnmatch_lines(["*_ test_oob _*", "AIRLean: 2 finding(s) in this test's GPU work*"])
    assert "[CONFIRMED] oob-read" in out and "2 test(s) checked; recordings deleted" in out
    assert "overhead:" in out and "analysis" in out
    assert not list((tmp_path / "out" / "recordings" / "pytest").iterdir())


def test_xdist_worker_isolates_recordings_and_writes_summary(pytester, monkeypatch, tmp_path):
    """Under pytest-xdist, each worker isolates recordings in `<session>/<wid>/`, uses a
    worker-prefixed file name, writes `<session>/summary-<wid>.jsonl`, and leaves the
    session root for the controller to aggregate and clean up."""
    sess = tmp_path / "xdist_session"
    sess.mkdir()
    monkeypatch.setattr(client, "running", lambda: True)
    monkeypatch.setenv("MTLREC_OUT", str(sess / "idle.jsonl"))
    monkeypatch.setenv(pytest_plugin.XDIST_DIR, str(sess))
    monkeypatch.setenv("PYTEST_XDIST_WORKER", "gw1")
    recorded_paths = []
    moved_paths = []
    monkeypatch.setattr(api, "begin", lambda rec: recorded_paths.append(rec))
    monkeypatch.setattr(api, "end", lambda scratch: None)
    monkeypatch.setattr(api, "move", lambda path: moved_paths.append(str(path)))

    def analyse(rec, options=None):
        res = analyze.Analysis()
        res.findings = [Finding("oob-read", SUSPECT, "k", "xdist suspect")]
        res.coverage.launches = res.coverage.full = 1
        return res

    monkeypatch.setattr(api, "analyse", analyse)
    pytester.makepyfile("import pytest\n\n@pytest.mark.airlean\ndef test_w():\n    pass\n")
    r = pytester.runpytest(*_plugin())
    r.assert_outcomes(passed=1)
    assert len(recorded_paths) == 1
    assert recorded_paths[0].parent == sess / "gw1"
    assert recorded_paths[0].name == "gw1-test-1.jsonl"
    assert any(p.endswith("gw1/idle.jsonl") for p in moved_paths)
    # Worker wrote its summary row and left session root intact for controller aggregation.
    summary_file = sess / "summary-gw1.jsonl"
    assert summary_file.is_file()
    rows = pytest_plugin._load_worker_summaries(sess)
    assert len(rows) == 1 and rows[0]["worker"] == "gw1" and rows[0]["suspect"] == 1
    assert rows[0]["test_s"] >= 0.0 and rows[0]["analyse_s"] >= 0.0
    assert not (sess / "gw1").exists()


def test_xdist_worker_without_recorder_gives_actionable_usage_error(pytester, monkeypatch):
    monkeypatch.setattr(client, "running", lambda: False)
    monkeypatch.setenv("PYTEST_XDIST_WORKER", "gw0")
    pytester.makepyfile("import pytest\n\n@pytest.mark.airlean\ndef test_a():\n    pass\n")
    r = pytester.runpytest(*_plugin())
    assert r.ret == pytest.ExitCode.USAGE_ERROR
    assert "pytest-xdist" in r.stderr.str() and "--airlean" in r.stderr.str()


def test_xdist_controller_aggregates_worker_summaries_and_overhead(tmp_path):
    """Controller terminal summary aggregates rows across multiple xdist workers."""
    import json
    from types import SimpleNamespace

    sess = tmp_path / "sess"
    sess.mkdir()
    (sess / "summary-gw0.jsonl").write_text(json.dumps({
        "worker": "gw0", "nodeid": "test_a.py::test_1", "error": "",
        "confirmed": 0, "definite": 0, "suspect": 1, "launches": 2, "full": 2,
        "notes": [], "test_s": 0.12, "analyse_s": 0.35,
    }) + "\n")
    (sess / "summary-gw1.jsonl").write_text(json.dumps({
        "worker": "gw1", "nodeid": "test_b.py::test_2", "error": "",
        "confirmed": 0, "definite": 0, "suspect": 0, "launches": 1, "full": 1,
        "notes": [], "test_s": 0.08, "analyse_s": 0.25,
    }) + "\n")

    lines = []
    tr = SimpleNamespace(section=lambda title: lines.append(f"[{title}]"), write_line=lines.append)
    st = pytest_plugin._State(
        folder=sess, main=str(sess / "idle.jsonl"), owned=True,
        fail_on=frozenset({"confirmed", "definite"}), keep=False,
        worker_id=None, session_dir=sess,
    )
    cfg = SimpleNamespace(stash={pytest_plugin.STATE: st})
    pytest_plugin.pytest_terminal_summary(tr, cfg)
    out = "\n".join(lines)
    assert "test_a.py::test_1: 0 confirmed, 0 definite, 1 suspect; 2 of 2 launches fully analysed" in out
    assert "2 test(s) checked across 2 xdist worker(s); recordings deleted" in out
    assert "overhead: 0.20s test, 0.60s analysis" in out


def test_xdist_real_parallel_workers_e2e(pytester, tmp_path):
    """L6: real `pytest -n 2` E2E run of the airlean pytest plugin across 2 xdist workers."""
    sess = tmp_path / "real_xdist_session"
    sess.mkdir()
    pytester.makeconftest(
        """
from airlean import analyze, api, client, pytest_plugin
from airlean.dispatch import Finding, SUSPECT

client.running = lambda: True
api.begin = lambda rec: None
api.end = lambda scratch: None
api.move = lambda path: None

def _fake_analyse(rec, options=None):
    res = analyze.Analysis()
    res.findings = [Finding("oob-read", SUSPECT, "k", f"from {rec.name}")]
    res.coverage.launches = res.coverage.full = 1
    return res

api.analyse = _fake_analyse
"""
    )
    pytester.makepyfile(
        """
import pytest

@pytest.mark.airlean
def test_w1():
    pass

@pytest.mark.airlean
def test_w2():
    pass

@pytest.mark.airlean
def test_w3():
    pass

@pytest.mark.airlean
def test_w4():
    pass
"""
    )
    import os
    env = {k: v for k, v in os.environ.items()
           if k not in ("PYTEST_XDIST_WORKER", "PYTEST_XDIST_WORKER_COUNT", "PYTEST_XDIST_TESTRUNUID")}
    env.update({"MTLREC_OUT": str(sess / "idle.jsonl"), pytest_plugin.XDIST_DIR: str(sess)})
    import subprocess
    import sys
    r = subprocess.run(
        [sys.executable, "-m", "pytest", "-n", "2", "--dist", "load", *_plugin(), str(pytester.path)],
        capture_output=True, text=True, env=env, timeout=60,
    )
    assert r.returncode == 0, r.stdout + r.stderr
    assert "4 passed" in r.stdout, r.stdout
    assert "4 test(s) checked across" in r.stdout, r.stdout
