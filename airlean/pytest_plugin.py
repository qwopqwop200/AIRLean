"""pytest plugin: check the GPU work of tests with AIRLean (docs/api.md, "pytest plugin").

Registered as the `pytest11` entry point `airlean` (pyproject.toml); `-p no:airlean` turns it
off. `pytest --airlean` checks every test; without the option, the tests marked
`@pytest.mark.airlean` are checked. Nothing happens when no test is checked.

The recorder must be loaded when pytest starts (airlean/api.py). When it is not, the plugin
starts pytest again in the same process (os.execve) under the recorder, with the same
arguments: with --airlean before collection, for marked tests after it (the tests are then
collected twice). A pytest already started under the recorder (`airlean env`) is used as it is.

Each checked test's call phase (not its fixtures' setup and teardown) is recorded into a
recording of its own (api.begin / end), analysed in this process when the test ends
(api.analyse) and deleted (--airlean-keep keeps it). A finding at one of the --airlean-fail-on
tiers (default CONFIRMED and DEFINITE), or an analysis AIRLean could not finish (a tool
failure), fails the test, unless the test failed already; SUSPECT findings and incomplete
coverage are reported in the "AIRLean" section of the summary, and the
findings of a failed test in its report. GPU work outside checked tests goes to an idle
recording that is replaced before every test, so it does not grow. pytest-xdist is not
supported.
"""
from __future__ import annotations

import os
import shutil
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Optional

import pytest

from . import client

REEXEC = "AIRLEAN_PYTEST_REEXEC"     # the session folder, in the environment of the restarted pytest
TIERS = ("confirmed", "definite", "suspect")


@dataclass
class _State:
    folder: Optional[Path]      # per-test recordings (and the idle one, when owned); made when needed
    main: str                   # the recording GPU work outside checked tests goes to
    owned: bool                 # the plugin restarted pytest: main is its idle recording
    fail_on: frozenset
    keep: bool
    n: int = 0
    results: list = field(default_factory=list)     # (nodeid, Analysis or None, error text)


STATE = pytest.StashKey[_State]()


def pytest_addoption(parser):
    g = parser.getgroup("airlean", "AIRLean: check the GPU work of tests (docs/api.md)")
    g.addoption("--airlean", action="store_true",
                help="check the GPU work of every test (default: only tests marked airlean)")
    g.addoption("--airlean-fail-on", default="confirmed,definite", metavar="TIERS",
                help="finding tiers that fail a test, comma-separated (default: confirmed,definite)")
    g.addoption("--airlean-keep", action="store_true",
                help="keep the per-test recordings (deleted after their analysis by default)")


def pytest_configure(config):
    config.addinivalue_line("markers", "airlean: check this test's GPU work with AIRLean (docs/api.md)")
    tiers = frozenset(t.strip().lower() for t in config.getoption("airlean_fail_on").split(","))
    if tiers - set(TIERS):
        raise pytest.UsageError(f"--airlean-fail-on: unknown tier(s) {', '.join(sorted(tiers - set(TIERS)))} "
                                f"(tiers: {', '.join(TIERS)})")
    if config.getoption("airlean") and not client.running() and _runs_tests(config):
        _restart(config)
    if client.running():
        _start(config, tiers)


def pytest_collection_finish(session):
    if not client.running() and _runs_tests(session.config) and any(_checked(i) for i in session.items):
        _restart(session.config)


def _runs_tests(config) -> bool:
    return not (config.option.collectonly or config.option.help)


def _checked(item) -> bool:
    return item.config.getoption("airlean") or item.get_closest_marker("airlean") is not None


def _restart(config) -> None:
    """Start this pytest again under the recorder (os.execve; never returns)."""
    if os.environ.get(REEXEC):
        raise pytest.UsageError("airlean: the recorder did not load into the restarted pytest; "
                                "is this Python SIP-protected or hardened? (airlean doctor)")
    if hasattr(config, "workerinput") or getattr(config.option, "numprocesses", None):
        raise pytest.UsageError("airlean: pytest-xdist (-n) is not supported; run without -n")
    from .api import new_folder
    from .record.recorder import RecorderError, check_interposable, recorder_env
    try:
        check_interposable(sys.executable)
    except RecorderError as e:
        raise pytest.UsageError(f"airlean: {e}") from None
    folder = new_folder("pytest")
    env = recorder_env(folder / "idle.jsonl", dict(os.environ))
    env[REEXEC] = str(folder)
    capman = config.pluginmanager.getplugin("capturemanager")
    if capman is not None:
        capman.stop_global_capturing()      # give the new image the real stdout / stderr
    print("airlean: starting pytest again under AIRLean's recorder", file=sys.stderr, flush=True)
    sys.stdout.flush()
    os.chdir(config.invocation_params.dir)
    os.execve(sys.executable, [sys.executable, "-m", "pytest", *config.invocation_params.args], env)


def _start(config, tiers) -> None:
    folder = os.environ.pop(REEXEC, None)      # not for pytest runs the tests start
    config.stash[STATE] = _State(Path(folder) if folder else None, os.environ["MTLREC_OUT"], bool(folder),
                                 tiers, config.getoption("airlean_keep"))


def _remove(rec: Path) -> None:
    for p in rec.parent.glob(rec.name + "*"):   # the recording and its side files
        p.unlink(missing_ok=True)


@pytest.hookimpl(wrapper=True)
def pytest_runtest_call(item):
    st = item.config.stash.get(STATE, None)
    if st is None or not _checked(item):
        return (yield)
    from . import api
    if st.folder is None:
        st.folder = api.new_folder("pytest")
    st.n += 1
    rec = st.folder / f"test-{st.n}.jsonl"
    api.begin(rec)
    try:
        result = yield
    except BaseException:
        _finish(item, st, rec, failed=True)
        raise
    _finish(item, st, rec, failed=False)
    return result


def _finish(item, st: _State, rec: Path, failed: bool) -> None:
    """Analyse the test's recording; fail the test on findings at the fail-on tiers."""
    from . import api
    from .errors import ToolError
    scratch = st.folder / "scratch.jsonl"
    res, err = None, ""
    try:
        api.end(scratch)
        res = api.analyse(rec)
    except Exception as e:  # noqa: BLE001 - a crash of AIRLean is its failure (exit 4), not the test's error
        why = e if isinstance(e, ToolError) else f"{type(e).__name__}: {e}"
        err = f"AIRLean could not analyse this test's GPU work: {why}"
    finally:
        if st.owned:
            _remove(Path(st.main))      # the GPU work between checked tests is not kept
        api.move(st.main)
        _remove(scratch)
        if not st.keep:
            _remove(rec)
    st.results.append((item.nodeid, res, err))
    text = _text(res, err)
    # a finding at the fail-on tiers, or an analysis AIRLean could not finish (exit 4 on the
    # command line), fails the test
    bad = err or [f for f in res.findings if f.tier in st.fail_on] or res.status.tool_failures
    if bad and not failed:
        pytest.fail(text, pytrace=False)
    if text:
        item.add_report_section("call", "airlean", text)


def _text(res, err: str) -> str:
    if res is None:
        return err
    from .cli import format_group
    from .findings import group_findings
    c = res.coverage
    lines = [line for g in group_findings(res.findings) for line in format_group(g)]
    head = (f"AIRLean: {len(res.findings)} finding(s) in this test's GPU work; {c.full} of "
            f"{c.launches} launches fully analysed")
    notes = res.status.notes()
    return "\n".join([head, *lines, *notes]) if lines or notes else ""


def pytest_terminal_summary(terminalreporter, config):
    st = config.stash.get(STATE, None)
    if st is None or not st.results:
        return
    tr = terminalreporter
    tr.section("AIRLean")
    for nodeid, res, err in st.results:
        if res is None:
            tr.write_line(f"{nodeid}: {err}")
            continue
        n = {t: sum(f.tier == t for f in res.findings) for t in TIERS}
        c = res.coverage
        if res.findings or res.status.notes() or c.full < c.launches:
            tr.write_line(f"{nodeid}: {n['confirmed']} confirmed, {n['definite']} definite, "
                          f"{n['suspect']} suspect; {c.full} of {c.launches} launches fully analysed"
                          + "".join(f"; {r}" for r in res.status.notes()))
    tr.write_line(f"{len(st.results)} test(s) checked; recordings "
                  + (f"kept in {st.folder}" if st.keep else "deleted"))


def pytest_unconfigure(config):
    st = config.stash.get(STATE, None)
    if st is not None and st.folder is not None and not st.keep:
        shutil.rmtree(st.folder, ignore_errors=True)
