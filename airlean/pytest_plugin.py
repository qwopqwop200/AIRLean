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
recording that is replaced before every test, so it does not grow.

pytest-xdist (`-n`) is supported with `--airlean` (or under `airlean env`): the controller
restarts once under the recorder with a shared blob store so every worker inherits
`DYLD_INSERT_LIBRARIES`, isolates each worker (`gw0`, `gw1`, ...) into its own recording
subfolder so workers never collide on files, and aggregates per-worker summaries and
wall-clock overhead (`test_s`, `analyse_s`) in the controller's terminal summary.
"""
from __future__ import annotations

import json
import os
import shutil
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Optional

import pytest

from . import client

REEXEC = "AIRLEAN_PYTEST_REEXEC"     # the session folder, in the environment of the restarted pytest
XDIST_DIR = "AIRLEAN_PYTEST_XDIST_DIR"  # shared session folder inherited by pytest-xdist workers
TIERS = ("confirmed", "definite", "suspect")


def _worker_id(config=None) -> Optional[str]:
    """Return the pytest-xdist worker id (`gw0`, `gw1`, ...) or None on the controller/serial run."""
    wi = getattr(config, "workerinput", None) if config is not None else None
    if isinstance(wi, dict) and wi.get("workerid"):
        return str(wi["workerid"])
    env_w = os.environ.get("PYTEST_XDIST_WORKER")
    return env_w if env_w else None


def _is_xdist_controller(config) -> bool:
    return _worker_id(config) is None and bool(getattr(config.option, "numprocesses", None))


@dataclass
class _State:
    folder: Optional[Path]      # per-test recordings (worker subfolder under xdist); made when needed
    main: str                   # the recording GPU work outside checked tests goes to
    owned: bool                 # the plugin restarted pytest: main is its idle recording
    fail_on: frozenset
    keep: bool
    worker_id: Optional[str] = None
    session_dir: Optional[Path] = None   # shared xdist session root (cleaned by controller only)
    n: int = 0
    results: list = field(default_factory=list)     # (nodeid, Analysis or None, error text)
    timings: list = field(default_factory=list)     # (nodeid, test_s, analyse_s)
    start_s: float = field(default_factory=time.perf_counter)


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
    if _worker_id(config) is not None:
        raise pytest.UsageError(
            "airlean: with pytest-xdist (-n), pass --airlean (or start pytest under `airlean env`) "
            "so worker processes inherit the recorder")
    from .api import new_folder
    from .record.recorder import RecorderError, check_interposable, recorder_env
    try:
        check_interposable(sys.executable)
    except RecorderError as e:
        raise pytest.UsageError(f"airlean: {e}") from None
    folder = new_folder("pytest")
    xdist_ctrl = _is_xdist_controller(config)
    env = recorder_env(
        folder / "idle.jsonl",
        dict(os.environ),
        shared_blobs=(folder / "shared.blobs") if xdist_ctrl else None,
    )
    env[REEXEC] = str(folder)
    if xdist_ctrl:
        env[XDIST_DIR] = str(folder)
    capman = config.pluginmanager.getplugin("capturemanager")
    if capman is not None:
        capman.stop_global_capturing()      # give the new image the real stdout / stderr
    print("airlean: starting pytest again under AIRLean's recorder", file=sys.stderr, flush=True)
    sys.stdout.flush()
    os.chdir(config.invocation_params.dir)
    os.execve(sys.executable, [sys.executable, "-m", "pytest", *config.invocation_params.args], env)


def _start(config, tiers) -> None:
    wid = _worker_id(config)
    xdir = os.environ.get(XDIST_DIR)
    if wid is not None:
        # xdist worker: isolate all recordings and idle/scratch files in a worker subfolder.
        from . import api
        sess = Path(xdir) if xdir else api.new_folder("pytest")
        wfolder = sess / wid
        wfolder.mkdir(mode=0o700, parents=True, exist_ok=True)
        wmain = str(wfolder / "idle.jsonl")
        api.move(wmain)
        config.stash[STATE] = _State(
            wfolder, wmain, owned=True, fail_on=tiers,
            keep=config.getoption("airlean_keep"),
            worker_id=wid, session_dir=sess,
        )
        return
    folder = os.environ.pop(REEXEC, None)      # not for pytest runs the tests start
    sess = Path(xdir) if xdir else (Path(folder) if folder else None)
    if _is_xdist_controller(config) and sess is None:
        from . import api
        sess = api.new_folder("pytest")
        os.environ[XDIST_DIR] = str(sess)
    config.stash[STATE] = _State(
        Path(folder) if folder else None,
        os.environ["MTLREC_OUT"],
        bool(folder),
        tiers,
        config.getoption("airlean_keep"),
        worker_id=None,
        session_dir=sess if _is_xdist_controller(config) else None,
    )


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
    prefix = f"{st.worker_id}-" if st.worker_id else ""
    rec = st.folder / f"{prefix}test-{st.n}.jsonl"
    t_begin = time.perf_counter()
    api.begin(rec)
    t_call0 = time.perf_counter()
    try:
        result = yield
    except BaseException:
        t_call1 = time.perf_counter()
        _finish(item, st, rec, failed=True, test_s=t_call1 - t_call0, begin_s=t_call0 - t_begin)
        raise
    t_call1 = time.perf_counter()
    _finish(item, st, rec, failed=False, test_s=t_call1 - t_call0, begin_s=t_call0 - t_begin)
    return result


def _record_worker_summary(st: _State, nodeid: str, res, err: str, test_s: float, analyse_s: float) -> None:
    """Append a compact per-test summary row to this xdist worker's summary file."""
    if not st.worker_id or st.session_dir is None:
        return
    row = {
        "worker": st.worker_id,
        "nodeid": nodeid,
        "error": err,
        "test_s": round(test_s, 6),
        "analyse_s": round(analyse_s, 6),
    }
    if res is not None:
        row.update(
            confirmed=sum(f.tier == "confirmed" for f in res.findings),
            definite=sum(f.tier == "definite" for f in res.findings),
            suspect=sum(f.tier == "suspect" for f in res.findings),
            launches=int(res.coverage.launches),
            full=int(res.coverage.full),
            notes=list(res.status.notes()),
        )
    summary_file = st.session_dir / f"summary-{st.worker_id}.jsonl"
    with summary_file.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(row, separators=(",", ":")) + "\n")


def _load_worker_summaries(session_dir: Optional[Path]) -> list[dict]:
    if session_dir is None or not session_dir.is_dir():
        return []
    rows: list[dict] = []
    for p in sorted(session_dir.glob("summary-*.jsonl")):
        try:
            for line in p.read_text(encoding="utf-8", errors="replace").splitlines():
                s = line.strip()
                if s:
                    rows.append(json.loads(s))
        except (OSError, ValueError):
            continue
    return rows


def _finish(item, st: _State, rec: Path, failed: bool, *, test_s: float = 0.0, begin_s: float = 0.0) -> None:
    """Analyse the test's recording; fail the test on findings at the fail-on tiers."""
    from . import api
    from .errors import ToolError
    t_an0 = time.perf_counter()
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
    analyse_s = begin_s + (time.perf_counter() - t_an0)
    st.results.append((item.nodeid, res, err))
    st.timings.append((item.nodeid, test_s, analyse_s))
    _record_worker_summary(st, item.nodeid, res, err, test_s, analyse_s)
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
    if st is None:
        return
    if st.worker_id is not None:
        return  # xdist workers write summary-<wid>.jsonl; controller prints the aggregated section
    worker_rows = _load_worker_summaries(st.session_dir) if not st.results else []
    if not st.results and not worker_rows:
        return
    tr = terminalreporter
    tr.section("AIRLean")
    if worker_rows:
        for row in worker_rows:
            nodeid = row.get("nodeid", "<test>")
            if row.get("error"):
                tr.write_line(f"{nodeid}: {row['error']}")
                continue
            c_n = int(row.get("confirmed", 0))
            d_n = int(row.get("definite", 0))
            s_n = int(row.get("suspect", 0))
            launches = int(row.get("launches", 0))
            full = int(row.get("full", 0))
            notes = row.get("notes") or []
            if c_n or d_n or s_n or notes or full < launches:
                tr.write_line(f"{nodeid}: {c_n} confirmed, {d_n} definite, "
                              f"{s_n} suspect; {full} of {launches} launches fully analysed"
                              + "".join(f"; {r}" for r in notes))
        total_test = sum(float(r.get("test_s", 0.0)) for r in worker_rows)
        total_an = sum(float(r.get("analyse_s", 0.0)) for r in worker_rows)
        workers = sorted({str(r.get("worker", "")) for r in worker_rows if r.get("worker")})
        loc = st.session_dir or st.folder
        tr.write_line(f"{len(worker_rows)} test(s) checked across {len(workers)} xdist worker(s); recordings "
                      + (f"kept in {loc}" if st.keep else "deleted"))
        tr.write_line(f"overhead: {total_test:.2f}s test, {total_an:.2f}s analysis")
        return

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
    total_test = sum(ts for _, ts, _ in st.timings)
    total_an = sum(ans for _, _, ans in st.timings)
    tr.write_line(f"{len(st.results)} test(s) checked; recordings "
                  + (f"kept in {st.folder}" if st.keep else "deleted"))
    tr.write_line(f"overhead: {total_test:.2f}s test, {total_an:.2f}s analysis")


def pytest_unconfigure(config):
    st = config.stash.get(STATE, None)
    if st is None:
        return
    if st.worker_id is not None:
        # Worker cleans only its own subfolder; controller removes the session root after summary.
        if st.folder is not None and not st.keep:
            shutil.rmtree(st.folder, ignore_errors=True)
        return
    os.environ.pop(XDIST_DIR, None)
    if not st.keep:
        if st.session_dir is not None:
            shutil.rmtree(st.session_dir, ignore_errors=True)
        if st.folder is not None:
            shutil.rmtree(st.folder, ignore_errors=True)
