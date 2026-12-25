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

import pytest

from . import client

REEXEC = "AIRLEAN_PYTEST_REEXEC"     # the session folder, in the environment of the restarted pytest
XDIST_DIR = "AIRLEAN_PYTEST_XDIST_DIR"  # shared session folder inherited by pytest-xdist workers
TIERS = ("confirmed", "definite", "suspect")


def _worker_id(config=None) -> str | None:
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
    folder: Path | None      # per-test recordings (worker subfolder under xdist); made when needed
    main: str                   # the recording GPU work outside checked tests goes to
    owned: bool                 # the plugin restarted pytest: main is its idle recording
    fail_on: frozenset
    keep: bool
    worker_id: str | None = None
    session_dir: Path | None = None   # shared xdist session root (cleaned by controller only)
    json_out: str | None = None
    sarif_out: str | None = None
    html_out: str | None = None
    no_gpu: bool = False
    no_hazard: bool = False
    quick: bool = False
    suppress_file: str | None = None
    n: int = 0
    results: list = field(default_factory=list)     # (nodeid, Analysis or None, error text)
    timings: list = field(default_factory=list)     # (nodeid, test_s, analyse_s)
    suppress_warnings: list[str] = field(default_factory=list)  # deduplicated expired-rule warnings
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
    g.addoption("--airlean-json", default=None, metavar="FILE",
                help="write aggregated schema-v1 findings JSON with per-test nodeid attribution")
    g.addoption("--airlean-sarif", default=None, metavar="FILE",
                help="write aggregated SARIF 2.1.0 report across checked tests")
    g.addoption("--airlean-html", default=None, metavar="FILE",
                help="write aggregated standalone offline HTML report across checked tests")
    g.addoption("--airlean-no-gpu", action="store_true",
                help="disable Stage A GPU replay during per-test analysis")
    g.addoption("--airlean-no-hazard", action="store_true",
                help="disable inter-dispatch hazard analysis during per-test analysis")
    g.addoption("--airlean-quick", action="store_true",
                help="use quick/sampled mode for per-test analysis")
    g.addoption("--airlean-suppress", default=None, metavar="FILE",
                help="suppression TOML file applied to findings during per-test analysis")


def pytest_configure(config):
    config.addinivalue_line("markers", "airlean: check this test's GPU work with AIRLean (docs/api.md)")
    tiers = frozenset(t.strip().lower() for t in config.getoption("airlean_fail_on").split(","))
    if tiers - set(TIERS):
        raise pytest.UsageError(f"--airlean-fail-on: unknown tier(s) {', '.join(sorted(tiers - set(TIERS)))} "
                                f"(tiers: {', '.join(TIERS)})")
    suppress_file = config.getoption("airlean_suppress")
    if suppress_file:
        p = Path(suppress_file)
        if not p.is_file():
            raise pytest.UsageError(f"--airlean-suppress: file not found: {suppress_file}")
        from airlean.lean import exe as leanexe
        ans = leanexe.ask_json("enginecmd", "pytest:config_parse",
                               [{"op": "config_parse", "text": p.read_text(encoding="utf-8")}])[0]
        if not ans.get("ok"):
            raise pytest.UsageError(f"--airlean-suppress: {ans.get('error', 'invalid TOML')}")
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
    try:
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
    except RecorderError as e:
        shutil.rmtree(folder, ignore_errors=True)
        raise pytest.UsageError(f"airlean: {e}") from None
    except BaseException:
        shutil.rmtree(folder, ignore_errors=True)
        raise


def _state_opts(config) -> dict:
    return dict(
        json_out=config.getoption("airlean_json"),
        sarif_out=config.getoption("airlean_sarif"),
        html_out=config.getoption("airlean_html"),
        no_gpu=bool(config.getoption("airlean_no_gpu")),
        no_hazard=bool(config.getoption("airlean_no_hazard")),
        quick=bool(config.getoption("airlean_quick")),
        suppress_file=config.getoption("airlean_suppress"),
    )


def _start(config, tiers) -> None:
    wid = _worker_id(config)
    xdir = os.environ.get(XDIST_DIR)
    opts = _state_opts(config)
    if wid is not None:
        # xdist worker: isolate all recordings and idle/scratch files in a worker subfolder.
        from . import api
        sess = Path(xdir).expanduser().resolve() if xdir else api.new_folder("pytest")
        wfolder = sess / wid
        wfolder.mkdir(mode=0o700, parents=True, exist_ok=True)
        wmain = str(wfolder / "idle.jsonl")
        api.move(wmain)
        config.stash[STATE] = _State(
            wfolder, wmain, owned=True, fail_on=tiers,
            keep=config.getoption("airlean_keep"),
            worker_id=wid, session_dir=sess, **opts,
        )
        return
    folder = os.environ.pop(REEXEC, None)      # not for pytest runs the tests start
    folder_path = Path(folder).expanduser().resolve() if folder else None
    sess_opt: Path | None = Path(xdir).expanduser().resolve() if xdir else folder_path
    if _is_xdist_controller(config) and sess_opt is None:
        from . import api
        sess_opt = api.new_folder("pytest")
        os.environ[XDIST_DIR] = str(sess_opt)
    main_rec = str(Path(os.environ["MTLREC_OUT"]).expanduser().resolve())
    config.stash[STATE] = _State(
        folder_path,
        main_rec,
        bool(folder),
        tiers,
        config.getoption("airlean_keep"),
        worker_id=None,
        session_dir=sess_opt if _is_xdist_controller(config) else None,
        **opts,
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
    try:
        api.begin(rec)
    except BaseException:
        if os.environ.get("MTLREC_OUT") == str(rec):
            try:
                api.move(st.main)
            except Exception:  # noqa: BLE001 - best-effort restore; do not mask original begin() error
                pass
            if not st.keep and os.environ.get("MTLREC_OUT") == st.main:
                _remove(rec)
        raise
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


def _is_suppressed(item: dict) -> bool:
    det = item.get("details")
    return isinstance(det, dict) and bool(det.get("suppressed"))


def _serialize_finding(f, nodeid: str, group_id: int) -> dict:
    from airlean.lean import exe as leanexe
    det = {**(f.details or {}), "test_nodeid": nodeid}
    fp_ans = leanexe.ask_json("enginecmd", "pytest:fingerprint", [{
        "op": "fingerprint_finding",
        "finding": {"tier": f.tier, "kind": f.kind, "kernel": f.kernel,
                    "line": int(f.line or 0), "message": f.message},
    }])[0]
    return {
        "group": group_id,
        "fingerprint": str(fp_ans.get("fingerprint", "")),
        "kind": f.kind,
        "tier": f.tier,
        "kernel": f.kernel,
        "message": f.message,
        "line": int(f.line or 0),
        "src": f.src or "",
        "thread": ([list(f.thread[0]), list(f.thread[1])] if f.thread else None),
        "other_thread": ([list(f.other_thread[0]), list(f.other_thread[1])] if f.other_thread else None),
        "address": f.address,
        "dispatch_origin": f.dispatch_origin or nodeid,
        "details": det,
    }


def _record_worker_summary(
    st: _State,
    nodeid: str,
    res,
    err: str,
    test_s: float,
    analyse_s: float,
    suppress_warnings: list[str] | None = None,
) -> None:
    """Append a compact per-test summary row (including serialized findings) to this xdist worker's file."""
    if not st.worker_id or st.session_dir is None:
        return
    row = {
        "worker": st.worker_id,
        "nodeid": nodeid,
        "error": err,
        "test_s": round(test_s, 6),
        "analyse_s": round(analyse_s, 6),
        "findings": [],
    }
    if suppress_warnings:
        row["suppress_warnings"] = list(suppress_warnings)
    if res is not None:
        row.update(
            confirmed=sum(f.tier == "confirmed" for f in res.findings),
            definite=sum(f.tier == "definite" for f in res.findings),
            suspect=sum(f.tier == "suspect" for f in res.findings),
            launches=int(res.coverage.launches),
            full=int(res.coverage.full),
            not_analysed=dict(res.coverage.not_analysed),
            notes=list(res.status.notes()),
            tool_failures=list(res.status.tool_failures),
            findings=[_serialize_finding(f, nodeid, i + 1) for i, f in enumerate(res.findings)],
        )
    summary_file = st.session_dir / f"summary-{st.worker_id}.jsonl"
    with summary_file.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(row, separators=(",", ":")) + "\n")


def _build_session_doc(st: _State, worker_rows: list[dict]) -> dict:
    """Build a schema-v1 `airlean-findings` document aggregating all checked tests (serial or xdist)."""
    import platform

    from . import __version__
    all_findings: list[dict] = []
    notes: list[str] = []
    has_tool_failure = False
    launches = 0
    full = 0
    not_analysed_counts: dict[str, int] = {}
    tests_meta: list[dict] = []
    gid = 1

    if worker_rows:
        for row in worker_rows:
            nodeid = str(row.get("nodeid", "<test>"))
            if row.get("error"):
                has_tool_failure = True
                notes.append(f"{nodeid}: {row['error']}")
            if row.get("tool_failures"):
                has_tool_failure = True
            launches += int(row.get("launches", 0) or 0)
            full += int(row.get("full", 0) or 0)
            for k, v in (row.get("not_analysed") or {}).items():
                not_analysed_counts[k] = not_analysed_counts.get(k, 0) + int(v)
            for n in row.get("notes") or ():
                notes.append(f"{nodeid}: {n}")
            f_list = list(row.get("findings") or ())
            for item in f_list:
                item = dict(item)
                item["group"] = gid
                gid += 1
                all_findings.append(item)
            tests_meta.append({
                "nodeid": nodeid,
                "worker": row.get("worker"),
                "launches": int(row.get("launches", 0) or 0),
                "full": int(row.get("full", 0) or 0),
                "findings": len(f_list),
                "test_s": float(row.get("test_s", 0.0)),
                "analyse_s": float(row.get("analyse_s", 0.0)),
            })
    else:
        timings_by_node = {nid: (ts, ans) for nid, ts, ans in st.timings}
        for nodeid, res, err in st.results:
            ts, ans = timings_by_node.get(nodeid, (0.0, 0.0))
            if res is None:
                has_tool_failure = True
                notes.append(f"{nodeid}: {err}")
                tests_meta.append({"nodeid": nodeid, "launches": 0, "full": 0, "findings": 0,
                                   "test_s": round(ts, 6), "analyse_s": round(ans, 6)})
                continue
            if err:
                has_tool_failure = True
                notes.append(f"{nodeid}: {err}")
            if res.status.tool_failures:
                has_tool_failure = True
            launches += int(res.coverage.launches)
            full += int(res.coverage.full)
            for k, v in (res.coverage.not_analysed or {}).items():
                not_analysed_counts[k] = not_analysed_counts.get(k, 0) + int(v)
            for n in res.status.notes():
                notes.append(f"{nodeid}: {n}")
            for f in res.findings:
                all_findings.append(_serialize_finding(f, nodeid, gid))
                gid += 1
            tests_meta.append({
                "nodeid": nodeid,
                "launches": int(res.coverage.launches),
                "full": int(res.coverage.full),
                "findings": len(res.findings),
                "test_s": round(ts, 6),
                "analyse_s": round(ans, 6),
            })

    has_fail = any(f["tier"] in st.fail_on and not _is_suppressed(f) for f in all_findings)
    exit_code = 1 if has_fail else (4 if has_tool_failure else (3 if notes else 0))
    return {
        "schema": "airlean-findings",
        "schema_version": 1,
        "airlean_version": __version__,
        "environment": {"os": platform.platform(), "python": platform.python_version(), "machine": platform.machine()},
        "cwd": str(Path.cwd()),
        "exit_code": exit_code,
        "notes": notes,
        "stats": {"test_count": len(tests_meta)},
        "pytest_tests": tests_meta,
        "coverage": {
            "launches": launches,
            "full": full,
            "sampled": [],
            "time_limited": [],
            "generated_inputs": 0,
            "represented": 0,
            "not_analysed": not_analysed_counts,
            "inter_dispatch": "off" if st.no_hazard else "checked",
            "gpu_validation": "off" if st.no_gpu else "on",
            "recording": [],
            "recorder": [],
            "recorder_counts": {},
        },
        "findings": all_findings,
        "not_analysed": [],
    }


def _write_exports(st: _State, worker_rows: list[dict]) -> list[str]:
    """Write requested `--airlean-json`, `--airlean-sarif`, and `--airlean-html` files via Lean `reportcmd`."""
    if not (st.json_out or st.sarif_out or st.html_out):
        return []
    from airlean.lean import exe as leanexe
    doc = _build_session_doc(st, worker_rows)
    written: list[str] = []
    if st.json_out:
        p = Path(st.json_out)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(doc, indent=1) + "\n", encoding="utf-8")
        written.append(f"json: {p}")
    if st.sarif_out:
        p = Path(st.sarif_out)
        p.parent.mkdir(parents=True, exist_ok=True)
        ans = leanexe.ask_json("reportcmd", "pytest:sarif", [{"op": "render_sarif", "doc": doc}])[0]
        p.write_text(str(ans.get("text", "{}")) + "\n", encoding="utf-8")
        written.append(f"sarif: {p}")
    if st.html_out:
        p = Path(st.html_out)
        p.parent.mkdir(parents=True, exist_ok=True)
        ans = leanexe.ask_json("reportcmd", "pytest:html", [{"op": "render_html", "doc": doc}])[0]
        p.write_text(str(ans.get("text", "")), encoding="utf-8")
        written.append(f"html: {p}")
    return written


def _load_worker_summaries(session_dir: Path | None) -> list[dict]:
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
    from .analyze import Options
    from .errors import ToolError
    t_an0 = time.perf_counter()
    assert st.folder is not None
    scratch = st.folder / "scratch.jsonl"
    res, err = None, ""
    ended = False
    sup_expired: list[str] = []
    try:
        api.end(scratch)
        ended = True
        opts = Options(
            workers=1,
            gpu=not st.no_gpu,
            hazard=not st.no_hazard,
            threadgroups="auto",
            sem_time_limit=10 if st.quick else 60,
            max_per_kernel=2 if st.quick else 0,
            diffexec_sample=0 if st.quick else 4,
        )
        res = api.analyse(rec, options=opts)
        if res is not None:
            for f in res.findings:
                f.details = {**(f.details or {}), "test_nodeid": item.nodeid}
            if st.suppress_file:
                from airlean.lean import exe as leanexe
                cfg = leanexe.ask_json("enginecmd", "pytest:config_parse", [{
                    "op": "config_parse",
                    "text": Path(st.suppress_file).read_text(encoding="utf-8"),
                }])[0]
                sup_rules = cfg.get("suppressions") or []
                sup_ans = leanexe.ask_json("enginecmd", "pytest:suppress", [{
                    "op": "apply_suppressions",
                    "rules": sup_rules,
                    "findings": [{"tier": f.tier, "kind": f.kind, "kernel": f.kernel,
                                  "line": int(f.line or 0), "message": f.message} for f in res.findings],
                }])[0]
                for idx, sf in enumerate(sup_ans.get("findings") or []):
                    if idx < len(res.findings) and sf.get("suppressed"):
                        res.findings[idx].details = {**(res.findings[idx].details or {}), "suppressed": True}
                for w in sup_ans.get("warnings") or []:
                    if str(w).startswith("suppression rule expired"):
                        sup_expired.append(str(w))
                        if str(w) not in st.suppress_warnings:
                            st.suppress_warnings.append(str(w))
    except Exception as e:  # noqa: BLE001 - a crash of AIRLean is its failure (exit 4), not the test's error
        why = e if isinstance(e, ToolError) else f"{type(e).__name__}: {e}"
        err = f"AIRLean could not analyse this test's GPU work: {why}"
    finally:
        moved = False
        try:
            if st.owned and ended:
                _remove(Path(st.main))      # the GPU work between checked tests is not kept
            api.move(st.main)
            moved = True
        except Exception as e:  # noqa: BLE001 - do not mask test failure or drop summary/cleanup
            why = e if isinstance(e, ToolError) else f"{type(e).__name__}: {e}"
            move_err = f"AIRLean could not restore the main recording: {why}"
            err = f"{err}; {move_err}" if err else move_err
        cur_out = os.environ.get("MTLREC_OUT")
        if moved or cur_out != str(scratch):
            _remove(scratch)
        if not st.keep and (moved or cur_out != str(rec)):
            _remove(rec)
    analyse_s = begin_s + (time.perf_counter() - t_an0)
    st.results.append((item.nodeid, res, err))
    st.timings.append((item.nodeid, test_s, analyse_s))
    _record_worker_summary(st, item.nodeid, res, err, test_s, analyse_s, suppress_warnings=sup_expired)
    text = _text(res, err)
    # a finding at the fail-on tiers (unless suppressed), or an analysis AIRLean could not finish, fails the test
    bad = (
        err
        or (
            res is not None
            and (
                [f for f in res.findings if f.tier in st.fail_on and not _is_suppressed({"details": f.details})]
                or res.status.tool_failures
            )
        )
    )
    if bad and not failed:
        pytest.fail(text, pytrace=False)
    if text:
        item.add_report_section("call", "airlean", text)


def _text(res, err: str) -> str:
    if res is None:
        return err
    c = res.coverage
    lines = [f"  [{f.tier.upper()}] {f.kind} in {f.kernel}: {f.message}" for f in res.findings]
    head = (f"AIRLean: {len(res.findings)} finding(s) in this test's GPU work; {c.full} of "
            f"{c.launches} launches fully analysed")
    notes = list(res.status.notes())
    if err:
        notes.append(err)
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
        seen_sup: list[str] = []
        for row in worker_rows:
            for w in row.get("suppress_warnings") or ():
                if w not in seen_sup:
                    seen_sup.append(w)
        for w in seen_sup:
            tr.write_line(f"warning: {w}")
        total_test = sum(float(r.get("test_s", 0.0)) for r in worker_rows)
        total_an = sum(float(r.get("analyse_s", 0.0)) for r in worker_rows)
        workers = sorted({str(r.get("worker", "")) for r in worker_rows if r.get("worker")})
        loc = st.session_dir or st.folder
        tr.write_line(f"{len(worker_rows)} test(s) checked across {len(workers)} xdist worker(s); recordings "
                      + (f"kept in {loc}" if st.keep else "deleted"))
        tr.write_line(f"overhead: {total_test:.2f}s test, {total_an:.2f}s analysis")
        for exp in _write_exports(st, worker_rows):
            tr.write_line(f"report written ({exp})")
        return

    for nodeid, res, err in st.results:
        if res is None:
            tr.write_line(f"{nodeid}: {err}")
            continue
        n = {t: sum(f.tier == t for f in res.findings) for t in TIERS}
        c = res.coverage
        notes = list(res.status.notes())
        if err:
            notes.append(err)
        if res.findings or notes or c.full < c.launches:
            tr.write_line(f"{nodeid}: {n['confirmed']} confirmed, {n['definite']} definite, "
                          f"{n['suspect']} suspect; {c.full} of {c.launches} launches fully analysed"
                          + "".join(f"; {r}" for r in notes))
    for w in st.suppress_warnings:
        tr.write_line(f"warning: {w}")
    total_test = sum(ts for _, ts, _ in st.timings)
    total_an = sum(ans for _, _, ans in st.timings)
    tr.write_line(f"{len(st.results)} test(s) checked; recordings "
                  + (f"kept in {st.folder}" if st.keep else "deleted"))
    tr.write_line(f"overhead: {total_test:.2f}s test, {total_an:.2f}s analysis")
    for exp in _write_exports(st, []):
        tr.write_line(f"report written ({exp})")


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
