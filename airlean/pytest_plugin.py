"""Thin pytest plugin (`pytest --airlean`) delegating analysis and report formatting to Lean `airlean-bin`."""
from __future__ import annotations

import json
import os
import platform
import shutil
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path

import pytest

from airlean import client
from airlean import lean as leanexe

REEXEC = "AIRLEAN_PYTEST_REEXEC"
XDIST_DIR = "AIRLEAN_PYTEST_XDIST_DIR"
TIERS = ("confirmed", "definite", "suspect")


def _worker_id(config=None) -> str | None:
    wi = getattr(config, "workerinput", None) if config is not None else None
    if isinstance(wi, dict) and wi.get("workerid"):
        return str(wi["workerid"])
    return os.environ.get("PYTEST_XDIST_WORKER") or None


def _is_xdist_controller(config) -> bool:
    return _worker_id(config) is None and bool(getattr(config.option, "numprocesses", None))


@dataclass
class _State:
    folder: Path | None
    main: str
    owned: bool
    fail_on: frozenset[str]
    keep: bool
    worker_id: str | None = None
    session_dir: Path | None = None
    json_out: str | None = None
    sarif_out: str | None = None
    html_out: str | None = None
    no_gpu: bool = False
    no_hazard: bool = False
    quick: bool = False
    suppress_file: str | None = None
    n: int = 0
    results: list = field(default_factory=list)
    timings: list = field(default_factory=list)


STATE = pytest.StashKey[_State]()


def pytest_addoption(parser) -> None:
    g = parser.getgroup("airlean", "AIRLean: check the GPU work of tests")
    g.addoption("--airlean", action="store_true", help="check the GPU work of every test")
    g.addoption("--airlean-fail-on", default="confirmed,definite", metavar="TIERS", help="failing finding tiers")
    g.addoption("--airlean-keep", action="store_true", help="keep per-test recordings")
    g.addoption("--airlean-json", default=None, metavar="FILE", help="write aggregated findings JSON")
    g.addoption("--airlean-sarif", default=None, metavar="FILE", help="write aggregated SARIF 2.1.0 report")
    g.addoption("--airlean-html", default=None, metavar="FILE", help="write aggregated standalone HTML report")
    g.addoption("--airlean-no-gpu", action="store_true", help="disable Stage A GPU replay")
    g.addoption("--airlean-no-hazard", action="store_true", help="disable inter-dispatch hazard analysis")
    g.addoption("--airlean-quick", action="store_true", help="use quick/sampled mode")
    g.addoption("--airlean-suppress", default=None, metavar="FILE", help="suppression TOML file")


def _runs_tests(config) -> bool:
    return not (config.option.collectonly or config.option.help)


def _checked(item) -> bool:
    return bool(item.config.getoption("airlean") or item.get_closest_marker("airlean") is not None)


def _restart(config) -> None:
    if os.environ.get(REEXEC):
        raise pytest.UsageError("airlean: recorder did not load into restarted pytest (SIP/hardened Python?)")
    if _worker_id(config) is not None:
        raise pytest.UsageError("airlean: pass --airlean (or start under `airlean env`) when using pytest-xdist")
    from airlean.analyze import new_folder
    from airlean.recorder import RecorderError, check_interposable, recorder_env
    try:
        check_interposable(sys.executable)
    except RecorderError as exc:
        raise pytest.UsageError(f"airlean: {exc}") from None
    folder = new_folder("pytest")
    xdist_ctrl = _is_xdist_controller(config)
    env = recorder_env(folder / "idle.jsonl", dict(os.environ),
                       shared_blobs=(folder / "shared.blobs") if xdist_ctrl else None)
    env[REEXEC] = str(folder)
    if xdist_ctrl:
        env[XDIST_DIR] = str(folder)
    if (cap := config.pluginmanager.getplugin("capturemanager")) is not None:
        cap.stop_global_capturing()
    os.chdir(config.invocation_params.dir)
    os.execve(sys.executable, [sys.executable, "-m", "pytest", *config.invocation_params.args], env)


def pytest_configure(config) -> None:
    config.addinivalue_line("markers", "airlean: check this test's GPU work with AIRLean")
    tiers = frozenset(t.strip().lower() for t in config.getoption("airlean_fail_on").split(","))
    if bad := tiers - set(TIERS):
        raise pytest.UsageError(f"--airlean-fail-on: unknown tier(s) {', '.join(sorted(bad))}")
    if (sup := config.getoption("airlean_suppress")) and not Path(sup).is_file():
        raise pytest.UsageError(f"--airlean-suppress: file not found: {sup}")
    if config.getoption("airlean") and not client.running() and _runs_tests(config):
        _restart(config)
    if client.running():
        wid = _worker_id(config)
        xdir = os.environ.get(XDIST_DIR)
        reexec = os.environ.pop(REEXEC, None)
        folder = Path(xdir).resolve() / wid if (wid and xdir) else (Path(reexec).resolve() if reexec else None)
        if wid and folder is not None:
            from airlean import analyze
            folder.mkdir(mode=0o700, parents=True, exist_ok=True)
            main_rec = str(folder / "idle.jsonl")
            analyze.move(main_rec)
        else:
            main_rec = str(Path(os.environ["MTLREC_OUT"]).expanduser().resolve())
        config.stash[STATE] = _State(
            folder=folder, main=main_rec, owned=bool(reexec or wid), fail_on=tiers,
            keep=bool(config.getoption("airlean_keep")), worker_id=wid,
            session_dir=(Path(xdir).resolve() if xdir else (folder if _is_xdist_controller(config) else None)),
            json_out=config.getoption("airlean_json"), sarif_out=config.getoption("airlean_sarif"),
            html_out=config.getoption("airlean_html"), no_gpu=bool(config.getoption("airlean_no_gpu")),
            no_hazard=bool(config.getoption("airlean_no_hazard")), quick=bool(config.getoption("airlean_quick")),
            suppress_file=config.getoption("airlean_suppress"),
        )


def pytest_collection_finish(session) -> None:
    if not client.running() and _runs_tests(session.config) and any(_checked(i) for i in session.items):
        _restart(session.config)


def _remove(rec: Path) -> None:
    for p in rec.parent.glob(rec.name + "*"):
        p.unlink(missing_ok=True)


def _finding_row(f) -> dict:
    return {
        "tier": f.tier,
        "kind": f.kind,
        "kernel": f.kernel,
        "message": f.message,
        "line": int(f.line or 0),
        "src": f.src or "",
        "details": f.details or {},
    }


def _persist_worker_result(st: _State, nodeid: str, analysis, err: str) -> None:
    if st.worker_id is None or st.session_dir is None:
        return
    try:
        st.session_dir.mkdir(mode=0o700, parents=True, exist_ok=True)
        out = st.session_dir / f"worker-{st.worker_id}.results.jsonl"
        row = {
            "nodeid": nodeid,
            "launches": analysis.coverage.launches if analysis is not None else 0,
            "findings": [_finding_row(f) for f in (analysis.findings if analysis is not None else [])],
            "err": err,
        }
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(row, separators=(",", ":")) + "\n")
    except OSError:
        pass


@pytest.hookimpl(wrapper=True)
def pytest_runtest_call(item):
    st = item.config.stash.get(STATE, None)
    if st is None or not _checked(item):
        return (yield)
    from airlean import analyze
    from airlean.analyze import Options
    from airlean.errors import ToolError
    st.folder = st.folder or analyze.new_folder("pytest")
    st.n += 1
    rec = st.folder / f"{st.worker_id + '-' if st.worker_id else ''}test-{st.n}.jsonl"
    scratch = st.folder / "scratch.jsonl"
    t0 = time.perf_counter()
    analyze.begin(rec)
    failed = False
    try:
        res_val = yield
    except BaseException:
        failed = True
        raise
    finally:
        t1 = time.perf_counter()
        analysis, err = None, ""
        try:
            analyze.end(scratch)
            opts = Options(
                workers=1,
                gpu=not st.no_gpu,
                hazard=not st.no_hazard,
                sem_time_limit=10 if st.quick else 60,
                max_per_kernel=2 if st.quick else 0,
                suppress=st.suppress_file,
            )
            analysis = analyze.analyse(rec, options=opts)
            if analysis is not None:
                for f in analysis.findings:
                    f.details = {**(f.details or {}), "test_nodeid": item.nodeid}
        except Exception as exc:  # noqa: BLE001
            err = f"AIRLean analysis failed: {exc if isinstance(exc, ToolError) else f'{type(exc).__name__}: {exc}'}"
        finally:
            try:
                analyze.move(st.main)
            finally:
                _remove(scratch)
                if not st.keep:
                    _remove(rec)
        t2 = time.perf_counter()
        st.results.append((item.nodeid, analysis, err))
        st.timings.append((item.nodeid, t1 - t0, t2 - t1))
        _persist_worker_result(st, item.nodeid, analysis, err)
        failing = (
            [f for f in analysis.findings if f.tier in st.fail_on and not (f.details or {}).get("suppressed")]
            if analysis is not None else []
        )
        tool_fails = list(analysis.status.tool_failures) if analysis is not None else []
        bad = bool(err or failing or tool_fails)
        if bad and not failed:
            lines: list[str] = []
            if err:
                lines.append(err)
            lines.extend(f"[{f.tier.upper()}] {f.kind} in {f.kernel}: {f.message}" for f in failing)
            lines.extend(f"tool failure: {r}" for r in tool_fails)
            pytest.fail("\n".join(lines), pytrace=False)
    return res_val


def pytest_terminal_summary(terminalreporter, config) -> None:
    st = config.stash.get(STATE, None)
    if st is None or st.worker_id is not None:
        return
    findings = [_finding_row(f) for _, res, _ in st.results if res is not None for f in res.findings]
    total_tests = len(st.results)
    total_launches = sum(r.coverage.launches for _, r, _ in st.results if r)
    if st.session_dir is not None and st.session_dir.is_dir():
        for wf in sorted(st.session_dir.glob("worker-*.results.jsonl")):
            try:
                for line in wf.read_text(encoding="utf-8").splitlines():
                    if not line.strip():
                        continue
                    row = json.loads(line)
                    if not isinstance(row, dict):
                        continue
                    total_tests += 1
                    total_launches += int(row.get("launches", 0) or 0)
                    for item in row.get("findings") or []:
                        if isinstance(item, dict):
                            findings.append(item)
            except (OSError, ValueError):
                continue
    if total_tests == 0:
        return
    from airlean import __version__
    terminalreporter.section("AIRLean")
    doc = {
        "schema": "airlean-findings", "schema_version": "findings-v1", "airlean_version": __version__,
        "environment": {"os": platform.platform(), "python": platform.python_version()},
        "findings": findings,
        "coverage": {"launches": total_launches},
    }
    for attr, op in (("json_out", None), ("sarif_out", "render_sarif"), ("html_out", "render_html")):
        if target := getattr(st, attr):
            p = Path(target)
            p.parent.mkdir(parents=True, exist_ok=True)
            if op is None:
                p.write_text(json.dumps(doc, indent=1) + "\n", encoding="utf-8")
            else:
                ans = leanexe.ask_json("reportcmd", f"pytest:{op}", [{"op": op, "doc": doc}])[0]
                if not ans.get("ok", True):
                    raise RuntimeError(f"reportcmd {op} failed: {ans.get('error', 'unknown error')}")
                p.write_text(str(ans.get("output", ans.get("text", ""))), encoding="utf-8")
    terminalreporter.write_line(f"{total_tests} test(s) checked; {len(findings)} finding(s)")


def pytest_unconfigure(config) -> None:
    st = config.stash.get(STATE, None)
    if st is not None and not st.keep:
        if st.folder is not None:
            shutil.rmtree(st.folder, ignore_errors=True)
        if st.worker_id is None and st.session_dir is not None:
            shutil.rmtree(st.session_dir, ignore_errors=True)
