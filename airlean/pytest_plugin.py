"""Thin pytest plugin (`pytest --airlean`) delegating analysis and report rendering to Lean `airlean-bin`."""
from __future__ import annotations

import json
import os
import platform
import shutil
import sys
import tempfile
import time
from contextlib import suppress
from dataclasses import dataclass, field
from pathlib import Path

import pytest

from airlean import analyze, client
from airlean import lean as leanexe

REEXEC, XDIST_DIR, OWNED_ENV = "AIRLEAN_PYTEST_REEXEC", "AIRLEAN_PYTEST_XDIST_DIR", "AIRLEAN_PYTEST_OWNED"
TIERS = ("confirmed", "definite", "suspect")


def _worker_id(config=None) -> str | None:
    if config is None:
        return os.environ.get("PYTEST_XDIST_WORKER") or None
    wi = getattr(config, "workerinput", None)
    return str(wi["workerid"]) if isinstance(wi, dict) and wi.get("workerid") else None


def _is_xdist_controller(config) -> bool:
    o = config.option
    return _worker_id(config) is None and not getattr(o, "collectonly", False) and (
        bool(getattr(o, "numprocesses", None)) or (getattr(o, "dist", "no") != "no" and bool(getattr(o, "tx", None)))
    )


def _inv_dir(config) -> Path:
    inv = getattr(getattr(config, "invocation_params", None), "dir", None)
    return Path(inv) if inv is not None else Path.cwd()


def _resolve(config, raw: str | Path) -> Path:
    p = Path(raw).expanduser()
    return (p if p.is_absolute() else (_inv_dir(config) / p)).resolve()


def _new_pytest_folder(config) -> Path:
    if not (env_out := os.environ.get("AIRLEAN_OUT")):
        return analyze.new_folder("pytest")
    base = _resolve(config, env_out) / "recordings" / "pytest"
    base.mkdir(mode=0o700, parents=True, exist_ok=True)
    return Path(tempfile.mkdtemp(prefix=f"{os.getpid()}-", dir=base))


@dataclass
class _State:
    folder: Path | None
    main: str
    owned: bool
    fail_on: frozenset[str]
    keep: bool
    worker_id: str | None = None
    session_dir: Path | None = None
    owns_session_dir: bool = False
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
    for flag, kw in (
        ("--airlean", {"action": "store_true", "help": "check the GPU work of every test"}),
        ("--airlean-fail-on", {"default": "confirmed,definite", "metavar": "TIERS", "help": "failing finding tiers"}),
        ("--airlean-keep", {"action": "store_true", "help": "keep per-test recordings"}),
        ("--airlean-json", {"default": None, "metavar": "FILE", "help": "write aggregated findings JSON"}),
        ("--airlean-sarif", {"default": None, "metavar": "FILE", "help": "write aggregated SARIF 2.1.0 report"}),
        ("--airlean-html", {"default": None, "metavar": "FILE", "help": "write aggregated standalone HTML report"}),
        ("--airlean-no-gpu", {"action": "store_true", "help": "disable Stage A GPU replay"}),
        ("--airlean-no-hazard", {"action": "store_true", "help": "disable inter-dispatch hazard analysis"}),
        ("--airlean-quick", {"action": "store_true", "help": "use quick/sampled mode"}),
        ("--airlean-suppress", {"default": None, "metavar": "FILE", "help": "suppression TOML file"}),
    ):
        g.addoption(flag, **kw)


def _runs_tests(config) -> bool:
    return not (config.option.collectonly or config.option.help)


def _checked(item) -> bool:
    return bool(item.config.getoption("airlean") or item.get_closest_marker("airlean") is not None)


def _restart(config) -> None:
    if reexec := os.environ.pop(REEXEC, None):
        shutil.rmtree(reexec, ignore_errors=True)
        if os.environ.get(XDIST_DIR) == reexec:
            os.environ.pop(XDIST_DIR, None)
        os.environ.pop(OWNED_ENV, None)
        raise pytest.UsageError("airlean: recorder did not load into restarted pytest (SIP/hardened Python?)")
    if _worker_id(config) is not None:
        raise pytest.UsageError("airlean: pass --airlean (or start under `airlean env`) when using pytest-xdist")
    from airlean.recorder import RecorderError, check_interposable, ensure_built, recorder_env
    try:
        check_interposable(sys.executable)
        ensure_built()
    except RecorderError as exc:
        raise pytest.UsageError(f"airlean: {exc}") from None
    folder, xdist_ctrl = _new_pytest_folder(config), _is_xdist_controller(config)
    try:
        blobs = (folder / "shared.blobs") if xdist_ctrl else None
        env = recorder_env(folder / "idle.jsonl", dict(os.environ), shared_blobs=blobs)
        env[REEXEC] = str(folder)
        if xdist_ctrl:
            env[XDIST_DIR], env[OWNED_ENV] = str(folder), "1"
        else:
            env.pop(XDIST_DIR, None)
            env.pop(OWNED_ENV, None)
        if (cap := config.pluginmanager.getplugin("capturemanager")) is not None:
            cap.stop_global_capturing()
        os.chdir(config.invocation_params.dir)
        os.execve(sys.executable, [sys.executable, "-m", "pytest", *config.invocation_params.args], env)
    except BaseException as exc:
        shutil.rmtree(folder, ignore_errors=True)
        if isinstance(exc, (RecorderError, OSError)):
            msg = f"airlean: {exc}" if isinstance(exc, RecorderError) else f"airlean: failed to restart pytest: {exc}"
            raise pytest.UsageError(msg) from None
        raise


def pytest_configure(config) -> None:
    config.addinivalue_line("markers", "airlean: check this test's GPU work with AIRLean")
    tiers = frozenset(t.strip().lower() for t in config.getoption("airlean_fail_on").split(","))
    if bad := tiers - set(TIERS):
        raise pytest.UsageError(f"--airlean-fail-on: unknown tier(s) {', '.join(sorted(bad))}")
    sup: str | None = None
    if sup_raw := config.getoption("airlean_suppress"):
        if not (sup_p := _resolve(config, sup_raw)).is_file():
            raise pytest.UsageError(f"--airlean-suppress: file not found: {sup_raw}")
        sup = str(sup_p)
    if config.getoption("airlean") and not client.running() and _runs_tests(config):
        _restart(config)
    if not client.running():
        return
    wid, xdir, reexec = _worker_id(config), os.environ.get(XDIST_DIR), os.environ.pop(REEXEC, None)
    xdist_ctrl, owned_env = _is_xdist_controller(config), bool(os.environ.get(OWNED_ENV))
    if wid:
        os.environ.pop(XDIST_DIR, None)
        os.environ.pop(OWNED_ENV, None)
    owns_sdir = bool(xdist_ctrl and (not xdir or reexec))
    sdir: Path | None = (
        (Path(xdir or reexec).resolve() if (xdir or reexec) else _new_pytest_folder(config)) if xdist_ctrl
        else (Path(xdir).resolve() if wid and xdir else None)
    )
    if xdist_ctrl and not xdir and sdir is not None:
        os.environ[XDIST_DIR] = str(sdir)
    if xdist_ctrl and reexec:
        os.environ[OWNED_ENV] = "1"
    folder = (sdir / wid) if (wid and sdir is not None) else (Path(reexec).resolve() if reexec else None)
    isolate = bool(wid and folder is not None and (config.getoption("airlean") or owned_env))
    if isolate and folder is not None:
        folder.mkdir(mode=0o700, parents=True, exist_ok=True)
        analyze.move(main_rec := str(folder / "idle.jsonl"))
    elif raw_out := os.environ.get("MTLREC_OUT"):
        main_rec = str(_resolve(config, raw_out))
    else:
        raise pytest.UsageError("airlean: MTLREC_OUT is not set in os.environ")
    abs_opt = lambda name: str(_resolve(config, v)) if (v := config.getoption(name)) else None
    config.stash[STATE] = _State(
        folder=folder, main=main_rec, owned=bool(reexec or isolate), fail_on=tiers,
        keep=bool(config.getoption("airlean_keep")), worker_id=wid, session_dir=sdir, owns_session_dir=owns_sdir,
        json_out=abs_opt("airlean_json"), sarif_out=abs_opt("airlean_sarif"), html_out=abs_opt("airlean_html"),
        no_gpu=bool(config.getoption("airlean_no_gpu")), no_hazard=bool(config.getoption("airlean_no_hazard")),
        quick=bool(config.getoption("airlean_quick")), suppress_file=sup,
    )


def pytest_collection_finish(session) -> None:
    if not client.running() and _runs_tests(session.config) and any(_checked(i) for i in session.items):
        _restart(session.config)


def _remove(rec: Path) -> None:
    with suppress(OSError):
        for p in rec.parent.glob(rec.name + "*"):
            p.unlink(missing_ok=True)


def _is_suppressed(f) -> bool:
    d = f.details or {}
    return bool(d.get("suppressed")) or bool(d.get("suppressed_bool")) or bool(getattr(f, "suppressed", False))


def _thread_json(v):
    return [_thread_json(x) for x in v] if isinstance(v, tuple) else v


def _finding_row(f) -> dict:
    details = dict(f.details or {})
    sup = details.get("suppressed")
    if sup is True or ((details.get("suppressed_bool") or getattr(f, "suppressed", False)) and not sup):
        details["suppressed"] = "suppressed"
    elif not isinstance(sup, str) or not sup:
        details.pop("suppressed", None)
    raw_group = details.get("group")
    group = raw_group if isinstance(raw_group, int) and not isinstance(raw_group, bool) else 1
    row = {
        "group": group,
        "tier": f.tier, "kind": f.kind, "kernel": f.kernel, "message": f.message,
        "line": int(f.line or 0), "src": f.src or "", "details": details,
        **({"fingerprint": str(fp)} if (fp := details.get("fingerprint")) else {}),
    }
    if (th := getattr(f, "thread", None)) is not None:
        row["thread"] = _thread_json(th)
    if (oth := getattr(f, "other_thread", None)) is not None:
        row["other_thread"] = _thread_json(oth)
    return row


def _result_row(nodeid: str, a, err: str) -> dict:
    ut = list(a.status.untrusted) if a else []
    if a and a.status.interrupted:
        ut.append("interrupted before analysis finished")
    na = [{"kernel": str(k), "reason": str(r)} for k, r in (a.not_analysed if a else [])]
    return {
        "nodeid": nodeid, "err": err, "launches": a.coverage.launches if a else 0, "full": a.coverage.full if a else 0,
        "findings": [_finding_row(f) for f in (a.findings if a else [])],
        "not_analysed": na,
        "tool_failures": list(a.status.tool_failures) if a else [], "untrusted": ut,
    }


def _persist_worker_result(st: _State, nodeid: str, analysis, err: str) -> None:
    if st.worker_id is None or st.session_dir is None:
        return
    with suppress(OSError):
        st.session_dir.mkdir(mode=0o700, parents=True, exist_ok=True)
        with (st.session_dir / f"worker-{st.worker_id}.results.jsonl").open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(_result_row(nodeid, analysis, err), separators=(",", ":")) + "\n")


@pytest.hookimpl(wrapper=True)
def pytest_runtest_call(item):
    st = item.config.stash.get(STATE, None)
    if st is None or not _checked(item):
        return (yield)
    from airlean.errors import ToolError
    st.folder = st.folder or _new_pytest_folder(item.config)
    st.folder.mkdir(mode=0o700, parents=True, exist_ok=True)
    st.n += 1
    rec = (st.folder / f"{st.worker_id + '-' if st.worker_id else ''}test-{st.n}.jsonl").resolve()
    scratch, main_p = (st.folder / "scratch.jsonl").resolve(), Path(st.main).resolve()
    t0, active = time.perf_counter(), main_p
    try:
        analyze.move(rec)
        active = rec
    except BaseException:
        if analyze._inside(os.environ.get("MTLREC_OUT"), st.folder):
            with suppress(Exception):
                analyze.move(st.main)
                if not st.keep:
                    _remove(rec)
        raise
    failed = False
    try:
        res_val = yield
    except BaseException:
        failed = True
        raise
    finally:
        t1, analysis, err = time.perf_counter(), None, ""
        try:
            analyze.move(scratch)
            active = scratch
            opts = analyze.Options(
                workers=1, gpu=not st.no_gpu, hazard=not st.no_hazard,
                max_per_kernel=2 if st.quick else 0, suppress=st.suppress_file,
            )
            analysis = analyze.analyse(rec, options=opts)
            for f in analysis.findings:
                f.details = {**(f.details or {}), "test_nodeid": item.nodeid}
        except Exception as exc:  # noqa: BLE001
            err = f"AIRLean analysis failed: {exc if isinstance(exc, ToolError) else f'{type(exc).__name__}: {exc}'}"
        finally:
            try:
                if st.owned and active != main_p:
                    _remove(main_p)
                analyze.move(st.main)
                active = main_p
            except Exception as exc:  # noqa: BLE001
                err = err or f"AIRLean failed to restore recording: {exc}"
            finally:
                if active != scratch:
                    _remove(scratch)
                if not st.keep and active != rec:
                    _remove(rec)
        st.results.append((item.nodeid, analysis, err))
        st.timings.append((item.nodeid, t1 - t0, time.perf_counter() - t1))
        _persist_worker_result(st, item.nodeid, analysis, err)
        failing = [f for f in analysis.findings if f.tier in st.fail_on and not _is_suppressed(f)] if analysis else []
        tool_fails = list(analysis.status.tool_failures) if analysis else []
        untrusted = list(analysis.status.untrusted) if analysis else []
        if analysis and analysis.status.interrupted:
            untrusted.append("interrupted before analysis finished")
        if (err or failing or tool_fails or untrusted) and not failed:
            lines = (
                ([err] if err else [])
                + [f"[{f.tier.upper()}] {f.kind} in {f.kernel}: {f.message}" for f in failing]
                + [f"tool failure: {r}" for r in tool_fails]
                + [f"run not trustworthy: {r}" for r in untrusted]
            )
            pytest.fail("\n".join(lines), pytrace=False)
    return res_val


def pytest_terminal_summary(terminalreporter, config) -> None:
    st = config.stash.get(STATE, None)
    if st is None or st.worker_id is not None:
        return
    from airlean import __version__
    from airlean.errors import FINDINGS, OK, TOOL, UNTRUSTED, ToolError

    rows = [(_result_row(nid, res, err), nid) for nid, res, err in st.results]
    if st.session_dir is not None and st.session_dir.is_dir():
        for wf in sorted(st.session_dir.glob("worker-*.results.jsonl")):
            with suppress(OSError):
                for line in wf.read_text(encoding="utf-8", errors="replace").split("\n"):
                    with suppress(ValueError, TypeError):
                        if line.strip() and isinstance(row := json.loads(line), dict):
                            rows.append((row, wf.name))
    findings, notes, not_analysed = [], [], []
    total_tests, total_launches, total_full, has_tf, has_ut = 0, 0, 0, False, False
    for row, fallback_id in rows:
        try:
            launches, full = int(row.get("launches") or 0), int(row.get("full") or 0)
        except (ValueError, TypeError):
            continue
        total_tests, total_launches, total_full = total_tests + 1, total_launches + launches, total_full + full
        if isinstance(raw_f := row.get("findings"), list):
            for item in raw_f:
                if isinstance(item, dict):
                    fdict = dict(item)
                    if not isinstance(fdict.get("group"), int) or isinstance(fdict.get("group"), bool):
                        fdict["group"] = 1
                    findings.append(fdict)
        if isinstance(raw_na := row.get("not_analysed"), list):
            for entry in raw_na:
                if isinstance(entry, dict) and "kernel" in entry and "reason" in entry:
                    not_analysed.append({"kernel": str(entry["kernel"]), "reason": str(entry["reason"])})
        nid = str(row.get("nodeid") or fallback_id)
        if isinstance(vals := row.get("tool_failures"), list) and vals:
            has_tf = True
            notes.extend(f"{nid}: tool failure: {r}" for r in vals)
        if isinstance(vals := row.get("untrusted"), list) and vals:
            has_ut = True
            notes.extend(f"{nid}: run not trustworthy: {r}" for r in vals)
        if isinstance(w_err := row.get("err"), str) and w_err:
            has_tf = True
            notes.append(f"{nid}: {w_err}")
    if not total_tests:
        return
    stats = {"total": len(findings), "confirmed": 0, "definite": 0, "suspect": 0, "suppressed": 0}
    has_fail = False
    for f in findings:
        is_sup = isinstance(f.get("details"), dict) and bool(f["details"].get("suppressed"))
        if is_sup:
            stats["suppressed"] += 1
        tier = str(f.get("tier") or "")
        if tier in TIERS:
            stats[tier] += 1
        if tier in st.fail_on and not is_sup:
            has_fail = True
    code = FINDINGS if has_fail else (TOOL if has_tf else (UNTRUSTED if has_ut else OK))
    terminalreporter.section("AIRLean")
    doc = {
        "schema": "airlean-findings", "schema_version": 1, "airlean_version": __version__,
        "cwd": str(_inv_dir(config)), "exit_code": code, "notes": notes,
        "stats": stats,
        "not_analysed": not_analysed,
        "environment": {
            "python": platform.python_version(),
            "macos": platform.mac_ver()[0] or None,
            "macos_build": None,
            "machine": platform.machine() or "unknown",
            "gpu": None,
            "metal_compiler": None,
            "xcode": None,
            "airlean_commit": None,
            "libraries": [],
            "recorded": [],
        },
        "findings": findings,
        "coverage": {
            "launches": total_launches, "full": total_full,
            "sampled": 0, "time_limited": 0, "represented": 0, "not_analysed": {},
        },
    }
    report_errors: list[str] = []
    for attr, op in (("json_out", None), ("sarif_out", "render_sarif"), ("html_out", "render_html")):
        if not (target := getattr(st, attr)):
            continue
        try:
            p = Path(target)
            p.parent.mkdir(parents=True, exist_ok=True)
            if op is None:
                text = json.dumps(doc, indent=1) + "\n"
            else:
                ans = leanexe.ask_json("reportcmd", f"pytest:{op}", [{"op": op, "doc": doc}])[0]
                if not isinstance(ans, dict) or ans.get("ok") is not True:
                    err_m = ans.get("error", "unknown error") if isinstance(ans, dict) else "invalid response"
                    raise RuntimeError(f"reportcmd {op} failed: {err_m}")
                if (text := next((v for k in ("output", "text") if isinstance(v := ans.get(k), str)), None)) is None:
                    raise RuntimeError(f"reportcmd {op} returned non-string output")
            p.write_text(text, encoding="utf-8")
        except (OSError, ToolError, RuntimeError, ValueError) as exc:
            report_errors.append(msg := f"airlean: failed to write {target}: {exc}")
            terminalreporter.write_line(msg)
    terminalreporter.write_line(f"{total_tests} test(s) checked; {len(findings)} finding(s)")
    for note in notes:
        terminalreporter.write_line(note)
    if (sess := getattr(terminalreporter, "_session", None)) is not None and sess.exitstatus == 0:
        if report_errors:
            sess.exitstatus = pytest.ExitCode.USAGE_ERROR
        elif code != OK:
            sess.exitstatus = pytest.ExitCode.TESTS_FAILED


def pytest_unconfigure(config) -> None:
    if (st := config.stash.get(STATE, None)) is None:
        return
    if st.worker_id is None and st.owns_session_dir:
        if st.session_dir is not None and os.environ.get(XDIST_DIR) == str(st.session_dir):
            os.environ.pop(XDIST_DIR, None)
        os.environ.pop(OWNED_ENV, None)
    if not st.keep:
        for d in (st.folder, st.session_dir if st.worker_id is None and st.owns_session_dir else None):
            if d is not None:
                shutil.rmtree(d, ignore_errors=True)
