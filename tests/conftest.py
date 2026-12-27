"""Minimal pytest configuration for Lean-native AIRLean E2E & contract tests.

All unit/algorithmic verification lives in compiled Lean 4 (`lake exe airlean-test native-suite`).
This conftest ensures `airlean-bin` and `airlean-test` are built (or reuses prebuilt CI binaries
when `AIRLEAN_PREBUILT_LEAN=1`) and writes `AIRLEAN_SKIP_LOG` for `scripts/preflight.sh`.
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
from pathlib import Path

import pytest

from airlean import lean as leanexe

ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = ROOT / "lean"


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    eb = str(Path(env["ELAN_HOME"]).expanduser() / "bin" if env.get("ELAN_HOME") else Path.home() / ".elan" / "bin")
    cur = [env["PATH"]] if env.get("PATH") else []
    pre, suf = ([eb], []) if env.get("ELAN_HOME") else ([], [eb])
    env["PATH"] = ":".join([*pre, *cur, *suf, "/opt/homebrew/bin", "/usr/local/bin"])
    return env


def _has_toolchain() -> bool:
    if shutil.which("xcrun") is None:
        return False
    r = subprocess.run(["xcrun", "-sdk", "macosx", "metal", "--version"], capture_output=True)
    return r.returncode == 0


def pytest_sessionstart(session: pytest.Session) -> None:
    if os.environ.get("PYTEST_XDIST_WORKER"):
        return
    leanexe.build_metal_host()
    if not leanexe.stale(leanexe.PROD_BIN) and not leanexe.stale(leanexe.TEST_BIN):
        leanexe.ensure_shims()
        return
    env = _lean_env()
    lake = shutil.which("lake", path=env["PATH"])
    if lake is None:
        if os.environ.get("AIRLEAN_PREBUILT_LEAN") == "1":
            if leanexe.path(leanexe.PROD_BIN).is_file() and leanexe.path(leanexe.TEST_BIN).is_file():
                leanexe.ensure_shims()
            return
        raise pytest.UsageError("lake not found; install elan (`airlean setup --lean`) or set AIRLEAN_PREBUILT_LEAN=1")
    r = subprocess.run([lake, "build", "airlean-bin", "airlean-test"], cwd=LEAN_DIR, env=env, capture_output=True, text=True)
    if r.returncode != 0:
        raise pytest.UsageError(f"failed to build airlean-bin/airlean-test:\n{r.stdout[-1000:]}\n{r.stderr[-1000:]}")
    leanexe.stamp_prebuilt()
    leanexe.ensure_shims()


@pytest.hookimpl(trylast=True)
def pytest_collection_modifyitems(config: pytest.Config, items: list[pytest.Item]) -> None:
    no_gpu = bool(os.environ.get("AIRLEAN_NO_GPU"))
    require_tc = os.environ.get("AIRLEAN_REQUIRE_TOOLCHAIN") == "1"
    has_tc: bool | None = None
    for item in items:
        if item.get_closest_marker("gpu") is not None and no_gpu:
            item.add_marker(pytest.mark.skip(reason="AIRLEAN_NO_GPU=1"))
        if item.get_closest_marker("toolchain") is not None:
            has_tc = _has_toolchain() if has_tc is None else has_tc
            if not has_tc:
                if require_tc:
                    raise pytest.UsageError("AIRLEAN_REQUIRE_TOOLCHAIN=1 but xcrun metal is unavailable")
                item.add_marker(pytest.mark.skip(reason="Metal toolchain unavailable"))


_SKIPPED: dict[str, str] = {}


def _skip_reason(report: pytest.TestReport | pytest.CollectReport) -> str:
    return str(report.longrepr[2] if isinstance(report.longrepr, tuple) and len(report.longrepr) >= 3 else report.longrepr)


def pytest_collectreport(report: pytest.CollectReport) -> None:
    if report.skipped:
        _SKIPPED[report.nodeid] = _skip_reason(report)


def pytest_runtest_logreport(report: pytest.TestReport) -> None:
    if report.skipped and not getattr(report, "wasxfail", None):
        _SKIPPED[report.nodeid] = _skip_reason(report)


def pytest_sessionfinish(session: pytest.Session, exitstatus: int) -> None:
    log_path = os.environ.get("AIRLEAN_SKIP_LOG")
    if log_path and not os.environ.get("PYTEST_XDIST_WORKER"):
        Path(log_path).write_text(json.dumps(_SKIPPED, indent=2, sort_keys=True) + "\n", encoding="utf-8")
