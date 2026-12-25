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
    extra = f"{Path.home() / '.elan' / 'bin'}:/opt/homebrew/bin:/usr/local/bin"
    env["PATH"] = f"{extra}:{env.get('PATH', '')}"
    return env


def _has_toolchain() -> bool:
    if shutil.which("xcrun") is None:
        return False
    r = subprocess.run(["xcrun", "-sdk", "macosx", "metal", "--version"], capture_output=True)
    return r.returncode == 0


def pytest_sessionstart(session: pytest.Session) -> None:
    if os.environ.get("PYTEST_XDIST_WORKER"):
        return
    prod = leanexe.path(leanexe.PROD_BIN)
    test = leanexe.path(leanexe.TEST_BIN)
    if os.environ.get("AIRLEAN_PREBUILT_LEAN") == "1":
        if prod.is_file() and test.is_file():
            leanexe.ensure_shims()
            return
        if shutil.which("lake", path=_lean_env()["PATH"]) is None:
            return
    if not (prod.is_file() and test.is_file()) or leanexe.stale(leanexe.PROD_BIN) or leanexe.stale(leanexe.TEST_BIN):
        r = subprocess.run(
            ["lake", "build", "airlean-bin", "airlean-test"],
            cwd=LEAN_DIR,
            env=_lean_env(),
            capture_output=True,
            text=True,
        )
        if r.returncode != 0:
            raise pytest.UsageError(f"failed to build airlean-bin/airlean-test:\n{r.stdout[-1000:]}\n{r.stderr[-1000:]}")
        leanexe.stamp_prebuilt()
        leanexe.ensure_shims()


def pytest_collection_modifyitems(config: pytest.Config, items: list[pytest.Item]) -> None:
    no_gpu = bool(os.environ.get("AIRLEAN_NO_GPU"))
    has_tc = _has_toolchain()
    require_tc = os.environ.get("AIRLEAN_REQUIRE_TOOLCHAIN") == "1"
    for item in items:
        if "gpu" in item.keywords and no_gpu:
            item.add_marker(pytest.mark.skip(reason="AIRLEAN_NO_GPU=1"))
        if "toolchain" in item.keywords and not has_tc:
            if require_tc:
                raise pytest.UsageError("AIRLEAN_REQUIRE_TOOLCHAIN=1 but xcrun metal is unavailable")
            item.add_marker(pytest.mark.skip(reason="Metal toolchain unavailable"))


_SKIPPED: dict[str, str] = {}


def pytest_runtest_logreport(report: pytest.TestReport) -> None:
    if report.skipped and report.when in ("setup", "call"):
        reason = report.longrepr[2] if isinstance(report.longrepr, tuple) and len(report.longrepr) >= 3 else str(report.longrepr)
        _SKIPPED[report.nodeid] = str(reason)


def pytest_sessionfinish(session: pytest.Session, exitstatus: int) -> None:
    leanexe.stop_all()
    log_path = os.environ.get("AIRLEAN_SKIP_LOG")
    if log_path and not os.environ.get("PYTEST_XDIST_WORKER"):
        Path(log_path).write_text(json.dumps(_SKIPPED, indent=2, sort_keys=True) + "\n", encoding="utf-8")
