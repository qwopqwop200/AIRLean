"""Standalone ObjC Metal host (`lean/ffi/metal_host.m`) build & Lean nativecli integration tests."""
from __future__ import annotations

import json
import subprocess
from pathlib import Path

from airlean.lean import exe as leanexe

ROOT = Path(__file__).resolve().parents[1]


def test_metal_host_builds_and_reports_info() -> None:
    build = subprocess.run(
        ["bash", str(ROOT / "scripts" / "build_native_host.sh")],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert build.returncode == 0, f"build_native_host.sh failed:\n{build.stdout}\n{build.stderr}"
    host_bin = ROOT / "out" / "bin" / "airlean-metal-host"
    assert host_bin.is_file()

    info = subprocess.run([str(host_bin), "--info"], capture_output=True, text=True, timeout=30)
    assert info.stdout.strip(), info.stderr
    data = json.loads(info.stdout.strip())
    assert "available" in data and "ok" in data
    assert info.returncode == (0 if data["ok"] else 1), f"rc={info.returncode} data={data}"
    if data["available"]:
        assert data["ok"] is True and "name" in data and "gpu_family" in data
    else:
        assert data["ok"] is False and "error" in data

    bin_path = leanexe.require(leanexe.PROD_BIN, "metal-info test")
    cli_info = subprocess.run(
        [str(bin_path), "nativecli", "metal-info", "--host-bin", str(host_bin)],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert cli_info.stdout.strip(), cli_info.stderr
    cli_data = json.loads(cli_info.stdout.strip())
    assert cli_info.returncode == info.returncode, f"cli rc={cli_info.returncode} host rc={info.returncode}"
    assert cli_data["ok"] == data["ok"]
    assert cli_data["available"] == data["available"]
