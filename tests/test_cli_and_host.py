"""End-to-end tests of the compiled Lean 4 native CLI (`airlean-bin cli`) and ObjC Metal host."""
from __future__ import annotations

import json
import subprocess
from pathlib import Path

import pytest

from airlean import __main__ as cli_main
from airlean import lean as leanexe

ROOT = Path(__file__).resolve().parents[1]


def _run_cli(*args: str) -> subprocess.CompletedProcess[str]:
    bin_path = leanexe.require(leanexe.PROD_BIN, "native CLI E2E")
    return subprocess.run([str(bin_path), "cli", *args], capture_output=True, text=True, timeout=120)


def test_version_help_env_completion() -> None:
    r = _run_cli("--version")
    assert r.returncode == 0 and r.stdout.strip().startswith("airlean ")
    assert cli_main.main(["--version"]) == 0

    h = _run_cli("--help")
    assert h.returncode == 0 and "usage:" in h.stdout

    env_r = _run_cli("env", "--out", "/tmp/rec.jsonl")
    assert env_r.returncode == 0
    assert "DYLD_INSERT_LIBRARIES" in env_r.stdout and "MTLREC_OUT" in env_r.stdout

    for shell in ("bash", "zsh", "fish"):
        comp = _run_cli("completion", shell)
        assert comp.returncode == 0 and comp.stdout.strip()


@pytest.mark.toolchain
def test_native_demo_buggy_and_fixed() -> None:
    r = _run_cli("demo")
    assert r.returncode == 0, f"demo failed:\n{r.stdout}\n{r.stderr}"
    assert "oob-write DEFINITE proved" in r.stdout
    assert "0 findings" in r.stdout


@pytest.mark.toolchain
def test_native_kernel_buggy_vs_fixed(tmp_path: Path) -> None:
    buggy = tmp_path / "buggy.metal"
    buggy.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void oob_k(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid + 64] = int(gid);\n"
        "}\n",
        encoding="utf-8",
    )
    fixed = tmp_path / "fixed.metal"
    fixed.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void ok_k(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  if (gid < 4) out[gid] = int(gid);\n"
        "}\n",
        encoding="utf-8",
    )
    rb = _run_cli("kernel", str(buggy), "--kernel", "oob_k", "--grid", "8", "--threadgroup", "8", "--no-gpu", "--json")
    assert rb.returncode == 1, f"expected rc=1 for buggy kernel:\n{rb.stdout}\n{rb.stderr}"
    jb = json.loads(rb.stdout.strip().splitlines()[-1])
    assert any(f.get("kind") == "oob-write" for f in (jb.get("findings") or [])), jb

    rf = _run_cli("kernel", str(fixed), "--kernel", "ok_k", "--grid", "4", "--threadgroup", "4", "--no-gpu", "--json")
    assert rf.returncode == 0, f"{rf.stdout}\n{rf.stderr}"
    jf = json.loads(rf.stdout.strip().splitlines()[-1])
    assert jf.get("findings") == [], jf


def test_native_analyze_formats_and_diff(tmp_path: Path) -> None:
    rec = tmp_path / "empty.jsonl"
    rec.write_text("", encoding="utf-8")
    (tmp_path / "empty.jsonl.meta.jsonl").write_text('{"phase":"start","pid":1,"epoch":0}\n', encoding="utf-8")
    for fmt in ("json", "sarif", "junit", "markdown", "html"):
        r = _run_cli("analyze", str(rec), "--no-gpu", "--no-hazard", "--format", fmt)
        assert r.returncode in (0, 3), f"format={fmt} rc={r.returncode} stderr={r.stderr}\nstdout={r.stdout}"
        assert r.stdout.strip()

    old_f = tmp_path / "old.json"
    new_f = tmp_path / "new.json"
    doc = {"schema": "airlean-findings", "schema_version": 1, "findings": [], "coverage": {"launches": 1, "full": 1}}
    old_f.write_text(json.dumps(doc), encoding="utf-8")
    new_f.write_text(json.dumps(doc), encoding="utf-8")
    dr = _run_cli("diff", str(old_f), str(new_f), "--json")
    assert dr.returncode == 0, dr.stderr
    assert json.loads(dr.stdout)["exit_code"] == 0


def test_native_wave_and_utility_commands(tmp_path: Path) -> None:
    doc_r = _run_cli("doctor", "--json")
    assert doc_r.returncode in (0, 1), doc_r.stderr
    doc_j = json.loads(doc_r.stdout.strip().splitlines()[-1])
    assert isinstance(doc_j.get("checks"), dict) and "metal_host" in doc_j["checks"], doc_j

    osv_r = _run_cli("osv", "check", "--version", "0.32.4", "--json")
    assert osv_r.returncode in (0, 1), osv_r.stderr
    osv_j = json.loads(osv_r.stdout.strip().splitlines()[-1])
    assert "ok" in osv_j, osv_j

    lit_r = _run_cli("hw-litmus", "--profile", "m4-pro-macos26", "--kinds", "mp", "--json")
    assert lit_r.returncode in (0, 1), lit_r.stderr
    lit_j = json.loads(lit_r.stdout.strip().splitlines()[-1])
    assert isinstance(lit_j, dict), lit_j

    init_dir = tmp_path / "proj"
    init_dir.mkdir()
    ri = _run_cli("init", "--dir", str(init_dir))
    assert ri.returncode == 0, ri.stderr
    assert _run_cli("wavecheck", "ping").returncode == 0


def test_metal_host_builds_and_reports_info() -> None:
    host_bin = ROOT / "out" / "bin" / "airlean-metal-host"
    host_bin.parent.mkdir(parents=True, exist_ok=True)
    build = subprocess.run(
        [
            "clang", "-fobjc-arc", "-O2", "-Wall", "-Wextra", "-Werror",
            "-framework", "Foundation", "-framework", "Metal",
            str(ROOT / "lean" / "ffi" / "metal_host.m"),
            "-o", str(host_bin),
        ],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert build.returncode == 0, f"clang metal_host.m failed:\n{build.stdout}\n{build.stderr}"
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
