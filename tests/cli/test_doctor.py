"""`airlean doctor`: each check's failure message and
its one-line fix, with the machine monkeypatched; exit 0 with warnings, 4 with a failure."""
import subprocess

import pytest

from airlean import analyze, cli
from airlean.errors import OK, TOOL
from airlean.gpu import canary
from airlean.paths import REPO
from airlean.record import recorder
from airlean.record.recorder import ProgramStatus
from airlean.tools import doctor


def _xcrun(missing=(), version_rc=0):
    def run(*args):
        rc = 1 if args[0] == "--find" and args[1] in missing else version_rc if args[0] == "metal" else 0
        return subprocess.CompletedProcess(args, rc, "Apple metal version 1.2\n", "error: broken\n")
    return run


def test_toolchain(monkeypatch):
    monkeypatch.setattr(doctor, "_xcrun", _xcrun())
    assert doctor.toolchain().lines() == ["ok    Metal toolchain: Apple metal version 1.2"]
    monkeypatch.setattr(doctor, "_xcrun", _xcrun(missing=("metal-opt", "metallib")))
    assert doctor.toolchain().lines() == [
        "fail  Metal toolchain: not found: metal-opt, metallib",
        "      fix: install Xcode, then run `xcodebuild -downloadComponent MetalToolchain`"]
    monkeypatch.setattr(doctor, "_xcrun", _xcrun(version_rc=1))
    assert doctor.toolchain().detail == "`metal --version` failed: error: broken"

    def no_xcrun(*args):
        raise FileNotFoundError("xcrun")
    monkeypatch.setattr(doctor, "_xcrun", no_xcrun)
    c = doctor.toolchain()
    assert (c.status, c.detail) == (doctor.FAIL, "cannot run xcrun (xcrun)")


def test_gpu(monkeypatch):
    def none():
        raise RuntimeError("MTLCreateSystemDefaultDevice() returned no device")
    monkeypatch.setattr(doctor, "device", none)
    assert doctor.gpu().lines() == [
        "fail  GPU: MTLCreateSystemDefaultDevice() returned no device",
        "      fix: run on a Mac with an Apple silicon GPU, with PyObjC installed "
        "(pip install pyobjc-framework-Metal)"]
    monkeypatch.setattr(doctor, "device", lambda: ("AMD Radeon Pro 5500M", None))
    c = doctor.gpu()
    assert (c.status, c.detail) == (doctor.FAIL, "AMD Radeon Pro 5500M is not an Apple GPU family")


def _expected_tested_summary() -> str:
    return ", ".join(doctor._fmt_build(f, v, b, c) for f, v, b, c in sorted(doctor.TESTED))


def test_tested_build(monkeypatch):
    monkeypatch.setattr(doctor, "device", lambda: ("Apple M2", "Apple8"))
    monkeypatch.setattr(doctor, "macos", lambda: "26.1")
    monkeypatch.setattr(doctor, "macos_build", lambda: "25A100")
    assert doctor.tested_build().lines() == [
        f"warn  tested build: Apple8 (Apple M2) on macOS 26.1 (25A100) is not a build AIRLean was tested on "
        f"({_expected_tested_summary()})",
        "      fix: run `airlean doctor --probes`; if a probe fails, do not trust the results on "
        "this build"]
    # Same GPU family & macOS minor, but different OS build or chip must still warn.
    fam, mac, bld, chip = sorted(doctor.TESTED)[0]
    monkeypatch.setattr(doctor, "device", lambda: (chip, fam))
    monkeypatch.setattr(doctor, "macos", lambda: mac)
    monkeypatch.setattr(doctor, "macos_build", lambda: "99Z999")
    assert doctor.tested_build().status == doctor.WARN
    monkeypatch.setattr(doctor, "device", lambda: (chip + " Ultra", fam))
    monkeypatch.setattr(doctor, "macos_build", lambda: bld)
    assert doctor.tested_build().status == doctor.WARN
    # Exact tested build passes.
    monkeypatch.setattr(doctor, "device", lambda: (chip, fam))
    monkeypatch.setattr(doctor, "macos_build", lambda: bld)
    assert doctor.tested_build().status == doctor.OK


def test_recorder(monkeypatch):
    def broken(force=False):
        raise recorder.RecorderError("building out/x.dylib failed:\nclang: error: no input files\n")
    monkeypatch.setattr(recorder, "ensure_built", broken)
    assert doctor.recorder().lines() == [
        "fail  recorder build: clang: error: no input files",
        "      fix: install the command line tools (`xcode-select --install`) so that clang can "
        "build airlean/record/interpose.m"]


def test_probes(monkeypatch):
    monkeypatch.setattr(canary, "validation_failures", lambda: ["the GPU validation canary was not CONFIRMED"])

    def crash():
        raise ValueError("no z")
    monkeypatch.setattr(canary, "ordering_checks", crash)
    val, order, *_ = doctor.probes()
    assert val.lines() == [
        "fail  probe: GPU validation: the GPU validation canary was not CONFIRMED",
        "      fix: do not set MTL_SHADER_VALIDATION* or MTL_DEBUG_LAYER* yourself; if it still "
        "fails, use --no-gpu and report it"]
    assert order.lines() == ["fail  probe: ordering checker: could not run: ValueError: no z",
                             "      fix: a bug in AIRLean: use --no-hazard and report it"]


@pytest.mark.parametrize("status, code", [(doctor.OK, OK), (doctor.WARN, OK), (doctor.FAIL, TOOL)])
def test_exit_status(monkeypatch, capsys, status, code):
    for name in ("toolchain", "gpu", "tested_build", "recorder", "lean", "cadical_check", "sandbox_check"):
        monkeypatch.setattr(doctor, name, lambda name=name: doctor.Check(doctor.OK, name))
    monkeypatch.setattr(doctor, "probes", lambda: [doctor.Check(status, "probe", "x", "y")])
    assert cli.main(["doctor", "--probes"]) == code
    out = capsys.readouterr().out
    assert out.startswith("ok    toolchain\n") and (status == doctor.OK) == out.endswith("all checks passed\n")


def test_compat_doc_lists_the_tested_builds():
    from airlean.lean import verdict
    doc = (REPO / "docs" / "compat.md").read_text()
    for family, macos, os_build, chip in doctor.TESTED:
        assert f"{family} GPU family" in doc and f"macOS {macos}" in doc
        assert os_build in doc and chip in doc
    tables = verdict.decide("tables", {"op": "tables"})
    assert doctor.TESTED == {tuple(b) for b in tables["tested_builds"]}
    measured = {r for r, basis in tables["rule_ids"] if "MEASURED" in basis}
    assert set(tables["measured_rules"]) == measured


def test_check_warns_on_an_untested_build(monkeypatch, tmp_path, capsys):
    monkeypatch.setattr(doctor, "device", lambda: ("Apple M2", "Apple8"))
    monkeypatch.setattr(doctor, "macos", lambda: "26.1")
    monkeypatch.setattr(doctor, "macos_build", lambda: "25A100")
    monkeypatch.setattr(cli, "_record", lambda c, out, a, snapshot=True: ([], ProgramStatus(0)))
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: analyze.Analysis())
    cli.main(["check", "--out", str(tmp_path / "r.jsonl"), "--no-hazard", "-c", "pass"])
    assert (f"airlean: warning: Apple8 (Apple M2) on macOS 26.1 (25A100) is not a build AIRLean was tested on "
            f"({_expected_tested_summary()}); verdicts are not validated here (docs/compat.md)\n"
            in capsys.readouterr().err)
    fam, mac, bld, chip = sorted(doctor.TESTED)[0]
    monkeypatch.setattr(doctor, "device", lambda: (chip, fam))
    monkeypatch.setattr(doctor, "macos", lambda: mac)
    monkeypatch.setattr(doctor, "macos_build", lambda: bld)
    assert doctor.untested_warning() is None


def test_current_build_uses_ctypes_fallback_without_pyobjc(monkeypatch):
    def no_pyobjc():
        raise RuntimeError("PyObjC missing")
    monkeypatch.setattr(doctor, "device", no_pyobjc)
    monkeypatch.setattr(doctor, "_ctypes_device", lambda: ("Apple M4 Pro", "Apple9"))
    monkeypatch.setattr(doctor, "macos", lambda: "27.2")
    monkeypatch.setattr(doctor, "macos_build", lambda: "26B123")
    assert doctor.current_build() == ("Apple9", "27.2", "26B123", "Apple M4 Pro")
    assert doctor.tested_build().status == doctor.OK
    # `doctor.gpu()` still checks PyObjC bindings for Stage A replay.
    assert doctor.gpu().status == doctor.FAIL
