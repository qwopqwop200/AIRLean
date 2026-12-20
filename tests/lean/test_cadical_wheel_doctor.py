"""Bundled `cadical` in macOS arm64 wheel, sdist Lean build guidance, and `doctor`
checks for CaDiCaL, Lean sources hash, and `--untrusted` Seatbelt sandbox."""
from __future__ import annotations

import hashlib
import importlib.util
from pathlib import Path

import pytest

from airlean.lean import exe as leanexe
from airlean.tools import doctor

REPO = Path(__file__).resolve().parents[2]


def _load_build_wheel():
    spec = importlib.util.spec_from_file_location("build_wheel", REPO / "scripts" / "build_wheel.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_bundled_cadical_resolution_and_tamper_rejection(tmp_path: Path, monkeypatch):
    bundle = tmp_path / "_lean"
    bin_dir = bundle / "bin"
    bin_dir.mkdir(parents=True)
    fake_cad = bin_dir / "cadical"
    fake_cad.write_bytes(b"#!/bin/sh\nexit 0\n")
    fake_cad.chmod(0o755)
    sha = hashlib.sha256(fake_cad.read_bytes()).hexdigest()
    (bin_dir / "cadical.airlean").write_text(sha + "\n")

    monkeypatch.setattr(leanexe, "BUNDLE", bundle)
    leanexe.cadical.cache_clear()
    try:
        path, src, got_sha = leanexe.cadical_info()
        assert path == str(fake_cad)
        assert src == "bundled"
        assert got_sha == sha
        assert leanexe.cadical() == str(fake_cad)

        # Tampered bundled cadical is rejected (falls back / never trusted)
        fake_cad.write_bytes(b"#!/bin/sh\necho tampered\n")
        assert leanexe._bundled_cadical() == ""
    finally:
        leanexe.cadical.cache_clear()


def test_doctor_checks_cadical_lean_hash_sdist_guidance_and_sandbox(tmp_path: Path, monkeypatch):
    # 1. Lean check reports sources sha256 hash
    lean_checks = doctor.lean()
    assert any("sources sha256:" in c.detail for c in lean_checks)

    # 2. Missing LEAN dir (sdist install) gives explicit macOS wheel + elan build guidance
    monkeypatch.setattr(leanexe, "LEAN", tmp_path / "missing_lean")
    sdist_checks = doctor.lean()
    assert len(sdist_checks) == 1 and sdist_checks[0].status == doctor.FAIL
    assert "sdist" in sdist_checks[0].detail
    assert "elan" in sdist_checks[0].fix and "airlean setup --lean" in sdist_checks[0].fix

    # 3. CaDiCaL check reports path, source, and hash (and warns when missing)
    monkeypatch.setattr(leanexe, "cadical_info", lambda: ("/fake/bin/cadical", "bundled", "a" * 64))
    cad_ok = doctor.cadical_check()
    assert cad_ok.status == doctor.OK and "sha256:" in cad_ok.detail
    monkeypatch.setattr(leanexe, "cadical_info", lambda: ("", "missing", ""))
    cad_warn = doctor.cadical_check()
    assert cad_warn.status == doctor.WARN and "CaDiCaL" in cad_warn.what

    # 4. Sandbox check passes on macOS
    sb = doctor.sandbox_check()
    assert sb.status == doctor.OK and "Seatbelt" in sb.detail


def test_build_wheel_bundles_cadical_reproducibly(tmp_path: Path):
    """`build_wheel.bundle` copies `cadical` + `cadical.airlean` alongside a single target
    and `verify_reproducible` confirms byte-identical hashes across two bundles."""
    if not leanexe.cadical():
        pytest.skip("cadical not installed on PATH")
    bw = _load_build_wheel()
    hashes = bw.verify_reproducible(names=("verdictcheck",))
    assert "bin/cadical" in hashes and len(hashes["bin/cadical"]) == 64
    assert "bin/cadical.airlean" in hashes
    assert "CaDiCaL" in (REPO / "NOTICE").read_text(encoding="utf-8")
