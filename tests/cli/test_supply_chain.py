"""Contract tests for supply-chain files: uv.lock, dependabot, SBOM, checksums, and release attestations."""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import tomllib

from airlean.paths import REPO


def test_uv_lock_matches_pyproject():
    pyproject = tomllib.loads((REPO / "pyproject.toml").read_text(encoding="utf-8"))
    lock = tomllib.loads((REPO / "uv.lock").read_text(encoding="utf-8"))
    pkgs = {p["name"]: p for p in lock.get("package", [])}
    assert "airlean" in pkgs
    assert pkgs["airlean"]["version"] == pyproject["project"]["version"]
    assert "numpy" in pkgs and "pyobjc-framework-metal" in pkgs


def test_dependabot_covers_actions_and_uv():
    text = (REPO / ".github" / "dependabot.yml").read_text(encoding="utf-8")
    ecosystems = set(re.findall(r"package-ecosystem:\s*(\S+)", text))
    assert {"github-actions", "uv"} <= ecosystems


def test_generate_sbom_and_checksums_deterministic(tmp_path):
    art_dir = tmp_path / "dist"
    art_dir.mkdir()
    whl = art_dir / "airlean-1.0.0-py3-none-macosx_15_0_arm64.whl"
    whl.write_bytes(b"fake-wheel-bytes")
    sdist = art_dir / "airlean-1.0.0.tar.gz"
    sdist.write_bytes(b"fake-sdist-bytes")

    out1 = tmp_path / "sbom1.cdx.json"
    out2 = tmp_path / "sbom2.cdx.json"
    sums = tmp_path / "SHA256SUMS.txt"

    cmd = [sys.executable, str(REPO / "scripts" / "generate_sbom.py"),
           "--artifacts-dir", str(art_dir), "--output", str(out1), "--checksums", str(sums)]
    subprocess.run(cmd, check=True, timeout=120)
    subprocess.run([sys.executable, str(REPO / "scripts" / "generate_sbom.py"),
                    "--artifacts-dir", str(art_dir), "--output", str(out2)], check=True, timeout=120)

    assert out1.read_text(encoding="utf-8") == out2.read_text(encoding="utf-8")
    sbom = json.loads(out1.read_text(encoding="utf-8"))
    assert sbom["bomFormat"] == "CycloneDX" and sbom["specVersion"] == "1.5"
    names = {c["name"] for c in sbom["components"]}
    assert {"numpy", "pyobjc-framework-metal", "lean4", whl.name, sdist.name} <= names

    lines = sums.read_text(encoding="utf-8").strip().splitlines()
    entries = {line.split("  ", 1)[1]: line.split("  ", 1)[0] for line in lines}
    assert set(entries) == {whl.name, sdist.name, out1.name}
    assert entries[whl.name] == hashlib.sha256(whl.read_bytes()).hexdigest()
    assert entries[out1.name] == hashlib.sha256(out1.read_bytes()).hexdigest()


def test_release_workflow_has_sbom_checksums_and_attestation():
    text = (REPO / ".github" / "workflows" / "release.yml").read_text(encoding="utf-8")
    assert "scripts/generate_sbom.py" in text
    assert "SHA256SUMS.txt" in text
    assert "actions/attest-build-provenance@" in text
    assert "attestations: write" in text
    assert "id-token: write" in text
