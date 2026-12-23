"""Tests for Homebrew formula generation/invariants, VS Code .vsix packaging metadata,
wheel exclusion boundaries, and CI workflow invariants."""
from __future__ import annotations

import hashlib
import importlib.util
import json
import re
import shutil
import subprocess
import tomllib

import pytest
import yaml

from airlean.paths import REPO

FORMULA_PATH = REPO / "packaging" / "homebrew" / "airlean.rb"
SCRIPT_PATH = REPO / "scripts" / "update_homebrew_formula.py"
VSCODE_DIR = REPO / "editors" / "vscode"
CI_PATH = REPO / ".github" / "workflows" / "ci.yml"


def _load_updater():
    spec = importlib.util.spec_from_file_location("update_homebrew_formula", SCRIPT_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_render_formula_and_version_stripping():
    mod = _load_updater()
    sha = "A" * 64
    rendered = mod.render_formula("v1.2.0", sha)
    assert "class Airlean < Formula" in rendered
    assert (
        'url "https://github.com/qwopqwop200/AIRLean/releases/download/'
        'v1.2.0/airlean-1.2.0-py3-none-macosx_15_0_arm64.whl"' in rendered
    )
    assert "using: :nounzip" in rendered
    assert f'sha256 "{"a" * 64}"' in rendered
    assert "Placeholder SHA-256" not in rendered
    assert "depends_on :macos" in rendered
    assert "depends_on arch: :arm64" in rendered
    assert 'depends_on "python@3.12"' in rendered
    assert 'system bin/"airlean", "--version"' in rendered


def test_cli_wheel_path_sha256_and_check(tmp_path):
    mod = _load_updater()
    wheel = tmp_path / "airlean-2.3.4-py3-none-macosx_15_0_arm64.whl"
    payload = b"fake-wheel-payload-for-sha256"
    wheel.write_bytes(payload)
    want_sha = hashlib.sha256(payload).hexdigest()

    out = tmp_path / "airlean.rb"
    rc = mod.main(["--version", "v2.3.4", "--wheel-path", str(wheel), "--output", str(out)])
    assert rc == 0
    text = out.read_text(encoding="utf-8")
    assert f'sha256 "{want_sha}"' in text
    assert "v2.3.4/airlean-2.3.4-py3-none-macosx_15_0_arm64.whl" in text

    assert mod.main(["--version", "2.3.4", "--wheel-sha256", want_sha, "--output", str(out), "--check"]) == 0
    assert mod.main(["--version", "2.3.5", "--wheel-sha256", want_sha, "--output", str(out), "--check"]) == 1
    assert mod.main(["--version", "2.3.4", "--wheel-sha256", want_sha, "--output", str(tmp_path / "missing.rb"), "--check"]) == 1


def test_cli_custom_url_and_invalid_inputs(tmp_path):
    mod = _load_updater()
    out = tmp_path / "airlean.rb"
    sha = "b" * 64
    custom_url = "https://example.org/wheels/airlean-1.5.0-py3-none-macosx_15_0_arm64.whl"
    assert mod.main(["--version", "1.5.0", "--wheel-sha256", sha, "--url", custom_url, "--output", str(out)]) == 0
    assert f'url "{custom_url}"' in out.read_text(encoding="utf-8")

    for bad_sha in ("1234", "g" * 64, "a" * 63, "a" * 65, ""):
        assert mod.main(["--version", "1.5.0", "--wheel-sha256", bad_sha, "--output", str(out)]) != 0
        with pytest.raises(ValueError):
            mod.validate_sha256(bad_sha)

    for bad_ver in ("", "v", "1.0.0; rm -rf /", "1.0.0\""):
        assert mod.main(["--version", bad_ver, "--wheel-sha256", sha, "--output", str(out)]) != 0
        with pytest.raises(ValueError):
            mod.normalize_version(bad_ver)

    assert mod.main(["--version", "1.5.0", "--wheel-path", str(tmp_path / "no.whl"), "--output", str(out)]) != 0


def test_committed_homebrew_formula_invariants():
    mod = _load_updater()
    text = FORMULA_PATH.read_text(encoding="utf-8")
    assert "class Airlean < Formula" in text
    assert "depends_on :macos" in text
    assert "depends_on arch: :arm64" in text
    assert 'depends_on "python@3.12"' in text
    assert "using: :nounzip" in text
    assert "libexec" in text
    assert 'bin.install_symlink venv/"bin/airlean"' in text
    assert re.search(r"^\s*test do\b", text, re.M)
    assert 'system bin/"airlean", "--version"' in text

    sha_match = re.search(r'^\s*sha256\s+"([^"]+)"', text, re.M)
    assert sha_match is not None
    sha = sha_match.group(1)
    assert re.fullmatch(r"[0-9a-f]{64}", sha), f"invalid sha256 format: {sha!r}"

    # Formula stays in sync with updater script for current pyproject.toml version
    pyproject_ver = tomllib.loads((REPO / "pyproject.toml").read_text(encoding="utf-8"))["project"]["version"]
    assert mod.main(["--version", pyproject_ver, "--wheel-sha256", sha, "--output", str(FORMULA_PATH), "--check"]) == 0

    ruby = shutil.which("ruby")
    if ruby:
        res = subprocess.run([ruby, "-c", str(FORMULA_PATH)], capture_output=True, text=True, timeout=30)
        assert res.returncode == 0, res.stdout + res.stderr


def test_vscode_extension_packaging_and_wheel_exclusions():
    pkg = json.loads((VSCODE_DIR / "package.json").read_text(encoding="utf-8"))
    scripts = pkg.get("scripts", {})
    assert "package" in scripts and "vsce package" in scripts["package"]
    assert "package:check" in scripts and "vsce ls" in scripts["package:check"]
    assert re.fullmatch(r"\d+\.\d+\.\d+", pkg.get("version", ""))
    assert pkg.get("license") == "Apache-2.0"
    assert pkg.get("engines", {}).get("vscode", "").startswith("^")

    ignore_lines = {
        line.strip()
        for line in (VSCODE_DIR / ".vscodeignore").read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.strip().startswith("#")
    }
    required_ignores = {"src/**", "test/**", "dist/test/**", "node_modules/**", "tsconfig.json", "*.vsix", ".gitignore"}
    assert required_ignores <= ignore_lines

    pyproject = tomllib.loads((REPO / "pyproject.toml").read_text(encoding="utf-8"))
    excludes = set(pyproject["tool"]["setuptools"]["packages"]["find"]["exclude"])
    assert "editors*" in excludes
    assert "packaging*" in excludes


def test_ci_workflow_valid_yaml_and_required_job_names():
    wf = yaml.safe_load(CI_PATH.read_text(encoding="utf-8"))
    assert isinstance(wf, dict)
    jobs = wf["jobs"]
    assert jobs["route"]["runs-on"] == "ubuntu-latest"
    assert jobs["checks"]["name"] == "Checks, recorder & fuzzer (no GPU)"
    assert jobs["checks"]["needs"] == "route"
    assert jobs["checks"]["runs-on"] == "${{ needs.route.outputs.runner }}"
    assert jobs["tests"]["name"] == "Tests (py3.13)"
    assert jobs["tests"]["needs"] == "checks"

    route_steps = jobs["route"]["steps"]
    assert any(s.get("id") == "changes" for s in route_steps)

    steps = jobs["checks"]["steps"]
    by_id = {s["id"]: i for i, s in enumerate(steps) if "id" in s}
    by_name = {s["name"]: i for i, s in enumerate(steps) if "name" in s}

    assert "lean-cache" in by_id
    assert "lean-fresh" in by_id
    assert "Install Lean toolchain" in by_name
    assert by_id["lean-cache"] < by_name["Install Lean toolchain"]
    assert by_id["lean-fresh"] < by_name["Build and SHA-256 stamp airlean-bin + airlean-test"]

    build_step = steps[by_name["Build and SHA-256 stamp airlean-bin + airlean-test"]]
    assert "steps.lean-fresh.outputs.fresh != 'true'" in build_step["if"]

    docs_step = steps[by_name["Docs & packaging fast checks"]]
    assert "needs.route.outputs.linux_ok == 'true'" in docs_step["if"]
    assert "test_homebrew_formula.py" in docs_step["run"]

    retry_path = REPO / ".github" / "workflows" / "retry-macos-queue.yml"
    retry_wf = yaml.safe_load(retry_path.read_text(encoding="utf-8"))
    assert isinstance(retry_wf, dict)
    retry_job = retry_wf["jobs"]["retry-if-queue-timeout"]
    assert retry_job["runs-on"] == "ubuntu-latest"
    assert "run_attempt < 4" in retry_job["if"]
    assert all("uses" not in s for s in retry_job["steps"])  # zero untrusted checkout/actions
