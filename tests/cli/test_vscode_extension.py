"""Manifest, packaging exclusion, and hygiene checks for the VS Code / Cursor extension."""
from __future__ import annotations

import json
import re
import tomllib

from airlean.paths import REPO

EXT_DIR = REPO / "editors" / "vscode"
EXPECTED_COMMANDS = {
    "airlean.checkKernel",
    "airlean.checkFile",
    "airlean.loadFindings",
    "airlean.applyPatch",
}
EXPECTED_SETTINGS = {
    "airlean.executablePath",
    "airlean.findingsPaths",
    "airlean.autoWatch",
    "airlean.extraArgs",
}
EXPECTED_TS_SOURCES = (
    "src/types.ts",
    "src/parser.ts",
    "src/diagnostics.ts",
    "src/codelens.ts",
    "src/hover.ts",
    "src/quickfix.ts",
    "src/extension.ts",
    "test/parser.test.ts",
)
LOCAL_PATH_RE = re.compile(r"/(?:Users|home)/[\w.-]+/|/private/(?:tmp|var/folders)/")


def test_vscode_manifest_consistency():
    pkg_path = EXT_DIR / "package.json"
    assert pkg_path.is_file(), "editors/vscode/package.json is missing"
    pkg = json.loads(pkg_path.read_text(encoding="utf-8"))

    assert pkg["engines"]["vscode"].startswith("^1.")
    assert pkg["main"] == "./dist/src/extension.js"
    assert not pkg.get("dependencies"), "extension should have zero runtime npm dependencies"

    activation = set(pkg.get("activationEvents", []))
    assert "onLanguage:metal" in activation
    assert "workspaceContains:**/*.metal" in activation

    contributes = pkg["contributes"]
    commands = {c["command"] for c in contributes["commands"]}
    assert EXPECTED_COMMANDS <= commands
    for cmd in EXPECTED_COMMANDS:
        assert f"onCommand:{cmd}" in activation

    props = set(contributes["configuration"]["properties"].keys())
    assert EXPECTED_SETTINGS <= props
    assert contributes["configuration"]["properties"]["airlean.executablePath"]["default"] == "airlean"
    assert contributes["configuration"]["properties"]["airlean.autoWatch"]["default"] is True

    languages = {lang["id"]: lang for lang in contributes["languages"]}
    assert "metal" in languages
    assert ".metal" in languages["metal"]["extensions"]

    scripts = pkg["scripts"]
    assert "compile" in scripts
    assert "watch" in scripts
    assert "test" in scripts


def test_vscode_extension_files_present_and_clean():
    for rel in ("tsconfig.json", ".gitignore", ".vscodeignore", "README.md", *EXPECTED_TS_SOURCES):
        p = EXT_DIR / rel
        assert p.is_file(), f"missing {p.relative_to(REPO)}"
        text = p.read_text(encoding="utf-8")
        assert not LOCAL_PATH_RE.search(text), f"machine-local path found in {rel}"

    gitignore_lines = {ln.strip() for ln in (EXT_DIR / ".gitignore").read_text(encoding="utf-8").splitlines()}
    for ignored in ("node_modules/", "dist/", "out/", "*.vsix"):
        assert ignored in gitignore_lines

    # Pure parser module must not import vscode so it runs under Node directly
    parser_text = (EXT_DIR / "src" / "parser.ts").read_text(encoding="utf-8")
    assert 'from "vscode"' not in parser_text
    assert "from 'vscode'" not in parser_text


def test_editors_excluded_from_python_packaging():
    pyproject = tomllib.loads((REPO / "pyproject.toml").read_text(encoding="utf-8"))
    find_cfg = pyproject["tool"]["setuptools"]["packages"]["find"]
    assert find_cfg["include"] == ["airlean*"]
    assert "editors*" in find_cfg["exclude"]

    manifest_lines = {ln.strip() for ln in (REPO / "MANIFEST.in").read_text(encoding="utf-8").splitlines()}
    assert "prune editors" in manifest_lines
