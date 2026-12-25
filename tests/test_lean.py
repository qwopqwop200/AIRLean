"""Lean native suite, forbidden scan, contracts (`tests/api-v1.json`), regression fixtures, and repo hygiene."""
from __future__ import annotations

import dataclasses
import gzip
import importlib
import inspect
import json
import os
import re
import subprocess
import sys
import tomllib
from pathlib import Path

import pytest

from airlean import lean as leanexe
from airlean.analyze import Dispatch

ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = ROOT / "lean"
CONTRACT = json.loads((ROOT / "tests" / "api-v1.json").read_text(encoding="utf-8"))
FX = Path(__file__).resolve().parent / "fixtures" / "regress"
MANIFEST = json.loads((FX / "manifest.json").read_text(encoding="utf-8"))
SEM_CASES = [c for c in MANIFEST if "buggy_ll" in c]
LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    extra = f"{Path.home() / '.elan' / 'bin'}:/opt/homebrew/bin:/usr/local/bin"
    env["PATH"] = f"{extra}:{env.get('PATH', '')}"
    return env


def test_airlean_test_native_suite_passes() -> None:
    """All 37 compiled native Lean 4 suites (Waves 1-9, Core 1-6, Verdict, Prove, NativeCli) pass."""
    test_bin = leanexe.path(leanexe.TEST_BIN)
    assert test_bin.is_file(), f"missing {test_bin}"
    proc = subprocess.run([str(test_bin), "native-suite"], capture_output=True, text=True, timeout=60)
    assert proc.returncode == 0, f"native-suite failed:\n{proc.stdout}\n{proc.stderr}"
    assert "native-suite: 37/37 passed" in proc.stdout, proc.stdout


def test_lean_forbidden_clean() -> None:
    """Zero sorry/admit/native_decide/extern/unsafe/implemented_by/csimp/bv_decide/debug.* under lean/."""
    proc = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "lean_forbidden.py"), str(LEAN_DIR)],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert proc.returncode == 0, f"lean_forbidden failed:\n{proc.stdout}\n{proc.stderr}"
    assert "clean:" in proc.stdout


def test_lean_binaries_are_fresh_and_stamped() -> None:
    assert not leanexe.stale(leanexe.PROD_BIN)
    assert not leanexe.stale(leanexe.TEST_BIN)


@pytest.mark.slow
def test_axiom_and_statements_audit() -> None:
    for script in ("AxiomAudit.lean", "StatementsAudit.lean"):
        proc = subprocess.run(
            ["lake", "env", "lean", script],
            cwd=LEAN_DIR,
            env=_lean_env(),
            capture_output=True,
            text=True,
            timeout=300,
        )
        assert proc.returncode == 0, f"{script} failed:\n{proc.stdout}\n{proc.stderr}"


def _resolve_python_symbol(dotted: str):
    parts = dotted.split(".")
    for split in range(len(parts), 0, -1):
        try:
            obj = importlib.import_module(".".join(parts[:split]))
            for attr in parts[split:]:
                obj = getattr(obj, attr)
            return obj
        except (ModuleNotFoundError, AttributeError):
            continue
    raise AssertionError(f"contract symbol not found: {dotted}")


def test_python_public_api_contract() -> None:
    for dotted, spec in CONTRACT["python"].items():
        obj = _resolve_python_symbol(dotted)
        if "value" in spec:
            assert obj == spec["value"], f"{dotted}: got {obj!r}, want {spec['value']!r}"
        if "members" in spec:
            if isinstance(obj, (set, frozenset)):
                missing = set(spec["members"]) - set(obj)
                assert not missing, f"{dotted}: missing members {sorted(missing)}"
            else:
                dc_fields = {f.name for f in dataclasses.fields(obj)} if dataclasses.is_dataclass(obj) else set()
                for member in spec["members"]:
                    assert hasattr(obj, member) or member in dc_fields, f"{dotted}: missing member {member}"
        if "params" in spec:
            sig = inspect.signature(obj)
            params = list(sig.parameters.values())
            got = [p.name for p in params]
            want = [p[0] for p in spec["params"]]
            assert got[: len(want)] == want, f"{dotted}: params mismatch got={got} want={want}"
            for extra in params[len(want) :]:
                assert extra.default is not inspect.Parameter.empty, f"{dotted}: extra required param {extra.name}"


def test_c_recorder_exports_contract() -> None:
    src = (ROOT / "airlean" / "interpose.m").read_text(encoding="utf-8")
    for decl in CONTRACT["c"]:
        fn_name = re.search(r"\b(mtlrec_\w+)\s*\(", decl)
        assert fn_name is not None, f"bad C decl in contract: {decl}"
        assert fn_name.group(1) in src, f"missing C export {fn_name.group(1)} in interpose.m"


def test_native_lean_cli_flags_contract() -> None:
    """Every CLI command and flag in `tests/api-v1.json` is served natively by `airlean-bin cli`."""
    bin_path = leanexe.require(leanexe.PROD_BIN, "contract test")
    flag_re = re.compile(r"(?<![\w-])(--?[A-Za-z][A-Za-z0-9-]*)")
    for cmd_str, expected_flags in CONTRACT["cli"].items():
        parts = cmd_str.split()[1:]
        proc = subprocess.run([str(bin_path), "cli", *parts, "--help"], capture_output=True, text=True, timeout=30)
        assert proc.returncode == 0, f"{cmd_str} --help failed (rc={proc.returncode}): {proc.stderr}"
        found = set(flag_re.findall(proc.stdout))
        missing = sorted(set(expected_flags) - found)
        assert not missing, f"{cmd_str} --help missing contract flags: {missing}\n{proc.stdout}"


def test_pytest_plugin_options_contract() -> None:
    src = (ROOT / "airlean" / "pytest_plugin.py").read_text(encoding="utf-8")
    for opt in CONTRACT["pytest"]:
        assert f'"{opt}"' in src, f"missing pytest option {opt} in airlean/pytest_plugin.py"


def test_manifest_covers_section_b_upstream_bugs() -> None:
    refs = {c["upstream"] for c in MANIFEST}
    for ref in (
        "ml-explore/mlx#4772",
        "ml-explore/mlx#4740",
        "ml-explore/mlx#4430",
        "ml-explore/mlx#4750",
        "ml-explore/mlx#4653",
        "ml-explore/mlx#4807",
        "ml-explore/mlx#4717",
        "pytorch/pytorch#207900",
    ):
        assert ref in refs


@pytest.mark.parametrize("case", [pytest.param(c, id=c["id"]) for c in SEM_CASES])
def test_regression_fixture_manifest_integrity(case: dict) -> None:
    """Every committed known-bug regression fixture decompresses cleanly and parses as a valid Dispatch."""
    with gzip.open(FX / case["dispatch"], "rt", encoding="utf-8") as fh:
        ds = [Dispatch.from_json(line) for line in fh if line.strip()]
    assert len(ds) >= 1 and ds[0].kernel == case["kernel"]
    buggy_ll = gzip.decompress((FX / case["buggy_ll"]).read_bytes())
    assert b"define " in buggy_ll
    if "fixed_ll" in case:
        fixed_ll = gzip.decompress((FX / case["fixed_ll"]).read_bytes())
        assert b"define " in fixed_ll


def test_markdown_relative_links_resolve() -> None:
    md_files = [
        ROOT / "README.md",
        ROOT / "AGENTS.md",
        ROOT / "BUGS.md",
        *(ROOT / "docs").rglob("*.md"),
        *(ROOT / ".github").rglob("*.md"),
        ROOT / "examples" / "README.md",
        ROOT / "lean" / "README.md",
        ROOT / "scripts" / "README.md",
        ROOT / "tests" / "README.md",
    ]
    broken: list[str] = []
    for md in md_files:
        if not md.is_file():
            continue
        text = re.sub(r"```.*?```", "", md.read_text(encoding="utf-8"), flags=re.S)
        for raw_target in LINK_RE.findall(text):
            target = raw_target.split("#", 1)[0].strip()
            if not target or target.startswith(("http://", "https://", "mailto:", "file://")):
                continue
            resolved = (md.parent / target).resolve()
            if not resolved.exists():
                broken.append(f"{md.relative_to(ROOT)} -> {raw_target}")
    assert not broken, "broken doc links:\n" + "\n".join(broken)


def test_arch_lint_prepublish_and_hw_sync() -> None:
    for cmd in (
        [sys.executable, str(ROOT / "scripts" / "arch_lint.py"), "--no-wildcard"],
        [sys.executable, str(ROOT / "scripts" / "prepublish_audit.py")],
        [sys.executable, str(ROOT / "scripts" / "sync_hw_profiles.py"), "--check"],
    ):
        proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=120)
        assert proc.returncode == 0, f"{cmd} failed:\n{proc.stdout}\n{proc.stderr}"


def test_pyproject_has_zero_pyobjc_or_numpy_runtime_deps() -> None:
    data = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    deps = data["project"].get("dependencies") or []
    assert deps == [], f"expected zero third-party runtime dependencies, got {deps}"
