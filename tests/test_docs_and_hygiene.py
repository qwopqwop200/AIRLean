"""Repository hygiene, doc links, hardware profile sync, arch lint, and packaging checks."""
from __future__ import annotations

import re
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")


def test_markdown_relative_links_resolve() -> None:
    md_files = [ROOT / "README.md", ROOT / "AGENTS.md", ROOT / "BUGS.md", *(ROOT / "docs").rglob("*.md")]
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
