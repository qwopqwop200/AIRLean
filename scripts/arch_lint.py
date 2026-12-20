#!/usr/bin/env python3
"""Architecture & packaging boundary linter for AIRLean (run by scripts/preflight.sh).

Enforces three repository invariants:
1. Lean `partial def` ratchet: total `partial def ` declarations under `lean/AIRLean/` must not
   exceed `MAX_PARTIAL_DEFS` (123).
2. Wheel packaging boundary: shipped modules under `airlean/` (outside `dev/`, `fuzz/`, `hunt/`,
   `targets/`) must not import dev-only packages at module top level, and only allowlisted
   checkout-guarded entrypoints (`airlean/cli/dev.py`, `airlean/tools/selftest.py`) may import them
   inside functions.
3. No swallowed Lean `Mismatch`: any `try` block in shipped `airlean/` modules that explicitly
   re-raises `ToolError` before `except Exception:` must also re-raise `Mismatch`.
"""
from __future__ import annotations

import ast
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MAX_PARTIAL_DEFS = 123
DEV_ONLY_PACKAGES = ("airlean.dev", "airlean.fuzz", "airlean.hunt", "airlean.targets")
DEV_ONLY_DIRS = ("dev", "fuzz", "hunt", "targets")
DEV_IMPORT_ALLOWLIST = {
    "airlean/cli/dev.py",
    "airlean/tools/selftest.py",
}
_PARTIAL_RE = re.compile(r"\bpartial\s+def\b")


def _check_partial_def_ratchet(root: Path) -> list[str]:
    lean_dir = root / "lean" / "AIRLean"
    count = 0
    for p in sorted(lean_dir.rglob("*.lean")):
        for ln in p.read_text(encoding="utf-8").splitlines():
            if _PARTIAL_RE.search(ln):
                count += 1
    if count > MAX_PARTIAL_DEFS:
        return [
            f"lean/AIRLean partial def count {count} exceeds ratchet {MAX_PARTIAL_DEFS} "
            "(prove termination or reduce partial defs before merging)"
        ]
    return []


def _is_dev_module(name: str | None) -> bool:
    if not name:
        return False
    return any(name == pkg or name.startswith(pkg + ".") for pkg in DEV_ONLY_PACKAGES)


def _check_wheel_import_boundary(root: Path) -> list[str]:
    errors: list[str] = []
    pkg_root = root / "airlean"
    for p in sorted(pkg_root.rglob("*.py")):
        rel = p.relative_to(root).as_posix()
        parts = p.relative_to(pkg_root).parts
        if parts and parts[0] in DEV_ONLY_DIRS:
            continue
        tree = ast.parse(p.read_text(encoding="utf-8"), filename=rel)
        # Check module top-level statements (never allowed, even in allowlisted files)
        for node in tree.body:
            if isinstance(node, ast.Import):
                for alias in node.names:
                    if _is_dev_module(alias.name):
                        errors.append(f"{rel}:{node.lineno}: top-level import of dev-only '{alias.name}'")
            elif isinstance(node, ast.ImportFrom):
                if _is_dev_module(node.module):
                    errors.append(f"{rel}:{node.lineno}: top-level import from dev-only '{node.module}'")
        if rel in DEV_IMPORT_ALLOWLIST:
            continue
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    if _is_dev_module(alias.name):
                        errors.append(f"{rel}:{node.lineno}: shipped module imports dev-only '{alias.name}'")
            elif isinstance(node, ast.ImportFrom):
                if _is_dev_module(node.module):
                    errors.append(f"{rel}:{node.lineno}: shipped module imports from dev-only '{node.module}'")
    return errors


def _handler_names(exc: ast.expr | None) -> set[str]:
    if exc is None:
        return set()
    if isinstance(exc, ast.Name):
        return {exc.id}
    if isinstance(exc, ast.Attribute):
        return {exc.attr}
    if isinstance(exc, ast.Tuple):
        out: set[str] = set()
        for elt in exc.elts:
            out |= _handler_names(elt)
        return out
    return set()


def _check_toolerror_mismatch_pairs(root: Path) -> list[str]:
    """Every shipped `try` that re-raises `ToolError` before `except Exception:` must also
    re-raise `Mismatch` so Lean refutations cannot be swallowed."""
    errors: list[str] = []
    pkg_root = root / "airlean"
    for p in sorted(pkg_root.rglob("*.py")):
        rel = p.relative_to(root).as_posix()
        parts = p.relative_to(pkg_root).parts
        if parts and parts[0] in DEV_ONLY_DIRS:
            continue
        tree = ast.parse(p.read_text(encoding="utf-8"), filename=rel)
        for node in ast.walk(tree):
            if not isinstance(node, ast.Try):
                continue
            saw_tool_reraise = False
            saw_mismatch = False
            for h in node.handlers:
                names = _handler_names(h.type)
                is_reraise = (
                    len(h.body) == 1
                    and isinstance(h.body[0], ast.Raise)
                    and h.body[0].exc is None
                )
                if "Mismatch" in names:
                    saw_mismatch = True
                if "ToolError" in names and is_reraise:
                    saw_tool_reraise = True
                if "Exception" in names and saw_tool_reraise and not saw_mismatch:
                    errors.append(
                        f"{rel}:{h.lineno}: `except ToolError: raise` before `except Exception:` "
                        "omits `Mismatch`"
                    )
    return errors


def check_all(root: Path = ROOT) -> list[str]:
    return (
        _check_partial_def_ratchet(root)
        + _check_wheel_import_boundary(root)
        + _check_toolerror_mismatch_pairs(root)
    )


def main() -> int:
    errs = check_all()
    if errs:
        for e in errs:
            print(f"arch_lint: FAIL: {e}", file=sys.stderr)
        return 1
    print("arch_lint: clean")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
