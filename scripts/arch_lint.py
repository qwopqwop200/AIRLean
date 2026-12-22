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


def _strip_lean_comments(text: str) -> str:
    """Strip Lean `--` line comments and nested `/- ... -/` block comments while preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'")):
            if i + 1 < n and text[i + 1] == "\\":
                nl = text.find("\n", i + 2)
                end = text.find("'", i + 3, nl if nl >= 0 else n)
                if end >= 0:
                    out.append(text[i : end + 1])
                    i = end + 1
                    continue
            elif i + 2 < n and text[i + 1] not in ("\n", "'") and text[i + 2] == "'":
                out.append(text[i : i + 3])
                i += 3
                continue
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _check_partial_def_ratchet(root: Path) -> list[str]:
    lean_dir = root / "lean" / "AIRLean"
    count = 0
    for p in sorted(lean_dir.rglob("*.lean")):
        cleaned = _strip_lean_comments(p.read_text(encoding="utf-8"))
        count += len(_PARTIAL_RE.findall(cleaned))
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


def _resolve_import_from(rel: str, node: ast.ImportFrom) -> list[str]:
    """Resolve both absolute and relative `from ... import ...` targets to dotted module names."""
    if node.level == 0:
        if not node.module:
            return []
        prefix = node.module
    else:
        mod_parts = list(Path(rel).with_suffix("").parts)
        pkg_parts = mod_parts[:-1]
        up = node.level - 1
        base = pkg_parts[:-up] if up > 0 else pkg_parts
        if not node.module:
            return [".".join([*base, alias.name]) for alias in node.names if alias.name != "*"]
        prefix = ".".join([*base, node.module])
    out = [prefix]
    for alias in node.names:
        if alias.name != "*":
            out.append(f"{prefix}.{alias.name}")
    return out


def _iter_module_level_nodes(stmts: list[ast.stmt]):
    """Yield AST nodes executed at module/class scope, skipping function/method bodies."""
    stack: list[ast.AST] = list(reversed(stmts))
    while stack:
        node = stack.pop()
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        yield node
        stack.extend(reversed(list(ast.iter_child_nodes(node))))


def _check_wheel_import_boundary(root: Path) -> list[str]:
    errors: list[str] = []
    pkg_root = root / "airlean"
    for p in sorted(pkg_root.rglob("*.py")):
        rel = p.relative_to(root).as_posix()
        parts = p.relative_to(pkg_root).parts
        if parts and parts[0] in DEV_ONLY_DIRS:
            continue
        tree = ast.parse(p.read_text(encoding="utf-8"), filename=rel)
        reported_nodes: set[int] = set()
        # Check module top-level statements (never allowed, even in allowlisted files)
        for node in _iter_module_level_nodes(tree.body):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    if _is_dev_module(alias.name):
                        errors.append(f"{rel}:{node.lineno}: top-level import of dev-only '{alias.name}'")
                        reported_nodes.add(id(node))
            elif isinstance(node, ast.ImportFrom):
                for target in _resolve_import_from(rel, node):
                    if _is_dev_module(target):
                        errors.append(f"{rel}:{node.lineno}: top-level import from dev-only '{target}'")
                        reported_nodes.add(id(node))
        if rel in DEV_IMPORT_ALLOWLIST:
            continue
        for node in ast.walk(tree):
            if id(node) in reported_nodes:
                continue
            if isinstance(node, ast.Import):
                for alias in node.names:
                    if _is_dev_module(alias.name):
                        errors.append(f"{rel}:{node.lineno}: shipped module imports dev-only '{alias.name}'")
            elif isinstance(node, ast.ImportFrom):
                for target in _resolve_import_from(rel, node):
                    if _is_dev_module(target):
                        errors.append(f"{rel}:{node.lineno}: shipped module imports from dev-only '{target}'")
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
                    bool(h.body)
                    and isinstance(h.body[-1], ast.Raise)
                    and h.body[-1].exc is None
                )
                catches_all = h.type is None or "Exception" in names or "BaseException" in names
                if "Mismatch" in names and is_reraise:
                    saw_mismatch = True
                if "ToolError" in names and is_reraise:
                    saw_tool_reraise = True
                if catches_all and saw_tool_reraise and not saw_mismatch:
                    errors.append(
                        f"{rel}:{h.lineno}: `except ToolError: raise` before broad `except` "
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
