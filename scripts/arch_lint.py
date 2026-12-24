#!/usr/bin/env python3
"""Architecture & packaging boundary linter for AIRLean (run by scripts/preflight.sh).

Enforces four repository invariants:
1. Lean `partial def` ratchet: total `partial def ` declarations under `lean/AIRLean/` must not
   exceed `MAX_PARTIAL_DEFS` (0).
2. Wheel packaging boundary: shipped modules under `airlean/` (outside `dev/`, `fuzz/`, `hunt/`,
   `targets/`) must not import dev-only packages at module top level, and only allowlisted
   checkout-guarded entrypoints (`airlean/cli/dev.py`, `airlean/tools/selftest.py`) may import them
   inside functions.
3. No swallowed Lean `Mismatch`: any `try` block in shipped `airlean/` modules that explicitly
   re-raises `ToolError` before `except Exception:` must also re-raise `Mismatch`.
4. No-wildcard closed Lean inductive classifiers (`--no-wildcard`): critical closed inductive
   classifiers (e.g. `Verdict/Assumptions.lean`, `Verdict/StopReasons.lean`, `Rec/Cert.lean`,
   `Verdict/KernelIdentity.lean`, `Verdict/Select.lean`) must enumerate every constructor explicitly
   with zero wildcard `_` match arms, and `Verdict/Seal.lean`'s `allowed` dispatcher must fail
   closed (`| _ => []`).
"""
from __future__ import annotations

import ast
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MAX_PARTIAL_DEFS = 0
DEV_ONLY_PACKAGES = ("airlean.dev", "airlean.fuzz", "airlean.hunt", "airlean.targets")
DEV_ONLY_DIRS = ("dev", "fuzz", "hunt", "targets")
DEV_IMPORT_ALLOWLIST = {
    "airlean/cli/dev.py",
    "airlean/tools/selftest.py",
}
_PARTIAL_RE = re.compile(r"\bpartial\s+def\b")

# (relative Lean path, closed inductive name, classifier def name)
NO_WILDCARD_CLASSIFIERS: tuple[tuple[str, str, str], ...] = (
    ("lean/AIRLean/Verdict/Assumptions.lean", "AssumptionCategory", "AssumptionCategory.toString"),
    ("lean/AIRLean/Verdict/Assumptions.lean", "TriggerState", "TriggerState.toJson"),
    ("lean/AIRLean/Verdict/StopReasons.lean", "StopReason", "StopReason.code"),
    ("lean/AIRLean/Verdict/StopReasons.lean", "CheckStatus", "CheckStatus.toString"),
    ("lean/AIRLean/Verdict/KernelIdentity.lean", "Outcome", "Outcome.name"),
    ("lean/AIRLean/Verdict/Select.lean", "Outcome", "Outcome.str"),
    ("lean/AIRLean/Rec/Cert.lean", "Verdict", "Verdict.text"),
    ("lean/AIRLean/Rec/Cert.lean", "Verdict", "Verdict.exit"),
)

# (relative Lean path, open-domain dispatcher def name, required fail-closed wildcard RHS)
FAIL_CLOSED_DISPATCHERS: tuple[tuple[str, str, str], ...] = (
    ("lean/AIRLean/Verdict/Seal.lean", "allowed", "[]"),
)

_DECL_BOUNDARY = (
    r"(?=^(?:def|private\s+def|protected\s+def|theorem|lemma|structure|inductive|"
    r"abbrev|instance|open|namespace|end|section|mutual)\b|\Z)"
)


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


def _lean_inductive_ctors(cleaned: str, name: str) -> list[str] | None:
    """Return constructor names declared in `inductive <name> where ...`, or None if missing."""
    m = re.search(rf"^inductive\s+{re.escape(name)}\b.*?\bwhere\b\n(.*?){_DECL_BOUNDARY}", cleaned, re.M | re.S)
    if not m:
        return None
    body = m.group(1)
    ctors: list[str] = []
    for line in body.splitlines():
        s = line.strip()
        if s.startswith("deriving "):
            break
        cm = re.match(r"^\|\s*([A-Za-z_][A-Za-z0-9_']*)\b", s)
        if cm:
            ctors.append(cm.group(1))
    return ctors


def _lean_def_body(cleaned: str, name: str) -> str | None:
    """Return the full text of `def <name> ...` up to the next top-level declaration."""
    m = re.search(rf"^(?:private\s+|protected\s+)?def\s+{re.escape(name)}\b.*?{_DECL_BOUNDARY}", cleaned, re.M | re.S)
    return m.group(0) if m else None


def _lean_match_arms(body: str) -> list[tuple[str, str]]:
    """Extract `(lhs_patterns, rhs)` pairs for match arms in a Lean definition body.
    Handles both multi-line arms (`| .a => ...`) and single-line multi-arm definitions
    (`| .a => ... | .b => ...`)."""
    arms: list[tuple[str, str]] = []
    # Tokenize on `|` markers that begin match arms, keeping `=>` splits intact.
    flat = re.sub(r"\s+", " ", body).strip()
    parts = re.split(r"(?:^|\s)\|\s+", flat)
    for chunk in parts[1:]:
        if "=>" not in chunk:
            # Multi-pattern alternative `| .a | .b => rhs`: keep lhs for pattern checking.
            arms.append((chunk.strip(), ""))
            continue
        lhs, rhs = chunk.split("=>", 1)
        arms.append((lhs.strip(), rhs.strip()))
    return arms


def _is_wildcard_pattern(pat: str) -> bool:
    """True if a single pattern alternative is a bare wildcard `_`."""
    for alt in re.split(r"\s+\|\s+", pat):
        fields = [f.strip() for f in alt.split(",")]
        if any(f == "_" for f in fields):
            return True
    return False


def _check_no_wildcard_classifiers(root: Path) -> list[str]:
    """Ensure critical closed Lean inductive classifiers have zero wildcard arms and cover
    every constructor explicitly, and critical open-string dispatchers fail closed."""
    errors: list[str] = []
    cache: dict[str, str] = {}

    def load(rel: str) -> str | None:
        if rel not in cache:
            p = root / rel
            if not p.is_file():
                errors.append(f"{rel}: missing file for --no-wildcard check")
                return None
            cache[rel] = _strip_lean_comments(p.read_text(encoding="utf-8"))
        return cache[rel]

    for rel, ind_name, def_name in NO_WILDCARD_CLASSIFIERS:
        cleaned = load(rel)
        if cleaned is None:
            continue
        ctors = _lean_inductive_ctors(cleaned, ind_name)
        if not ctors:
            errors.append(f"{rel}: inductive `{ind_name}` not found or has no constructors")
            continue
        body = _lean_def_body(cleaned, def_name)
        if body is None:
            errors.append(f"{rel}: classifier `def {def_name}` not found")
            continue
        arms = _lean_match_arms(body)
        if not arms:
            errors.append(f"{rel}: classifier `def {def_name}` has no match arms")
            continue
        for lhs, _rhs in arms:
            if _is_wildcard_pattern(lhs):
                errors.append(f"{rel}: `def {def_name}` has forbidden wildcard arm `| {lhs} => ...`")
        all_lhs = " ".join(lhs for lhs, _ in arms)
        for c in ctors:
            if not re.search(rf"(?:\.|{re.escape(ind_name)}\.){re.escape(c)}\b", all_lhs):
                errors.append(f"{rel}: `def {def_name}` omits explicit arm for `{ind_name}.{c}`")

    for rel, def_name, expected_rhs in FAIL_CLOSED_DISPATCHERS:
        cleaned = load(rel)
        if cleaned is None:
            continue
        body = _lean_def_body(cleaned, def_name)
        if body is None:
            errors.append(f"{rel}: dispatcher `def {def_name}` not found")
            continue
        arms = _lean_match_arms(body)
        wildcard_rhs = [rhs for lhs, rhs in arms if _is_wildcard_pattern(lhs)]
        if not wildcard_rhs:
            errors.append(f"{rel}: `def {def_name}` lacks fail-closed wildcard arm `| _ => {expected_rhs}`")
        for rhs in wildcard_rhs:
            if rhs != expected_rhs:
                errors.append(
                    f"{rel}: `def {def_name}` wildcard arm returns `{rhs}` (expected fail-closed `{expected_rhs}`)"
                )

    return errors


def check_all(root: Path = ROOT) -> list[str]:
    return (
        _check_partial_def_ratchet(root)
        + _check_wheel_import_boundary(root)
        + _check_toolerror_mismatch_pairs(root)
        + _check_no_wildcard_classifiers(root)
    )


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if args == ["--no-wildcard"]:
        errs = _check_no_wildcard_classifiers(ROOT)
        label = "arch_lint (--no-wildcard)"
    elif not args:
        errs = check_all()
        label = "arch_lint"
    else:
        print(f"usage: {Path(sys.argv[0]).name} [--no-wildcard]", file=sys.stderr)
        return 2
    if errs:
        for e in errs:
            print(f"{label}: FAIL: {e}", file=sys.stderr)
        return 1
    print(f"{label}: clean")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
