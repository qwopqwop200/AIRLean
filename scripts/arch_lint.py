#!/usr/bin/env python3
"""Lean architecture linter (run by scripts/preflight.sh).

Enforces two invariants:
1. Zero `partial def` declarations under `lean/AIRLean/` (`MAX_PARTIAL_DEFS = 0`).
2. Closed Lean inductive classifiers enumerate every constructor explicitly with zero wildcard `_`
   match arms, and `Verdict/Seal.lean`'s `allowed` dispatcher fails closed (`| _ => []`).
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MAX_PARTIAL_DEFS = 0
_PARTIAL_RE = re.compile(r"\bpartial\s+def\b")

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
FAIL_CLOSED_DISPATCHERS: tuple[tuple[str, str, str], ...] = (
    ("lean/AIRLean/Verdict/Seal.lean", "allowed", "[]"),
)
_DECL_BOUNDARY = (
    r"(?=^(?:def|private\s+def|protected\s+def|theorem|lemma|structure|inductive|"
    r"abbrev|instance|open|namespace|end|section|mutual)\b|\Z)"
)


_ARCH_JUMP = re.compile(r'/-|--|"')
_ARCH_COMMENT_JUMP = re.compile(r'/-|-/')
_ARCH_STR_END = re.compile(r'[^"\\]+|\\.|"')


def _strip_lean_comments(text: str) -> str:
    out: list[str] = []
    i, n = 0, len(text)
    while i < n:
        m = _ARCH_JUMP.search(text, i)
        if m is None:
            out.append(text[i:])
            break
        if m.start() > i:
            out.append(text[i : m.start()])
        i = m.start()
        tok = m.group(0)
        if tok == "/-":
            depth, start, i = 1, i, i + 2
            while i < n and depth:
                cm = _ARCH_COMMENT_JUMP.search(text, i)
                if cm is None:
                    i = n
                    break
                depth += 1 if cm.group(0) == "/-" else -1
                i = cm.end()
            nl = text.count("\n", start, i)
            if nl:
                out.append("\n" * nl)
        elif tok == "--":
            j = text.find("\n", i)
            i = n if j < 0 else j
        else:  # tok == '"'
            j = i + 1
            while j < n:
                sm = _ARCH_STR_END.match(text, j)
                if sm is None:
                    j += 1
                    continue
                j = sm.end()
                if sm.group(0) == '"':
                    break
            out.append(text[i:j])
            i = j
    return "".join(out)


def _check_partial_def_ratchet(root: Path) -> list[str]:
    count = 0
    for p in sorted((root / "lean" / "AIRLean").rglob("*.lean")):
        raw = p.read_text(encoding="utf-8")
        if "partial" not in raw:
            continue
        count += len(_PARTIAL_RE.findall(_strip_lean_comments(raw)))
    return [f"lean/AIRLean partial def count {count} exceeds {MAX_PARTIAL_DEFS}"] if count > MAX_PARTIAL_DEFS else []


def _lean_inductive_ctors(cleaned: str, name: str) -> list[str] | None:
    m = re.search(rf"^inductive\s+{re.escape(name)}\b.*?\bwhere\b\n(.*?){_DECL_BOUNDARY}", cleaned, re.M | re.S)
    if not m:
        return None
    ctors: list[str] = []
    for line in m.group(1).splitlines():
        s = line.strip()
        if s.startswith("deriving "):
            break
        if cm := re.match(r"^\|\s*([A-Za-z_][A-Za-z0-9_']*)\b", s):
            ctors.append(cm.group(1))
    return ctors


def _lean_def_body(cleaned: str, name: str) -> str | None:
    m = re.search(
        rf"^(?:@\[[^\]]*\]\s+)*(?:private\s+|protected\s+)?def\s+{re.escape(name)}\b.*?{_DECL_BOUNDARY}",
        cleaned,
        re.M | re.S,
    )
    return m.group(0) if m else None


def _lean_match_arms(body: str) -> list[tuple[str, str]]:
    flat = re.sub(r"\s+", " ", body).strip()
    arms: list[tuple[str, str]] = []
    for chunk in re.split(r"(?:^|\s)\|\s+", flat)[1:]:
        lhs, rhs = chunk.split("=>", 1) if "=>" in chunk else (chunk, "")
        arms.append((lhs.strip(), rhs.strip()))
    return arms


def _is_wildcard(pat: str) -> bool:
    return any(f.strip() == "_" for alt in re.split(r"\s+\|\s+", pat) for f in alt.split(","))


def _check_no_wildcard_classifiers(root: Path) -> list[str]:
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
        if (cleaned := load(rel)) is None:
            continue
        ctors = _lean_inductive_ctors(cleaned, ind_name)
        body = _lean_def_body(cleaned, def_name)
        arms = _lean_match_arms(body) if body else []
        if not ctors or not arms:
            errors.append(f"{rel}: missing inductive `{ind_name}` or classifier `def {def_name}`")
            continue
        for lhs, _ in arms:
            if _is_wildcard(lhs):
                errors.append(f"{rel}: `def {def_name}` has forbidden wildcard arm `| {lhs} => ...`")
        all_lhs = " ".join(lhs for lhs, _ in arms)
        for c in ctors:
            if not re.search(rf"(?:\.|{re.escape(ind_name)}\.){re.escape(c)}\b", all_lhs):
                errors.append(f"{rel}: `def {def_name}` omits explicit arm for `{ind_name}.{c}`")

    for rel, def_name, expected_rhs in FAIL_CLOSED_DISPATCHERS:
        if (cleaned := load(rel)) is None:
            continue
        body = _lean_def_body(cleaned, def_name)
        arms = _lean_match_arms(body) if body else []
        wild = [rhs for lhs, rhs in arms if _is_wildcard(lhs)]
        if not wild or any(r != expected_rhs for r in wild):
            errors.append(f"{rel}: `def {def_name}` must fail closed with `| _ => {expected_rhs}`")
    return errors


def check_all(root: Path = ROOT) -> list[str]:
    return _check_partial_def_ratchet(root) + _check_no_wildcard_classifiers(root)


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if args == ["--no-wildcard"]:
        errs, label = _check_no_wildcard_classifiers(ROOT), "arch_lint (--no-wildcard)"
    elif not args:
        errs, label = check_all(), "arch_lint"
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
