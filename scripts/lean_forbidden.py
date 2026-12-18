#!/usr/bin/env python3
"""Fail when the Lean sources use a construct that could make a proof or a verdict untrusted.

`#print axioms` (the axiom audit) catches `sorry` and `native_decide` in the theorems it is run
on. This scan covers every file, whether or not a theorem of it is audited, and the constructs
an axiom audit does not see: code the kernel never checks (`implemented_by`, `extern`,
`unsafe`), switches that skip checks, and new axioms. Comments, doc comments and strings are
removed before the scan, so prose may name these words.

Usage: scripts/lean_forbidden.py [LEAN_DIR]   (default: lean/ next to this script's parent)
Exit 0 when clean, 1 with one line per use otherwise.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

# word -> why it is forbidden
FORBIDDEN = {
    "sorry": "an unproved goal",
    "admit": "an unproved goal",
    "native_decide": "trusts the compiler (Lean.ofReduceBool)",
    "ofReduceBool": "trusts the compiler",
    "ofReduceNat": "trusts the compiler",
    "trustCompiler": "trusts the compiler",
    "axiom": "a new axiom (only propext, Classical.choice and Quot.sound are allowed)",
    "bv_decide": "kept out of library theorems; runtime SAT answers go through LRAT checking",
    "implemented_by": "runs code the kernel never checked in place of the definition",
    "extern": "runs foreign code in place of the definition",
    "unsafe": "unchecked code",
    "skipKernelTC": "skips the kernel's type check",
    "addDeclWithoutChecking": "adds a declaration bypassing the kernel type checker",
    "debug": "a debug option can skip checks",
}
WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*")


def strip(text: str) -> str:
    """Text with comments, doc comments and string/char literals blanked (newlines kept)."""
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        c = text[i]
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif c == '"':
            # For interpolated strings (`s!"... {expr} ..."`), blank literal text while keeping
            # interpolated `{...}` expressions intact so forbidden tokens inside them are scanned.
            interp = i >= 2 and text[i - 2:i] == 's!'
            j = i + 1
            if not interp:
                while j < n and text[j] != '"':
                    j += 2 if text[j] == "\\" else 1
                j = min(j + 1, n)
                out.append("".join("\n" if ch == "\n" else " " for ch in text[i:j]))
                i = j
            else:
                out.append(" ")
                brace = 0
                in_inner_str = False
                while j < n:
                    ch = text[j]
                    if brace == 0:
                        if ch == "\\":
                            out.append("  " if j + 1 < n and text[j + 1] != "\n" else " \n")
                            j += 2
                        elif ch == '"':
                            out.append(" ")
                            j += 1
                            break
                        elif ch == "{":
                            brace = 1
                            out.append("{")
                            j += 1
                        else:
                            out.append("\n" if ch == "\n" else " ")
                            j += 1
                    else:
                        if in_inner_str:
                            if ch == "\\":
                                out.append("  " if j + 1 < n and text[j + 1] != "\n" else " \n")
                                j += 2
                            elif ch == '"':
                                in_inner_str = False
                                out.append(" ")
                                j += 1
                            else:
                                out.append("\n" if ch == "\n" else " ")
                                j += 1
                        elif ch == '"':
                            in_inner_str = True
                            out.append(" ")
                            j += 1
                        elif ch == "{":
                            brace += 1
                            out.append("{")
                            j += 1
                        elif ch == "}":
                            brace -= 1
                            out.append("}")
                            j += 1
                        else:
                            out.append(ch)
                            j += 1
                i = j
        elif c == "'" and i + 2 < n and (text[i + 2] == "'" or text[i + 1] == "\\"):
            j = text.find("'", i + 2 if text[i + 1] != "\\" else i + 3)
            j = n if j < 0 else j + 1
            out.append(" " * (j - i))
            i = j
        else:
            out.append(c)
            i += 1
    return "".join(out)


def scan(root: Path) -> list[str]:
    bad: list[str] = []
    for path in sorted(root.rglob("*.lean")):
        if ".lake" in path.parts:
            continue
        code = strip(path.read_text(encoding="utf-8"))
        for lineno, line in enumerate(code.splitlines(), 1):
            for m in WORD.finditer(line):
                w = m.group(0)
                # `debug` only as an option name (`set_option debug.…`); `axiom` only as a keyword
                if w == "debug" and not line[m.end():].startswith("."):
                    continue
                if w in FORBIDDEN:
                    rel = path.relative_to(root.parent)
                    bad.append(f"{rel}:{lineno}: `{w}`: {FORBIDDEN[w]}")
    lakefile = root / "lakefile.toml"
    if lakefile.is_file():
        for lineno, raw in enumerate(lakefile.read_text(encoding="utf-8").splitlines(), 1):
            line = raw.split("#", 1)[0]
            for m in WORD.finditer(line):
                w = m.group(0)
                if w == "debug" and not line[m.end():].startswith("."):
                    continue
                if w in FORBIDDEN:
                    rel = lakefile.relative_to(root.parent)
                    bad.append(f"{rel}:{lineno}: `{w}`: {FORBIDDEN[w]}")
    return bad


def main(argv: list[str]) -> int:
    root = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parent.parent / "lean"
    if not root.is_dir():
        print(f"no Lean directory at {root}", file=sys.stderr)
        return 2
    bad = scan(root)
    for b in bad:
        print(b)
    if bad:
        print(f"{len(bad)} forbidden use(s) in {root}", file=sys.stderr)
        return 1
    print(f"clean: {sum(1 for p in root.rglob('*.lean') if '.lake' not in p.parts)} Lean files")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
