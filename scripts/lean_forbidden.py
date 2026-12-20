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

try:
    import tomllib
except ImportError:  # Python < 3.11 (e.g. /usr/bin/python3)
    tomllib = None  # type: ignore[assignment]

# word -> why it is forbidden
FORBIDDEN = {
    "sorry": "an unproved goal",
    "sorryAx": "direct sorry axiom",
    "mkSorry": "synthesizes sorry",
    "byAsSorry": "turns failed tactics into sorry",
    "admit": "an unproved goal",
    "admitGoal": "admits a goal",
    "native_decide": "trusts the compiler (Lean.ofReduceBool)",
    "ofReduceBool": "trusts the compiler",
    "ofReduceNat": "trusts the compiler",
    "trustCompiler": "trusts the compiler",
    "axiom": "a new axiom (only propext, Classical.choice and Quot.sound are allowed)",
    "axiomDecl": "adds an axiom declaration",
    "addDecl": "adds a declaration directly to the environment",
    "addAndCompile": "adds and compiles a declaration directly in the environment",
    "bv_decide": "kept out of library theorems; runtime SAT answers go through LRAT checking",
    "csimp": "replaces code at runtime without kernel-level definitional equality",
    "implemented_by": "runs code the kernel never checked in place of the definition",
    "extern": "runs foreign code in place of the definition",
    "unsafe": "unchecked code",
    "skipKernelTC": "skips the kernel's type check",
    "addDeclWithoutChecking": "adds a declaration bypassing the kernel type checker",
    "debug": "a debug option can skip checks",
}
WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*")
_INTERP_PREFIX = re.compile(
    r"(?:(?:^|[^A-Za-z0-9_'])([smf]!|throwError|logInfo|logWarning|logError|dbg_trace)"
    r"|trace\s*\[[^\]]*\])\s*$"
)


def _forbidden_reason(w: str) -> str | None:
    if w in FORBIDDEN:
        return FORBIDDEN[w]
    if w.startswith("ofReduce"):
        return "trusts the compiler (ofReduce*)"
    return None


def _is_raw_string_start(text: str, i: int) -> int | None:
    """If `text[i:]` starts a Lean raw string `r"..."` or `r#*"..."#*`, return the number of `#`s."""
    if text[i] != "r":
        return None
    if i > 0 and (text[i - 1].isalnum() or text[i - 1] in "_'"):
        return None
    j = i + 1
    n = len(text)
    while j < n and text[j] == "#":
        j += 1
    if j < n and text[j] == '"':
        return j - (i + 1)
    return None


def strip(text: str) -> str:
    """Text with comments, doc comments and string/char literals blanked (newlines kept).
    Interpolated `{...}` blocks inside strings are preserved so forbidden tokens inside
    `s!`, `m!`, `f!`, `throwError`, `logInfo`, or `trace[...]` strings are still scanned."""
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
        elif (hashes := _is_raw_string_start(text, i)) is not None:
            # Raw string literal r#*"..."#*: backslashes are literal, not escapes.
            closing = '"' + ("#" * hashes)
            start_body = i + 1 + hashes + 1
            end = text.find(closing, start_body)
            j = n if end < 0 else end + len(closing)
            out.append("".join("\n" if ch == "\n" else " " for ch in text[i:j]))
            i = j
        elif c == '"':
            # Only treat `{...}` as interpolation in interpolated strings (`s!`, `m!`, `f!`,
            # `throwError`, `logInfo`, `trace[...]`, ...); a plain `"{"` literal must never flip
            # scanner state and hide subsequent code.
            interp = bool(_INTERP_PREFIX.search(text[max(0, i - 64):i]))
            if not interp:
                j = i + 1
                while j < n and text[j] != '"':
                    j += 2 if text[j] == "\\" else 1
                j = min(j + 1, n)
                out.append("".join("\n" if ch == "\n" else " " for ch in text[i:j]))
                i = j
                continue
            out.append(" ")
            j = i + 1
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


def _scan_text(text: str, rel: Path, lineno: int | None = None) -> list[str]:
    bad: list[str] = []
    for idx, line in enumerate(text.splitlines(), 1):
        ln = lineno if lineno is not None else idx
        for m in WORD.finditer(line):
            w = m.group(0)
            # `debug` only as an option name (`set_option debug.…`, `«debug».…`, `-Ddebug.…`)
            rest = line[m.end():].lstrip("»")
            if w == "debug" and not rest.startswith("."):
                continue
            reason = _forbidden_reason(w)
            if reason is not None:
                bad.append(f"{rel}:{ln}: `{w}`: {reason}")
    return bad


def _iter_toml_strings(obj):
    if isinstance(obj, str):
        yield obj
    elif isinstance(obj, dict):
        for k, v in obj.items():
            if isinstance(k, str):
                yield k
            yield from _iter_toml_strings(v)
    elif isinstance(obj, list):
        for item in obj:
            yield from _iter_toml_strings(item)


def _strip_toml_comments(raw: str) -> str:
    """Strip TOML `#` comments outside quoted strings (fallback when tomllib is absent)."""
    out: list[str] = []
    for line in raw.splitlines():
        in_str: str | None = None
        esc = False
        cut = len(line)
        for i, ch in enumerate(line):
            if in_str is not None:
                if in_str == '"' and esc:
                    esc = False
                elif in_str == '"' and ch == "\\":
                    esc = True
                elif ch == in_str:
                    in_str = None
            else:
                if ch in ('"', "'"):
                    in_str = ch
                elif ch == "#":
                    cut = i
                    break
        out.append(line[:cut])
    return "\n".join(out)


def _normalize_lake_arg(text: str) -> str:
    """Strip `-D` CLI option prefix so `-DtrustCompiler=1` and `-Ddebug.foo=true` are scanned."""
    return re.sub(r"(?:^|(?<=[\s\"']))-D(?=[A-Za-z_«])", " ", text)


def _find_toml_lineno(raw_toml: str, value: str) -> int:
    """Return 1-based line number where `value` (or a line of it) appears in `raw_toml`, else 1."""
    needle = value.strip()
    if needle:
        for idx, line in enumerate(raw_toml.splitlines(), 1):
            if needle in line:
                return idx
    return 1


def scan(root: Path) -> list[str]:
    bad: list[str] = []
    for path in sorted(root.rglob("*.lean")):
        if ".lake" in path.parts:
            continue
        code = strip(path.read_text(encoding="utf-8"))
        bad.extend(_scan_text(code, path.relative_to(root.parent)))
    lakefile = root / "lakefile.toml"
    if lakefile.is_file():
        rel = lakefile.relative_to(root.parent)
        raw_toml = lakefile.read_text(encoding="utf-8")
        if tomllib is not None:
            try:
                parsed = tomllib.loads(raw_toml)
            except tomllib.TOMLDecodeError as exc:
                bad.append(f"{rel}:1: invalid TOML: {exc}")
            else:
                for s in _iter_toml_strings(parsed):
                    hits = _scan_text(_normalize_lake_arg(s), rel, lineno=_find_toml_lineno(raw_toml, s))
                    bad.extend(hits)
        else:
            bad.extend(_scan_text(_normalize_lake_arg(_strip_toml_comments(raw_toml)), rel))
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
