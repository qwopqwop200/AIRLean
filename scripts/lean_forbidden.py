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

import os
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
    r"(?:(?:^|[^A-Za-z0-9_'])(?:[smf]!|println!|reportIssue!|reportDbgIssue!|reportEMatchIssue!"
    r"|throwError|logInfo|logWarning|logError|dbg_trace)"
    r"|(?:^|[^A-Za-z0-9_'])(?:(?:Macro\.)?trace|trace_goal)\s*\[[^\]]*\])\s*$"
)
_INTERP_1ARG_MACROS = frozenset({
    "throwErrorAt",
    "throwNamedError",
    "logInfoAt",
    "logWarningAt",
    "logErrorAt",
    "logNamedError",
    "logNamedWarning",
})
_INTERP_2ARG_MACROS = frozenset({
    "throwNamedErrorAt",
    "logNamedErrorAt",
    "logNamedWarningAt",
})
_FORBIDDEN_WORD_RE = re.compile(
    r"(?<![A-Za-z0-9_'])("
    + "|".join(sorted((re.escape(k) for k in FORBIDDEN), key=len, reverse=True))
    + r"|ofReduce[A-Za-z0-9_'!?]*)(?![A-Za-z0-9_'!?])"
)
# Fast literal pre-filter: `strip()` only blanks comments/strings with spaces/newlines, so any
# match of `_FORBIDDEN_WORD_RE` in stripped code must contain one of these exact substrings.
_FAST_NEEDLES = tuple(sorted((*FORBIDDEN.keys(), "ofReduce"), key=len, reverse=True))
_CODE_JUMP = re.compile(r'/-|--|«|"|\'')
_CODE_JUMP_BRACE = re.compile(r'/-|--|«|"|\'|\{|\}')
_COMMENT_JUMP = re.compile(r'/-|-/')
_PLAIN_STR_END = re.compile(r'[^"\\]+|\\.|"')
_TRAILING_ATOM_RE = re.compile(r"(?:^|(?<=[\s(\[{,;:]))(?:`+[A-Za-z0-9_'.«»!?]+|[A-Za-z0-9_'.«»!?]+)$")
_TRAILING_MACRO_RE = re.compile(r"(?:^|[^A-Za-z0-9_'])([A-Za-z_][A-Za-z0-9_']*)$")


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


def _char_literal_end(text: str, i: int) -> int | None:
    """If `text[i:]` starts a Lean char literal `'x'` or `'\\...'`, return index past closing `'`."""
    n = len(text)
    if text[i] != "'" or i + 2 >= n:
        return None
    if i > 0 and (text[i - 1].isalnum() or text[i - 1] in "_'"):
        return None
    if text[i + 1] == "\\":
        if i + 3 >= n:
            return None
        nl = text.find("\n", i + 2)
        end = text.find("'", i + 3, nl if nl >= 0 else n)
        return None if end < 0 else end + 1
    if text[i + 1] not in ("\n", "'") and text[i + 2] == "'":
        return i + 3
    return None


def _peel_lean_arg(s: str) -> str | None:
    """Peel one trailing Lean expression argument (parenthesized/bracketed or atomic token) from `s`."""
    s = s.rstrip()
    if not s:
        return None
    if s[-1] in (")", "]"):
        close_ch = s[-1]
        open_ch = "(" if close_ch == ")" else "["
        depth = 0
        for pos in range(len(s) - 1, -1, -1):
            if s[pos] == close_ch:
                depth += 1
            elif s[pos] == open_ch:
                depth -= 1
                if depth == 0:
                    return s[:pos].rstrip()
        return None
    m = _TRAILING_ATOM_RE.search(s)
    if m:
        return s[: m.start()].rstrip()
    return None


def _trailing_macro_name(s: str) -> str | None:
    m = _TRAILING_MACRO_RE.search(s)
    return m.group(1) if m else None


def _preceded_by_interp_prefix(out: list[str]) -> bool:
    """Return True if stripped output before `"` ends with an interpolation prefix (including
    macros taking 1–2 intervening arguments before the interpolated string), ignoring any
    amount of intervening whitespace or blanked comments."""
    idx = len(out) - 1
    while idx >= 0 and not out[idx].strip():
        idx -= 1
    if idx < 0:
        return False

    limit = 4096 if out[idx].rstrip().endswith("]") else 512
    chunks: list[str] = []
    non_ws = 0
    while idx >= 0 and non_ws < limit:
        part = out[idx]
        stripped = part.strip()
        if stripped:
            chunks.append(part)
            non_ws += len(stripped)
        elif chunks and not chunks[-1][:1].isspace():
            chunks.append(" ")
        idx -= 1

    tail = "".join(reversed(chunks)).rstrip()
    if not tail:
        return False
    if _INTERP_PREFIX.search(tail):
        return True
    rem1 = _peel_lean_arg(tail)
    if rem1:
        if _trailing_macro_name(rem1) in _INTERP_1ARG_MACROS:
            return True
        rem2 = _peel_lean_arg(rem1)
        if rem2 and _trailing_macro_name(rem2) in _INTERP_2ARG_MACROS:
            return True
    return False


def _strip_interp_string(text: str, i: int, out: list[str]) -> int:
    """Blank literal text of an interpolated string starting at `text[i] == '"'`,
    preserving Lean code inside `{...}` interpolations."""
    n = len(text)
    out.append(" ")
    j = i + 1
    while j < n:
        ch = text[j]
        if ch == "\\":
            out.append("  " if j + 1 < n and text[j + 1] != "\n" else " \n")
            j += 2
        elif ch == '"':
            out.append(" ")
            j += 1
            break
        elif ch == "{":
            out.append("{")
            j = _strip_code(text, j + 1, out, stop_at_close_brace=True)
        else:
            out.append("\n" if ch == "\n" else " ")
            j += 1
    return j


def _blank_keep_newlines(s: str) -> str:
    if "\n" not in s:
        return " " * len(s)
    return "\n".join(" " * len(part) for part in s.split("\n"))


def _strip_code(text: str, i: int, out: list[str], *, stop_at_close_brace: bool = False) -> int:
    """Scan Lean code from `i`, blanking comments/strings/chars while preserving code.
    When `stop_at_close_brace` is True, stops after consuming the matching `}`."""
    n = len(text)
    brace = 1 if stop_at_close_brace else 0
    jump_re = _CODE_JUMP_BRACE if stop_at_close_brace else _CODE_JUMP
    while i < n:
        m = jump_re.search(text, i)
        if m is None:
            out.append(text[i:])
            return n
        pos = m.start()
        if pos > i:
            out.append(text[i:pos])
        i = pos
        tok = m.group(0)
        if tok == "/-":
            depth = 1
            start = i
            i += 2
            while i < n and depth:
                cm = _COMMENT_JUMP.search(text, i)
                if cm is None:
                    i = n
                    break
                depth += 1 if cm.group(0) == "/-" else -1
                i = cm.end()
            out.append(_blank_keep_newlines(text[start:i]))
        elif tok == "--":
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif tok == "«":
            end = text.find("»", i + 1)
            j = n if end < 0 else end + 1
            out.append(text[i:j])
            i = j
        elif tok == '"':
            # Check if preceded immediately by a raw-string opener `r#*` (e.g. `r"`, `r#"`)
            raw_hashes: int | None = None
            k = i - 1
            while k >= 0 and text[k] == "#":
                k -= 1
            if k >= 0 and text[k] == "r" and (k == 0 or not (text[k - 1].isalnum() or text[k - 1] in "_'")):
                raw_hashes = i - 1 - k
            if raw_hashes is not None:
                # Trim the `r#*` already appended to `out[-1]` and blank the full raw string.
                prefix_len = 1 + raw_hashes
                if out and len(out[-1]) >= prefix_len:
                    out[-1] = out[-1][:-prefix_len]
                closing = '"' + ("#" * raw_hashes)
                end = text.find(closing, i + 1)
                j = n if end < 0 else end + len(closing)
                out.append(_blank_keep_newlines(text[k:j]))
                i = j
            else:
                # Find the plain-string extent first; if there is no `{` before the closing `"`,
                # an interpolated string would blank the exact same span, so skip the expensive
                # prefix check completely.
                j = i + 1
                while j < n:
                    sm = _PLAIN_STR_END.match(text, j)
                    if sm is None:
                        j += 1
                        continue
                    j = sm.end()
                    if sm.group(0) == '"':
                        break
                if "{" in text[i:j] and _preceded_by_interp_prefix(out):
                    i = _strip_interp_string(text, i, out)
                else:
                    out.append(_blank_keep_newlines(text[i:j]))
                    i = j
        elif tok == "'":
            if (char_end := _char_literal_end(text, i)) is not None:
                out.append(" " * (char_end - i))
                i = char_end
            else:
                out.append("'")
                i += 1
        elif tok == "{":
            brace += 1
            out.append("{")
            i += 1
        else:  # tok == "}"
            brace -= 1
            out.append("}")
            i += 1
            if brace == 0:
                return i
    return i


def strip(text: str) -> str:
    """Text with comments, doc comments and string/char literals blanked (newlines kept).
    Interpolated `{...}` blocks inside strings are preserved so forbidden tokens inside
    `s!`, `m!`, `f!`, `throwError`, `logInfo`, or `trace[...]` strings are still scanned."""
    out: list[str] = []
    _strip_code(text, 0, out)
    return "".join(out)


def _scan_text(text: str, rel: Path, lineno: int | None = None) -> list[str]:
    if not any(tok in text for tok in _FAST_NEEDLES):
        return []
    bad: list[str] = []
    for m in _FORBIDDEN_WORD_RE.finditer(text):
        w = m.group(1)
        if w == "debug":
            # `debug` only as an option name (`set_option debug.…`, `«debug».…`, `-Ddebug.…`)
            pos = m.end()
            while pos < len(text) and text[pos] == "»":
                pos += 1
            if pos >= len(text) or text[pos] != ".":
                continue
        reason = _forbidden_reason(w)
        if reason is not None:
            ln = lineno if lineno is not None else text.count("\n", 0, m.start()) + 1
            bad.append(f"{rel}:{ln}: `{w}`: {reason}")
    return bad


def _iter_toml_strings(obj, path: tuple[str, ...] = ()):
    """Yield `(text_to_scan, line_hint)` for every string value and dotted key path in a TOML tree."""
    if isinstance(obj, str):
        yield obj, obj
    elif isinstance(obj, dict):
        if not obj and path:
            yield ".".join(path), path[-1]
        for k, v in obj.items():
            if isinstance(k, str):
                sub = (*path, k)
                if isinstance(v, dict) and v:
                    yield from _iter_toml_strings(v, sub)
                else:
                    yield ".".join(sub), k
                    yield from _iter_toml_strings(v, sub)
            else:
                yield from _iter_toml_strings(v, path)
    elif isinstance(obj, list):
        for item in obj:
            yield from _iter_toml_strings(item, ())


def _strip_toml_comments(raw: str) -> str:
    """Strip TOML `#` comments outside quoted strings (including multiline `\"\"\"`/`'''`)."""
    out: list[str] = []
    i = 0
    n = len(raw)
    state: str | None = None
    while i < n:
        ch = raw[i]
        if state is None:
            if raw.startswith('"""', i):
                state = '"""'
                out.append('"""')
                i += 3
            elif raw.startswith("'''", i):
                state = "'''"
                out.append("'''")
                i += 3
            elif ch in ('"', "'"):
                state = ch
                out.append(ch)
                i += 1
            elif ch == "#":
                while i < n and raw[i] != "\n":
                    i += 1
            else:
                out.append(ch)
                i += 1
        elif state == '"':
            if ch == "\\" and i + 1 < n and raw[i + 1] != "\n":
                out.append(raw[i : i + 2])
                i += 2
            else:
                out.append(ch)
                if ch in ('"', "\n"):
                    state = None
                i += 1
        elif state == "'":
            out.append(ch)
            if ch in ("'", "\n"):
                state = None
            i += 1
        elif state == '"""':
            if ch == "\\" and i + 1 < n:
                out.append(raw[i : i + 2])
                i += 2
            elif raw.startswith('"""', i):
                end = i + 3
                while end < n and raw[end] == '"' and end - i < 5:
                    end += 1
                out.append(raw[i:end])
                i = end
                state = None
            else:
                out.append(ch)
                i += 1
        else:  # state == "'''"
            if raw.startswith("'''", i):
                end = i + 3
                while end < n and raw[end] == "'" and end - i < 5:
                    end += 1
                out.append(raw[i:end])
                i = end
                state = None
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def _normalize_lake_arg(text: str) -> str:
    """Strip `-D` CLI option prefix so `-DtrustCompiler=1` and `-Ddebug.foo=true` are scanned."""
    return re.sub(r"(?:^|(?<=[\s\"']))-D(?=[A-Za-z_«])", " ", text)


def _find_toml_lineno(raw_toml: str, value: str, hint: str = "") -> int:
    """Return 1-based line number where `value` (or a suffix/hint of it) appears in `raw_toml`, else 1."""
    lines = raw_toml.splitlines()
    candidates: list[str] = []
    for raw in (value, hint):
        s = raw.strip()
        if s and s not in candidates:
            candidates.append(s)
    if "." in value:
        parts = value.split(".")
        for start in range(1, len(parts)):
            suffix = ".".join(parts[start:]).strip()
            if suffix and suffix not in candidates:
                candidates.append(suffix)
    for needle in candidates:
        for idx, line in enumerate(lines, 1):
            if needle in line:
                return idx
    return 1


def _iter_lean_files(root: Path) -> list[Path]:
    """Return sorted `.lean` files under `root`, pruning `.lake` build trees before descending."""
    out: list[Path] = []
    for dirpath, dirs, names in os.walk(root):
        dirs[:] = [d for d in sorted(dirs) if d != ".lake"]
        for name in sorted(names):
            if name.endswith(".lean"):
                out.append(Path(dirpath, name))
    return out


def scan(root: Path) -> list[str]:
    bad: list[str] = []
    for path in _iter_lean_files(root):
        raw = path.read_text(encoding="utf-8")
        # `strip()` only blanks comments/strings with spaces/newlines, so it can never synthesize
        # a forbidden token substring absent from `raw`.
        if not any(tok in raw for tok in _FAST_NEEDLES):
            continue
        code = strip(raw)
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
                for s, hint in _iter_toml_strings(parsed):
                    hits = _scan_text(_normalize_lake_arg(s), rel, lineno=_find_toml_lineno(raw_toml, s, hint))
                    bad.extend(hits)
        else:
            bad.extend(_scan_text(_normalize_lake_arg(_strip_toml_comments(raw_toml)), rel))
    return bad


def main(argv: list[str]) -> int:
    root = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parent.parent / "lean"
    if not root.is_dir():
        print(f"no Lean directory at {root}", file=sys.stderr)
        return 2
    files = _iter_lean_files(root)
    bad = scan(root)
    for b in bad:
        print(b)
    if bad:
        print(f"{len(bad)} forbidden use(s) in {root}", file=sys.stderr)
        return 1
    print(f"clean: {len(files)} Lean files")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
