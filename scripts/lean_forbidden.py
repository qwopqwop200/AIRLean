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


def _preceded_by_interp_prefix(out: list[str]) -> bool:
    """Return True if stripped output before `"` ends with an interpolation prefix,
    ignoring any amount of intervening whitespace or blanked comments."""
    idx = len(out) - 1
    tail_part = ""
    while idx >= 0:
        stripped = out[idx].rstrip()
        if stripped:
            tail_part = stripped
            idx -= 1
            break
        idx -= 1
    if not tail_part:
        return False

    if tail_part.endswith("]"):
        bracket_chunks = [tail_part]
        bracket_len = len(tail_part)
        while "[" not in bracket_chunks[-1] and idx >= 0 and bracket_len < 4096:
            bracket_chunks.append(out[idx])
            bracket_len += len(out[idx])
            idx -= 1
        bracket_text = "".join(reversed(bracket_chunks))
        lb = bracket_text.rfind("[")
        if lb < 0:
            return False
        before_lb = bracket_text[:lb].rstrip()
        pre_chunks: list[str] = []
        pre_len = 0
        if before_lb:
            pre_chunks.append(before_lb)
            pre_len = len(before_lb)
        while idx >= 0 and pre_len < 32:
            part = out[idx]
            if not pre_chunks:
                part = part.rstrip()
                if not part:
                    idx -= 1
                    continue
            pre_chunks.append(part)
            pre_len += len(part)
            idx -= 1
        prefix = "".join(reversed(pre_chunks))
        return bool(_INTERP_PREFIX.search(prefix + bracket_text[lb:]))

    chunks = [tail_part]
    total = len(tail_part)
    while idx >= 0 and total < 32:
        chunks.append(out[idx])
        total += len(out[idx])
        idx -= 1
    return bool(_INTERP_PREFIX.search("".join(reversed(chunks))))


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


def _strip_code(text: str, i: int, out: list[str], *, stop_at_close_brace: bool = False) -> int:
    """Scan Lean code from `i`, blanking comments/strings/chars while preserving code.
    When `stop_at_close_brace` is True, stops after consuming the matching `}`."""
    n, depth = len(text), 0
    brace = 1 if stop_at_close_brace else 0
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
        elif c == "«":
            # French-quoted identifier `«...»`: copy verbatim so `«/-»`, `«--»`, `«"»`, `«}»`
            # never enter comment/string/brace mode, while `«debug».byAsSorry` stays scannable.
            end = text.find("»", i + 1)
            j = n if end < 0 else end + 1
            out.append(text[i:j])
            i = j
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
            if _preceded_by_interp_prefix(out):
                i = _strip_interp_string(text, i, out)
            else:
                j = i + 1
                while j < n and text[j] != '"':
                    j += 2 if text[j] == "\\" else 1
                j = min(j + 1, n)
                out.append("".join("\n" if ch == "\n" else " " for ch in text[i:j]))
                i = j
        elif (char_end := _char_literal_end(text, i)) is not None:
            out.append(" " * (char_end - i))
            i = char_end
        elif stop_at_close_brace and c == "{":
            brace += 1
            out.append("{")
            i += 1
        elif stop_at_close_brace and c == "}":
            brace -= 1
            out.append("}")
            i += 1
            if brace == 0:
                return i
        else:
            out.append(c)
            i += 1
    return i


def strip(text: str) -> str:
    """Text with comments, doc comments and string/char literals blanked (newlines kept).
    Interpolated `{...}` blocks inside strings are preserved so forbidden tokens inside
    `s!`, `m!`, `f!`, `throwError`, `logInfo`, or `trace[...]` strings are still scanned."""
    out: list[str] = []
    _strip_code(text, 0, out)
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
