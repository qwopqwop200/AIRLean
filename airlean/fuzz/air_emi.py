"""Dev-only AIR-level attribute & fast-math flag mutator for differential AGX testing.

Mutates textual AIR (`.ll`) disassembled from precompiled `.metallib` archives—without needing
original MSL source—to construct semantically equivalent optimization-barrier variants:
* Injecting `optnone` + `noinline` (removing conflicting `alwaysinline`) to emulate `-O0` AGX
  codegen for Stage-D 3-way compiler triangulation (`-O2` GPU vs `-O0` GPU vs Lean).
* Stripping LLVM fast-math flags (`nnan`, `ninf`, `nsz`, `arcp`, `contract`, `afn`, `reassoc`,
  `fast`) from floating-point instructions and compile options to detect silent fast-math
  miscompiles and `isnan`/`isinf`/`-0.0` guard elisions.
"""
from __future__ import annotations

import re
from collections.abc import Sequence
from typing import Any

FAST_MATH_FLAGS: tuple[str, ...] = (
    "fast",
    "nnan",
    "ninf",
    "nsz",
    "arcp",
    "contract",
    "afn",
    "reassoc",
)

# Instructions in textual LLVM/AIR IR that may legally carry fast-math flags immediately after opcode.
_FP_OPCODE_RE = re.compile(
    r"^(\s*(?:%[^\s=]+\s*=\s*)?(?:tail\s+|musttail\s+|notail\s+)?"
    r"(?:fadd|fsub|fmul|fdiv|frem|fneg|fcmp|select|call|phi)\b)"
    r"((?:\s+(?:fast|nnan|ninf|nsz|arcp|contract|afn|reassoc))+)"
    r"(\s+.*)$"
)

_DEFINE_RE = re.compile(
    r'^(define\b[^@]*@(?:"([^"]+)"|([-A-Za-z$._0-9]+))\([^)]*\))(.*)$'
)
_ATTR_GROUP_RE = re.compile(r"^(attributes\s+#(\d+)\s*=\s*\{)(.*)(\}\s*)$")
_ATTR_REF_RE = re.compile(r"#(\d+)\b")


def strip_fast_math_flags(
    ll_text: str,
    *,
    flags: Sequence[str] = FAST_MATH_FLAGS,
    update_compile_options: bool = True,
) -> tuple[str, int]:
    """Strip specified LLVM fast-math flags from FP instructions and optional compile metadata.

    Returns `(mutated_ll_text, num_removed_flags)`.
    """
    flag_set = set(flags)
    if not flag_set:
        return ll_text, 0

    removed = 0
    out_lines: list[str] = []
    for line in ll_text.splitlines(keepends=True):
        nl = ""
        body = line
        if body.endswith("\r\n"):
            body, nl = body[:-2], "\r\n"
        elif body.endswith("\n"):
            body, nl = body[:-1], "\n"

        m = _FP_OPCODE_RE.match(body)
        if m:
            prefix, flag_chunk, suffix = m.group(1), m.group(2), m.group(3)
            tokens = flag_chunk.split()
            kept = [t for t in tokens if t not in flag_set]
            removed += len(tokens) - len(kept)
            kept_str = (" " + " ".join(kept)) if kept else ""
            out_lines.append(f"{prefix}{kept_str}{suffix}{nl}")
            continue

        if update_compile_options:
            if "air.compile.fast_math_enable" in body:
                body = body.replace("air.compile.fast_math_enable", "air.compile.fast_math_disable")
                removed += 1
            if '"unsafe-fp-math"="true"' in body:
                body = body.replace('"unsafe-fp-math"="true"', '"unsafe-fp-math"="false"')
                removed += 1
            if '"no-nans-fp-math"="true"' in body and ("nnan" in flag_set or "fast" in flag_set):
                body = body.replace('"no-nans-fp-math"="true"', '"no-nans-fp-math"="false"')
                removed += 1
            if '"no-infs-fp-math"="true"' in body and ("ninf" in flag_set or "fast" in flag_set):
                body = body.replace('"no-infs-fp-math"="true"', '"no-infs-fp-math"="false"')
                removed += 1
            if '"no-signed-zeros-fp-math"="true"' in body and ("nsz" in flag_set or "fast" in flag_set):
                body = body.replace('"no-signed-zeros-fp-math"="true"', '"no-signed-zeros-fp-math"="false"')
                removed += 1

        out_lines.append(body + nl)

    return "".join(out_lines), removed


def _normalize_attr_tokens(tokens: list[str], add_attrs: Sequence[str]) -> tuple[list[str], int]:
    """Insert `add_attrs` into an LLVM attribute token list, removing conflicting inline attrs."""
    changed = 0
    wants_noinline = "noinline" in add_attrs or "optnone" in add_attrs
    result: list[str] = []
    for tok in tokens:
        if wants_noinline and tok in ("alwaysinline", "inlinehint"):
            changed += 1
            continue
        result.append(tok)

    present = set(result)
    for attr in add_attrs:
        if attr not in present:
            result.append(attr)
            present.add(attr)
            changed += 1
    return result, changed


def add_function_attrs(
    ll_text: str,
    attrs: Sequence[str] = ("optnone", "noinline"),
    *,
    target_functions: Sequence[str] | None = None,
) -> tuple[str, int]:
    """Attach function attributes (default: `optnone`, `noinline`) to defined functions in AIR `.ll`.

    If a function references an `#N` attribute group, updates that group (or appends inline attrs
    when no `#N` group is attached), stripping conflicting `alwaysinline`/`inlinehint` tokens so
    LLVM's verifier (`metal-opt -air-verify`) accepts the mutated module.
    Returns `(mutated_ll_text, change_count)`.
    """
    add_list = tuple(dict.fromkeys(attrs))
    if not add_list:
        return ll_text, 0
    targets = set(target_functions) if target_functions is not None else None

    lines = ll_text.splitlines(keepends=True)
    target_groups: set[str] = set()
    modified_defines: dict[int, str] = {}
    changes = 0

    for idx, line in enumerate(lines):
        nl = "\n" if line.endswith("\n") else ""
        body = line[:-1] if nl else line
        m = _DEFINE_RE.match(body)
        if not m:
            continue
        head, quoted_name, bare_name, tail = m.group(1), m.group(2), m.group(3), m.group(4)
        fn_name = quoted_name if quoted_name is not None else bare_name
        if targets is not None and fn_name not in targets:
            continue

        group_refs = _ATTR_REF_RE.findall(tail)
        if group_refs:
            target_groups.update(group_refs)
            # Also strip any inline `alwaysinline` on the define line itself.
            if "alwaysinline" in tail and ("noinline" in add_list or "optnone" in add_list):
                new_tail = re.sub(r"\balwaysinline\b\s*", "", tail)
                if new_tail != tail:
                    modified_defines[idx] = f"{head}{new_tail}{nl}"
                    changes += 1
        else:
            # No #N group: inject attributes directly before opening `{` (or end of header).
            brace_pos = tail.find("{")
            before_brace = tail[:brace_pos] if brace_pos >= 0 else tail
            after_brace = tail[brace_pos:] if brace_pos >= 0 else ""
            toks = before_brace.split()
            new_toks, delta = _normalize_attr_tokens(toks, add_list)
            if delta > 0:
                new_before = (" " + " ".join(new_toks) + " ") if new_toks else " "
                modified_defines[idx] = f"{head}{new_before}{after_brace}{nl}"
                changes += delta

    out_lines: list[str] = []
    for idx, line in enumerate(lines):
        if idx in modified_defines:
            out_lines.append(modified_defines[idx])
            continue
        nl = "\n" if line.endswith("\n") else ""
        body = line[:-1] if nl else line
        mg = _ATTR_GROUP_RE.match(body)
        if mg and mg.group(2) in target_groups:
            prefix, inner, suffix = mg.group(1), mg.group(3), mg.group(4)
            # Preserve quoted key=value tokens while splitting whitespace outside quotes.
            toks = re.findall(r'"[^"]*"(?:="[^"]*")?|\S+', inner)
            new_toks, delta = _normalize_attr_tokens(toks, add_list)
            changes += delta
            out_lines.append(f"{prefix} {' '.join(new_toks)} {suffix}{nl}")
        else:
            out_lines.append(line)

    return "".join(out_lines), changes


def make_unopt_air(
    ll_text: str,
    *,
    strip_fast_math: bool = False,
    target_functions: Sequence[str] | None = None,
) -> tuple[str, dict[str, Any]]:
    """Construct an unoptimized (`optnone` + `noinline`) AIR variant for AGX differential testing."""
    mutated, attr_changes = add_function_attrs(
        ll_text, ("optnone", "noinline"), target_functions=target_functions
    )
    fm_removed = 0
    if strip_fast_math:
        mutated, fm_removed = strip_fast_math_flags(mutated)
    return mutated, {
        "attr_changes": attr_changes,
        "fast_math_flags_removed": fm_removed,
        "strip_fast_math": strip_fast_math,
    }


def generate_emi_variants(
    ll_text: str,
    *,
    target_functions: Sequence[str] | None = None,
) -> dict[str, tuple[str, dict[str, Any]]]:
    """Generate the standard suite of AIR-level EMI / differential AGX compiler variants."""
    optnone_ll, optnone_meta = make_unopt_air(
        ll_text, strip_fast_math=False, target_functions=target_functions
    )
    nofm_ll, nofm_count = strip_fast_math_flags(ll_text)
    strict_unopt_ll, strict_meta = make_unopt_air(
        ll_text, strip_fast_math=True, target_functions=target_functions
    )
    return {
        "optnone_noinline": (optnone_ll, optnone_meta),
        "no_fast_math": (nofm_ll, {"fast_math_flags_removed": nofm_count}),
        "strict_unopt": (strict_unopt_ll, strict_meta),
    }
