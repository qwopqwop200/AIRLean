"""Dev-only AIR-level attribute & fast-math flag mutator for differential AGX testing."""
from __future__ import annotations

import re
from collections.abc import Sequence
from typing import Any

FAST_MATH_FLAGS: tuple[str, ...] = ("fast", "nnan", "ninf", "nsz", "arcp", "contract", "afn", "reassoc")

_FP_OPCODE_RE = re.compile(
    r"^(\s*(?:%[^\s=]+\s*=\s*)?(?:tail\s+|musttail\s+|notail\s+)?"
    r"(?:fadd|fsub|fmul|fdiv|frem|fneg|fcmp|select|call|phi)\b)"
    r"((?:\s+(?:fast|nnan|ninf|nsz|arcp|contract|afn|reassoc))+)"
    r"(\s+.*)$"
)
_DEFINE_RE = re.compile(r'^(define\b[^@]*@(?:"([^"]+)"|([-A-Za-z$._0-9]+))\([^)]*\))(.*)$')
_ATTR_GROUP_RE = re.compile(r"^(attributes\s+#(\d+)\s*=\s*\{)(.*)(\}\s*)$")
_ATTR_REF_RE = re.compile(r"#(\d+)\b")


def strip_fast_math_flags(
    ll_text: str, *, flags: Sequence[str] = FAST_MATH_FLAGS, update_compile_options: bool = True
) -> tuple[str, int]:
    flag_set = set(flags)
    if not flag_set:
        return ll_text, 0
    removed, out_lines = 0, []
    opt_subs = [
        ("air.compile.fast_math_enable", "air.compile.fast_math_disable", True),
        ('"unsafe-fp-math"="true"', '"unsafe-fp-math"="false"', True),
        ('"no-nans-fp-math"="true"', '"no-nans-fp-math"="false"', bool({"nnan", "fast"} & flag_set)),
        ('"no-infs-fp-math"="true"', '"no-infs-fp-math"="false"', bool({"ninf", "fast"} & flag_set)),
        ('"no-signed-zeros-fp-math"="true"', '"no-signed-zeros-fp-math"="false"', bool({"nsz", "fast"} & flag_set)),
    ]
    for line in ll_text.splitlines(keepends=True):
        nl = "\r\n" if line.endswith("\r\n") else ("\n" if line.endswith("\n") else "")
        body = line[: len(line) - len(nl)] if nl else line
        if (m := _FP_OPCODE_RE.match(body)):
            toks = m.group(2).split()
            kept = [t for t in toks if t not in flag_set]
            removed += len(toks) - len(kept)
            out_lines.append(f"{m.group(1)}{(' ' + ' '.join(kept)) if kept else ''}{m.group(3)}{nl}")
            continue
        if update_compile_options:
            for old, new, active in opt_subs:
                if active and old in body:
                    body = body.replace(old, new)
                    removed += 1
        out_lines.append(body + nl)
    return "".join(out_lines), removed


def _normalize_attr_tokens(tokens: list[str], add_attrs: Sequence[str]) -> tuple[list[str], int]:
    wants_noinline = "noinline" in add_attrs or "optnone" in add_attrs
    result = [t for t in tokens if not (wants_noinline and t in ("alwaysinline", "inlinehint"))]
    changed = len(tokens) - len(result)
    present = set(result)
    for attr in add_attrs:
        if attr not in present:
            result.append(attr)
            present.add(attr)
            changed += 1
    return result, changed


def add_function_attrs(
    ll_text: str, attrs: Sequence[str] = ("optnone", "noinline"), *, target_functions: Sequence[str] | None = None
) -> tuple[str, int]:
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
        m = _DEFINE_RE.match(line[:-1] if nl else line)
        if not m:
            continue
        fn_name = m.group(2) if m.group(2) is not None else m.group(3)
        if targets is not None and fn_name not in targets:
            continue
        head, tail = m.group(1), m.group(4)
        if (refs := _ATTR_REF_RE.findall(tail)):
            target_groups.update(refs)
            if "alwaysinline" in tail and ("noinline" in add_list or "optnone" in add_list):
                new_tail = re.sub(r"\balwaysinline\b\s*", "", tail)
                if new_tail != tail:
                    modified_defines[idx] = f"{head}{new_tail}{nl}"
                    changes += 1
        else:
            bpos = tail.find("{")
            before, after = (tail[:bpos], tail[bpos:]) if bpos >= 0 else (tail, "")
            new_toks, delta = _normalize_attr_tokens(before.split(), add_list)
            if delta > 0:
                modified_defines[idx] = f"{head}{(' ' + ' '.join(new_toks) + ' ') if new_toks else ' '}{after}{nl}"
                changes += delta

    out_lines: list[str] = []
    for idx, line in enumerate(lines):
        if idx in modified_defines:
            out_lines.append(modified_defines[idx])
            continue
        nl = "\n" if line.endswith("\n") else ""
        mg = _ATTR_GROUP_RE.match(line[:-1] if nl else line)
        if mg and mg.group(2) in target_groups:
            new_toks, delta = _normalize_attr_tokens(re.findall(r'"[^"]*"(?:="[^"]*")?|\S+', mg.group(3)), add_list)
            changes += delta
            out_lines.append(f"{mg.group(1)} {' '.join(new_toks)} {mg.group(4)}{nl}")
        else:
            out_lines.append(line)
    return "".join(out_lines), changes


def make_unopt_air(
    ll_text: str, *, strip_fast_math: bool = False, target_functions: Sequence[str] | None = None
) -> tuple[str, dict[str, Any]]:
    mutated, attr_changes = add_function_attrs(ll_text, ("optnone", "noinline"), target_functions=target_functions)
    fm_removed = 0
    if strip_fast_math:
        mutated, fm_removed = strip_fast_math_flags(mutated)
    return mutated, {"attr_changes": attr_changes, "fast_math_flags_removed": fm_removed, "strip_fast_math": strip_fast_math}


def generate_emi_variants(
    ll_text: str, *, target_functions: Sequence[str] | None = None
) -> dict[str, tuple[str, dict[str, Any]]]:
    optnone = make_unopt_air(ll_text, strip_fast_math=False, target_functions=target_functions)
    nofm_ll, nofm_count = strip_fast_math_flags(ll_text)
    strict = make_unopt_air(ll_text, strip_fast_math=True, target_functions=target_functions)
    return {
        "optnone_noinline": optnone,
        "no_fast_math": (nofm_ll, {"fast_math_flags_removed": nofm_count}),
        "strict_unopt": strict,
    }
