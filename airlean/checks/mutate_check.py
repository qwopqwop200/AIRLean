"""Rattle-inspired `--mutate-check` specification sanity gate (`airlean/checks/mutate_check.py`).

Generates small, controlled semantic mutations of compiled Metal AIR (`.ll`) and runs Lean's
`proveCheck` on every mutant against the user's specification. A tight specification must cause
Lean to reject (`refuted` or `unknown`, NEVER `proved`) every semantic mutant. If any semantic
mutant still returns `proved`, it is reported in `survived_mutants`, catching tautological or
under-constrained specs (e.g., `ensure out[0] == out[0]`) immediately.

Python only proposes AIR mutations; Lean (`proveCheck` + verified LRAT) is always the sole decider.
"""

from __future__ import annotations

import re
import tempfile
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from airlean.errors import UsageError

__all__ = [
    "MutantOutcome",
    "MutateCheckReport",
    "mutate_air_text",
    "mutate_check",
]

_DEFINE_RE = re.compile(r"^\s*define\b.*@(?:\"([^\"]+)\"|([A-Za-z_$.][A-Za-z0-9_$.]*))\s*\(")

# Arithmetic / floating-point binary ops inside LLVM/AIR IR function bodies.
_INT_ADD_RE = re.compile(r"^(\s*%[^\s=]+\s*=\s*)add(?:\s+(?:nuw|nsw))*\s+(i\d+\s+.+)$")
_INT_SUB_RE = re.compile(r"^(\s*%[^\s=]+\s*=\s*)sub(?:\s+(?:nuw|nsw))*\s+(i\d+\s+.+)$")
_INT_MUL_RE = re.compile(r"^(\s*%[^\s=]+\s*=\s*)mul(?:\s+(?:nuw|nsw))*\s+(i\d+\s+.+)$")

_FMF = r"(?:\s+(?:fast|nnan|ninf|nsz|arcp|contract|afn|reassoc))*"
_FADD_RE = re.compile(rf"^(\s*%[^\s=]+\s*=\s*)fadd({_FMF})\s+((?:half|bfloat|float|double)\s+.+)$")
_FSUB_RE = re.compile(rf"^(\s*%[^\s=]+\s*=\s*)fsub({_FMF})\s+((?:half|bfloat|float|double)\s+.+)$")
_FMUL_RE = re.compile(rf"^(\s*%[^\s=]+\s*=\s*)fmul({_FMF})\s+((?:half|bfloat|float|double)\s+.+)$")

# Scalar store: `store [volatile] <ty> <val>, <ptrty> <ptr> ...`
_INT_STORE_RE = re.compile(
    r"^(\s*store\s+(?:volatile\s+)?)(i(?:8|16|32|64))\s+(%[^\s,]+|-?\d+)(\s*,\s*.+)$"
)
_FLT_STORE_RE = re.compile(
    r"^(\s*store\s+(?:volatile\s+)?)(half|bfloat|float|double)\s+(%[^\s,]+|-?[\d.eE+-]+|0x[0-9a-fA-F]+)(\s*,\s*.+)$"
)

# Single-index GEP: `%r = getelementptr [inbounds] <ty>, <ptrty> <base>, <idxty> <idx>`
_GEP_RE = re.compile(
    r"^(\s*)(%[^\s=]+\s*=\s*getelementptr(?:\s+inbounds)?\s+.+,\s*)(i(?:32|64))\s+(%[^\s,]+|\d+)(\s*(?:,.*)?)$"
)


@dataclass(frozen=True)
class MutantOutcome:
    """Result of running Lean `proveCheck` on a single controlled AIR mutant."""

    name: str
    status: str
    killed: bool
    reason: str = ""
    result: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "status": self.status,
            "killed": self.killed,
            "reason": self.reason,
        }


@dataclass(frozen=True)
class MutateCheckReport:
    """Summary of the `--mutate-check` specification sanity gate."""

    kernel: str
    total_mutants: int
    killed_mutants: list[MutantOutcome]
    survived_mutants: list[MutantOutcome]
    passed: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema": "airlean-mutate-check",
            "schema_version": 1,
            "kernel": self.kernel,
            "passed": self.passed,
            "total_mutants": self.total_mutants,
            "killed_count": len(self.killed_mutants),
            "survived_count": len(self.survived_mutants),
            "killed_mutants": [m.to_dict() for m in self.killed_mutants],
            "survived_mutants": [m.to_dict() for m in self.survived_mutants],
        }


def _target_body_line_indices(lines: list[str], kernel: str | None) -> set[int]:
    """Return 0-based line indices inside target `define ... { ... }` function body(ies)."""
    body_lines: set[int] = set()
    in_body = False
    matched_fn = False
    for idx, line in enumerate(lines):
        if not in_body:
            m = _DEFINE_RE.match(line)
            if m:
                fn_name = m.group(1) or m.group(2) or ""
                matched_fn = (kernel is None) or (fn_name == kernel)
                if "{" in line:
                    in_body = True
        else:
            if line.strip() == "}":
                in_body = False
                matched_fn = False
                continue
            if matched_fn:
                body_lines.add(idx)
    return body_lines


def _extract_kernel_from_spec(spec_text: str) -> str:
    for raw in spec_text.splitlines():
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        parts = line.split()
        if parts[0] == "kernel" and len(parts) >= 2:
            return parts[1]
    return ""


def mutate_air_text(
    air_text: str,
    *,
    kernel: str | None = None,
    max_mutants: int | None = None,
) -> list[tuple[str, str]]:
    """Generate small, controlled, valid LLVM/AIR IR semantic mutations of `air_text`.

    Returns a list of `(mutant_name, mutated_air_text)` pairs covering arithmetic flips
    (`flip-add-to-sub`, `flip-sub-to-add`, `flip-fadd-to-fsub`, `flip-fsub-to-fadd`,
    `flip-mul-to-add`, `flip-fmul-to-fadd`), store corruption (`zero-store-value`), and
    address-index shifts (`off-by-one-gep`).

    When `kernel` is provided, only instructions inside `define ... @<kernel>(...) { ... }`
    are mutated so unrelated kernels in the same module never produce spurious survivors.
    """
    lines = air_text.splitlines(keepends=True)
    if not lines:
        return []
    body_indices = _target_body_line_indices(lines, kernel)
    if not body_indices:
        return []

    by_kind: dict[str, list[str]] = {}
    gep_counter = 0

    def _record(kind: str, new_lines: list[str]) -> None:
        mutated = "".join(new_lines)
        if mutated != air_text:
            by_kind.setdefault(kind, []).append(mutated)

    for idx in sorted(body_indices):
        raw_line = lines[idx]
        nl = "\n" if raw_line.endswith("\n") else ""
        stripped = raw_line.rstrip("\r\n")

        # 1. Integer arithmetic flips
        if m := _INT_ADD_RE.match(stripped):
            rep = f"{m.group(1)}sub {m.group(2)}{nl}"
            _record("flip-add-to-sub", lines[:idx] + [rep] + lines[idx + 1 :])
        elif m := _INT_SUB_RE.match(stripped):
            rep = f"{m.group(1)}add {m.group(2)}{nl}"
            _record("flip-sub-to-add", lines[:idx] + [rep] + lines[idx + 1 :])
        elif m := _INT_MUL_RE.match(stripped):
            rep = f"{m.group(1)}add {m.group(2)}{nl}"
            _record("flip-mul-to-add", lines[:idx] + [rep] + lines[idx + 1 :])

        # 2. Floating-point arithmetic flips
        elif m := _FADD_RE.match(stripped):
            rep = f"{m.group(1)}fsub{m.group(2)} {m.group(3)}{nl}"
            _record("flip-fadd-to-fsub", lines[:idx] + [rep] + lines[idx + 1 :])
        elif m := _FSUB_RE.match(stripped):
            rep = f"{m.group(1)}fadd{m.group(2)} {m.group(3)}{nl}"
            _record("flip-fsub-to-fadd", lines[:idx] + [rep] + lines[idx + 1 :])
        elif m := _FMUL_RE.match(stripped):
            rep = f"{m.group(1)}fadd{m.group(2)} {m.group(3)}{nl}"
            _record("flip-fmul-to-fadd", lines[:idx] + [rep] + lines[idx + 1 :])

        # 3. Store value zeroing (or corrupting to 1/1.0 if already zero)
        elif m := _INT_STORE_RE.match(stripped):
            val = m.group(3)
            replacement_val = "1" if val == "0" else "0"
            rep = f"{m.group(1)}{m.group(2)} {replacement_val}{m.group(4)}{nl}"
            _record("zero-store-value", lines[:idx] + [rep] + lines[idx + 1 :])
        elif m := _FLT_STORE_RE.match(stripped):
            val = m.group(3)
            replacement_val = "1.000000e+00" if val in ("0.0", "0.000000e+00", "-0.0") else "0.000000e+00"
            rep = f"{m.group(1)}{m.group(2)} {replacement_val}{m.group(4)}{nl}"
            _record("zero-store-value", lines[:idx] + [rep] + lines[idx + 1 :])

        # 4. Off-by-one GEP index shift (using a named SSA register to preserve unnamed numbering)
        elif m := _GEP_RE.match(stripped):
            indent, prefix, idx_ty, idx_val, suffix = m.groups()
            if idx_val.startswith("%"):
                tmp_reg = f"%airlean_mut_gep_{gep_counter}"
                gep_counter += 1
                add_line = f"{indent}{tmp_reg} = add {idx_ty} {idx_val}, 1{nl}"
                gep_line = f"{indent}{prefix}{idx_ty} {tmp_reg}{suffix}{nl}"
                _record("off-by-one-gep", lines[:idx] + [add_line, gep_line] + lines[idx + 1 :])
            else:
                bumped = int(idx_val) + 1
                gep_line = f"{indent}{prefix}{idx_ty} {bumped}{suffix}{nl}"
                _record("off-by-one-gep", lines[:idx] + [gep_line] + lines[idx + 1 :])

    # Interleave across mutation kinds so small `max_mutants` budgets cover all distinct kinds.
    kind_order = [
        "flip-add-to-sub",
        "flip-sub-to-add",
        "flip-fadd-to-fsub",
        "flip-fsub-to-fadd",
        "flip-mul-to-add",
        "flip-fmul-to-fadd",
        "zero-store-value",
        "off-by-one-gep",
    ]
    ordered_kinds = [k for k in kind_order if k in by_kind] + [k for k in by_kind if k not in kind_order]
    out: list[tuple[str, str]] = []
    round_idx = 0
    while True:
        added_any = False
        for kind in ordered_kinds:
            items = by_kind[kind]
            if round_idx < len(items):
                label = kind if round_idx == 0 else f"{kind}#{round_idx + 1}"
                out.append((label, items[round_idx]))
                added_any = True
                if max_mutants is not None and len(out) >= max_mutants:
                    return out
        if not added_any:
            break
        round_idx += 1
    return out


def mutate_check(
    ll_path: str | Path,
    spec_text: str | Path,
    *,
    prove_fn: Callable[[Path, Path], dict[str, Any]] | None = None,
    max_mutants: int = 8,
    timeout: int = 30,
    samples: int = 8,
) -> MutateCheckReport:
    """Run Lean `proveCheck` on controlled AIR mutations of `ll_path` against `spec_text`.

    - `ll_path`: path to a compiled AIR `.ll` file or a `.metal` source file (compiled to AIR first).
    - `spec_text`: inline `.spec` text or a path to an existing `.spec` file.
    - `prove_fn`: optional callable `(mutated_ll_path, spec_path) -> prove_result_dict`
      (defaults to `airlean.checks.prove.prove(..., use_cache=False)`).

    Returns a `MutateCheckReport` whose `passed` is `True` iff at least one semantic mutant was
    generated and Lean rejected (`status != "proved"`) every single mutant.
    """
    from airlean.checks import prove as prove_mod

    src_path = Path(ll_path)
    if not src_path.is_file():
        raise UsageError(f"AIR/Metal source file not found: {ll_path}")

    if isinstance(spec_text, Path):
        if not spec_text.is_file():
            raise UsageError(f"spec file not found: {spec_text}")
        spec_body = spec_text.read_text(encoding="utf-8")
    elif isinstance(spec_text, str):
        if "\n" not in spec_text and Path(spec_text).is_file():
            spec_body = Path(spec_text).read_text(encoding="utf-8")
        else:
            spec_body = spec_text
    else:
        raise UsageError(f"spec_text must be a str or Path, got {type(spec_text).__name__}")

    if not spec_body.strip():
        raise UsageError("spec_text is empty")

    kernel = _extract_kernel_from_spec(spec_body)
    actual_ll = src_path if src_path.suffix == ".ll" else prove_mod.air_of(src_path)
    air_text = actual_ll.read_text(encoding="utf-8")
    mutants = mutate_air_text(air_text, kernel=kernel or None, max_mutants=max_mutants)

    def _default_prove(mut_ll: Path, spec_p: Path) -> dict[str, Any]:
        return prove_mod.prove(mut_ll, spec_p, timeout=timeout, samples=samples, use_cache=False)

    runner = prove_fn if prove_fn is not None else _default_prove

    killed: list[MutantOutcome] = []
    survived: list[MutantOutcome] = []

    with tempfile.TemporaryDirectory(prefix="airlean-mutate-check-") as td:
        tdir = Path(td)
        spec_file = tdir / "check.spec"
        spec_file.write_text(spec_body, encoding="utf-8")

        for idx, (mname, mair) in enumerate(mutants):
            mut_file = tdir / f"mutant_{idx}.ll"
            mut_file.write_text(mair, encoding="utf-8")
            res = runner(mut_file, spec_file)
            status = str(res.get("status", "unknown"))
            reason = str(res.get("reason", ""))
            if not reason and isinstance(res.get("counterexample"), dict):
                reason = str(res["counterexample"].get("kind", ""))
            outcome = MutantOutcome(
                name=mname,
                status=status,
                killed=(status != "proved"),
                reason=reason,
                result=dict(res),
            )
            if outcome.killed:
                killed.append(outcome)
            else:
                survived.append(outcome)

    return MutateCheckReport(
        kernel=kernel,
        total_mutants=len(mutants),
        killed_mutants=killed,
        survived_mutants=survived,
        passed=bool(mutants) and not survived,
    )
