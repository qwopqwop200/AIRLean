"""Whole-archive `.metallib` audit orchestrator.

Parses an Apple `.metallib` (`MTLB`) archive with the pure Lean 4 `airlean-bin metallibparse`
subcommand (`lean/AIRLean/IR/Metallib.lean`), enumerates every shader kind (`kernel`, `vertex`,
`fragment`, `visible`, `stitchable`, `intersection`, `mesh`, `object`, `unspecialized`), verifies
container integrity (magic, unique function names, SHA-256 bitcode digests, non-empty slices),
runs static Lean lints (`float-cas-compare`, `barrier-leads`, `sentinel-leads`), and emits a
`findings-v1` JSON document (`docs/schema/findings-v1.json`).
"""
from __future__ import annotations

import argparse
import json
import os
import platform
import re
import subprocess
import sys
from collections import Counter
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, Finding, finding_order
from airlean.errors import ToolError, UsageError

ALL_SHADER_KINDS: tuple[str, ...] = (
    "vertex",
    "fragment",
    "kernel",
    "unspecialized",
    "visible",
    "stitchable",
    "intersection",
    "mesh",
    "object",
)


@dataclass
class IntegrityIssue:
    """One container integrity anomaly reported from Lean `metallibparse` output."""

    code: str
    function: str
    message: str
    details: dict[str, Any] = field(default_factory=dict)


def parse_metallib_lean(path: str | Path, *, timeout: float = 120.0) -> dict[str, Any]:
    """Parse `path` via `airlean-bin metallibparse` and return its decoded JSON object."""
    from airlean.lean import exe as leanexe

    target = Path(path)
    if not target.is_file():
        raise UsageError(f"metallib file not found: {target}")

    host = leanexe.path(leanexe.PROD_BIN)
    if not host.is_file():
        raise ToolError(
            f"metallib audit needs `{leanexe.PROD_BIN} metallibparse`: binary missing at {host} "
            f"(run `{leanexe.FIX}`)"
        )

    cmd = [str(host), "metallibparse", str(target)]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ToolError(f"metallibparse failed on {target}: {exc}") from exc

    line = (proc.stdout or "").strip().splitlines()
    if not line:
        raise ToolError(
            f"metallibparse produced no JSON output (exit {proc.returncode}): "
            f"{(proc.stderr or '').strip()[:300]}"
        )
    try:
        data = json.loads(line[0])
    except json.JSONDecodeError as exc:
        raise ToolError(f"metallibparse emitted invalid JSON: {exc}") from exc
    if not isinstance(data, dict):
        raise ToolError(f"metallibparse emitted non-object JSON: {type(data).__name__}")
    return data


def verify_container_integrity(parsed: dict[str, Any], path: str | Path | None = None) -> list[IntegrityIssue]:
    """Verify `.metallib` structural and cryptographic integrity from Lean `metallibparse` output."""
    issues: list[IntegrityIssue] = []
    label = Path(path).name if path is not None else "<metallib>"

    if not parsed.get("ok"):
        issues.append(
            IntegrityIssue(
                code="metallib-parse-error",
                function=label,
                message=f"failed to parse metallib container: {parsed.get('error', 'unknown error')}",
                details={"error": parsed.get("error")},
            )
        )
        return issues

    if parsed.get("format") != "metallib" or parsed.get("magic") != "MTLB":
        issues.append(
            IntegrityIssue(
                code="metallib-invalid-magic",
                function=label,
                message=(
                    f"unexpected archive format/magic: format={parsed.get('format')!r}, "
                    f"magic={parsed.get('magic')!r}"
                ),
                details={"format": parsed.get("format"), "magic": parsed.get("magic")},
            )
        )

    functions = parsed.get("functions") or []
    if parsed.get("unique_names") is False:
        counts = Counter(fn.get("name", "") for fn in functions if isinstance(fn, dict))
        dups = sorted(name for name, cnt in counts.items() if cnt > 1)
        issues.append(
            IntegrityIssue(
                code="metallib-duplicate-names",
                function=dups[0] if dups else label,
                message=f"metallib contains duplicate function names: {', '.join(dups) or 'unknown'}",
                details={"duplicates": dups},
            )
        )

    if parsed.get("all_hashes_verified") is False:
        bad_fns = [
            fn.get("name", "<unnamed>")
            for fn in functions
            if isinstance(fn, dict) and fn.get("hash_verified") is False
        ]
        if not bad_fns:
            issues.append(
                IntegrityIssue(
                    code="metallib-hash-mismatch",
                    function=label,
                    message="metallib archive reported SHA-256 bitcode hash verification failure",
                    details={"all_hashes_verified": False},
                )
            )
        else:
            for name in bad_fns:
                issues.append(
                    IntegrityIssue(
                        code="metallib-hash-mismatch",
                        function=name,
                        message=(
                            f"bitcode SHA-256 digest for {name!r} does not match its MTLB HASH tag"
                        ),
                        details={"function": name, "hash_verified": False},
                    )
                )

    for fn in functions:
        if not isinstance(fn, dict):
            continue
        name = str(fn.get("name") or "<unnamed>")
        bc_size = fn.get("bc_size", 0)
        if not isinstance(bc_size, int) or bc_size <= 0:
            issues.append(
                IntegrityIssue(
                    code="metallib-empty-bitcode",
                    function=name,
                    message=f"function {name!r} has empty or invalid bitcode slice (bc_size={bc_size!r})",
                    details={"bc_size": bc_size},
                )
            )
    return issues


def _default_lint_ll(text: str, kernel: str) -> list[Finding]:
    """Run all static Lean AIR lints (`float_cas_compare`, `barrier_leads`, `sentinel_leads`)."""
    from airlean.air import lint as air_lint

    found: list[Finding] = []
    found.extend(air_lint.float_cas_compare(text, kernel))
    for fs in air_lint.barrier_leads(text, kernel).values():
        found.extend(fs)
    for fs in air_lint.sentinel_leads(text, kernel).values():
        found.extend(fs)
    return found


def _default_disasm(path: Path, fn_name: str) -> str:
    from airlean.air.compile import ll_from_metallib

    ll_path = ll_from_metallib(path, fn_name)
    return ll_path.read_text(encoding="utf-8")


def _airlean_version() -> str:
    try:
        from airlean import __version__

        return str(__version__)
    except Exception:
        return "0.0.0"


def _minimal_environment() -> dict[str, Any]:
    """Environment metadata matching `docs/schema/findings-v1.json` required keys."""
    return {
        "python": platform.python_version(),
        "macos": platform.mac_ver()[0] or None,
        "macos_build": None,
        "machine": platform.machine(),
        "gpu": None,
        "metal_compiler": None,
        "xcode": None,
        "airlean_commit": None,
        "libraries": [],
        "recorded": [],
    }


def _finding_to_v1_dict(f: Finding) -> dict[str, Any]:
    return f.to_dict()


def audit_metallib(
    path: str | Path,
    *,
    kernel_regex: str | None = None,
    kinds: Sequence[str] | None = None,
    run_lints: bool = True,
    parse_fn: Callable[[Path], dict[str, Any]] | None = None,
    disasm_fn: Callable[[Path, str], str] | None = None,
    lint_fn: Callable[[str, str], list[Finding]] | None = None,
) -> dict[str, Any]:
    """Audit a complete `.metallib` archive and emit a `findings-v1` JSON document.

    Enumerates every shader kind, verifies container integrity from Lean's `metallibparse`
    output, and (when `run_lints=True`) disassembles and runs static Lean lints over each
    matching function. Integrity anomalies emit SUSPECT findings unless sealed by Lean.
    """
    target = Path(path)
    parser = parse_fn or parse_metallib_lean
    parsed = parser(target)

    rx = re.compile(kernel_regex) if kernel_regex else None
    allowed_kinds = set(kinds) if kinds is not None else None

    all_fns: list[dict[str, Any]] = [
        fn for fn in (parsed.get("functions") or []) if isinstance(fn, dict)
    ]
    kind_counts = Counter(str(fn.get("kind") or "unknown") for fn in all_fns)

    findings: list[Finding] = []
    not_analysed: list[dict[str, str]] = []
    notes: list[str] = []

    integrity_issues = verify_container_integrity(parsed, target)
    for issue in integrity_issues:
        findings.append(
            Finding(
                kind="metallib-integrity",
                tier=SUSPECT,
                kernel=issue.function,
                line=0,
                message=issue.message,
                details={
                    "source": "metallibparse",
                    "rule": issue.code,
                    **issue.details,
                },
            )
        )

    selected_fns: list[dict[str, Any]] = []
    for fn in all_fns:
        name = str(fn.get("name") or "")
        kind = str(fn.get("kind") or "unknown")
        if allowed_kinds is not None and kind not in allowed_kinds:
            continue
        if rx is not None and not rx.search(name):
            continue
        selected_fns.append(fn)

    analysed_count = 0
    if run_lints and parsed.get("ok"):
        disasm = disasm_fn or _default_disasm
        linter = lint_fn or _default_lint_ll
        for fn in selected_fns:
            name = str(fn.get("name") or "")
            try:
                ll_text = disasm(target, name)
                findings.extend(linter(ll_text, name))
                analysed_count += 1
            except Exception as exc:
                not_analysed.append(
                    {"kernel": name, "reason": f"{type(exc).__name__}: {exc}"}
                )
    elif parsed.get("ok"):
        analysed_count = len(selected_fns)

    findings.sort(key=finding_order)
    tier_counts = Counter(f.tier for f in findings)
    has_bug = any(f.tier in (CONFIRMED, DEFINITE) for f in findings)
    exit_code = 1 if has_bug else 0
    if not parsed.get("ok"):
        notes.append(f"metallib parse failed: {parsed.get('error', 'unknown error')}")

    not_analysed_reasons = Counter(entry["reason"] for entry in not_analysed)

    return {
        "schema": "airlean-findings",
        "schema_version": 1,
        "airlean_version": _airlean_version(),
        "environment": _minimal_environment(),
        "cwd": os.getcwd(),
        "exit_code": exit_code,
        "notes": notes,
        "stats": {
            "total_functions": len(all_fns),
            "selected_functions": len(selected_fns),
            "analysed_functions": analysed_count,
            "not_analysed_functions": len(not_analysed),
            "findings": len(findings),
            "confirmed": tier_counts.get(CONFIRMED, 0),
            "definite": tier_counts.get(DEFINITE, 0),
            "suspect": tier_counts.get(SUSPECT, 0),
            "integrity_issues": len(integrity_issues),
        },
        "coverage": {
            "launches": len(selected_fns),
            "full": analysed_count,
            "sampled": [],
            "time_limited": [],
            "generated_inputs": 0,
            "represented": 0,
            "not_analysed": dict(not_analysed_reasons),
            "inter_dispatch": "not-applicable (static metallib audit)",
            "gpu_validation": "not-applicable (static metallib audit)",
            "recording": [],
            "recorder": [],
            "recorder_counts": {},
        },
        "findings": [_finding_to_v1_dict(f) for f in findings],
        "not_analysed": not_analysed,
        "metallib": {
            "path": str(target),
            "ok": bool(parsed.get("ok")),
            "version": parsed.get("version"),
            "platform": parsed.get("platform"),
            "unique_names": parsed.get("unique_names"),
            "all_hashes_verified": parsed.get("all_hashes_verified"),
            "kinds": dict(sorted(kind_counts.items())),
            "functions": [
                {
                    "name": fn.get("name"),
                    "kind": fn.get("kind"),
                    "bc_size": fn.get("bc_size"),
                    "sha256": fn.get("sha256"),
                    "hash_verified": fn.get("hash_verified"),
                }
                for fn in selected_fns
            ],
        },
    }


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entrypoint: `python -m airlean.checks.metallib_audit ARCHIVE.metallib`."""
    ap = argparse.ArgumentParser(
        prog="python -m airlean.checks.metallib_audit",
        description="Whole-archive .metallib integrity & static AIR lint audit.",
    )
    ap.add_argument("metallib", help="Path to a .metallib archive")
    ap.add_argument("-k", "--kernel", default=None, help="Regex filter on function names")
    ap.add_argument(
        "--kind",
        action="append",
        dest="kinds",
        default=None,
        help="Shader kind to include (repeatable; e.g. kernel, vertex, fragment)",
    )
    ap.add_argument(
        "--no-lints",
        action="store_true",
        help="Check container integrity and enumerate shader kinds without disassembling/linting",
    )
    ap.add_argument("--json", dest="json_out", default=None, help="Write findings-v1 JSON to FILE")
    args = ap.parse_args(argv)

    doc = audit_metallib(
        args.metallib,
        kernel_regex=args.kernel,
        kinds=args.kinds,
        run_lints=not args.no_lints,
    )
    payload = json.dumps(doc, indent=2)
    if args.json_out:
        Path(args.json_out).write_text(payload + "\n", encoding="utf-8")
    else:
        print(payload)
    return int(doc["exit_code"])


if __name__ == "__main__":
    sys.exit(main())
