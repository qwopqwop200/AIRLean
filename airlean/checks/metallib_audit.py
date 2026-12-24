"""Whole-archive `.metallib` audit wrapper backed by `airlean-bin wavecheck` (`metallib_audit`)."""
from __future__ import annotations

import argparse
import json
import os
import platform
import re
import sys
from collections import Counter
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, Finding, finding_order
from airlean.errors import UsageError
from airlean.lean import wavecheck

ALL_SHADER_KINDS: tuple[str, ...] = (
    "vertex", "fragment", "kernel", "unspecialized",
    "visible", "stitchable", "intersection", "mesh", "object",
)


@dataclass
class IntegrityIssue:
    code: str
    function: str
    message: str
    details: dict[str, Any] = field(default_factory=dict)


def parse_metallib_lean(path: str | Path, *, timeout: float = 120.0) -> dict[str, Any]:
    target = Path(path)
    if not target.is_file():
        raise UsageError(f"metallib file not found: {target}")
    return wavecheck.ask("metallib_audit", path=str(target), timeout=timeout, check_error=False)


def verify_container_integrity(parsed: dict[str, Any], path: str | Path | None = None) -> list[IntegrityIssue]:
    label = Path(path).name if path is not None else "<metallib>"
    if isinstance(parsed.get("integrity_issues"), list):
        return [
            IntegrityIssue(
                str(x.get("code") or "metallib-integrity"), str(x.get("function") or label),
                str(x.get("message") or x.get("code") or "metallib integrity issue"),
                {k: v for k, v in x.items() if k not in ("code", "function", "message")},
            )
            for x in parsed["integrity_issues"] if isinstance(x, dict)
        ]
    if not parsed.get("ok"):
        return [IntegrityIssue("metallib-parse-error", label, str(parsed.get("error", "parse error")))]
    issues: list[IntegrityIssue] = []
    if parsed.get("unique_names") is False:
        issues.append(IntegrityIssue("metallib-duplicate-names", label, "duplicate function names"))
    if parsed.get("all_hashes_verified") is False:
        issues.append(IntegrityIssue("metallib-hash-mismatch", label, "SHA-256 bitcode hash mismatch"))
    for fn in (parsed.get("functions") or []):
        if isinstance(fn, dict) and (not isinstance(fn.get("bc_size"), int) or fn["bc_size"] <= 0):
            issues.append(IntegrityIssue("metallib-empty-bitcode", str(fn.get("name") or label), "empty bitcode"))
    return issues


def audit_metallib(
    path: str | Path, *, kernel_regex: str | None = None, kinds: Sequence[str] | None = None,
    run_lints: bool = True, parse_fn: Callable[[Path], dict[str, Any]] | None = None,
    disasm_fn: Callable[[Path, str], str] | None = None, lint_fn: Callable[[str, str], list[Finding]] | None = None,
) -> dict[str, Any]:
    target = Path(path)
    parsed = (parse_fn or parse_metallib_lean)(target)
    rx, allowed = (re.compile(kernel_regex) if kernel_regex else None), (set(kinds) if kinds is not None else None)
    all_fns = [fn for fn in (parsed.get("functions") or []) if isinstance(fn, dict)]
    selected = [
        fn for fn in all_fns
        if (allowed is None or str(fn.get("kind") or "unknown") in allowed)
        and (rx is None or rx.search(str(fn.get("name") or "")))
    ]
    sel_names = {str(fn.get("name") or "") for fn in selected}
    integrity = verify_container_integrity(parsed, target)
    findings = [
        Finding(kind="metallib-integrity", tier=SUSPECT, kernel=iss.function, line=0, message=iss.message,
                details={"source": "metallib_audit", "rule": iss.code, **iss.details})
        for iss in integrity
    ]
    not_analysed: list[dict[str, str]] = []
    analysed = len(selected) if parsed.get("ok") else 0
    if run_lints and parsed.get("ok"):
        for raw in (parsed.get("findings") or []):
            if not isinstance(raw, dict):
                continue
            fn = str(raw.get("function") or raw.get("entry") or raw.get("symbol") or "")
            if sel_names and fn and fn not in sel_names:
                continue
            kind = str(raw.get("rule") or raw.get("kind") or raw.get("source") or "metallib-lint")
            findings.append(Finding(kind=kind, tier=str(raw.get("tier") or SUSPECT), kernel=fn or "<metallib>",
                                    line=int(raw.get("line") or 0), message=f"{kind} ({raw.get('source', 'wavecheck')})",
                                    details=dict(raw)))
        if disasm_fn is not None or lint_fn is not None:
            analysed = 0
            for fn in selected:
                name = str(fn.get("name") or "")
                try:
                    txt = disasm_fn(target, name) if disasm_fn else ""
                    if lint_fn is not None:
                        findings.extend(lint_fn(txt, name))
                    analysed += 1
                except Exception as exc:  # noqa: BLE001
                    not_analysed.append({"kernel": name, "reason": f"{type(exc).__name__}: {exc}"})
    findings.sort(key=finding_order)
    tc = Counter(f.tier for f in findings)
    exit_code = 1 if any(f.tier in (CONFIRMED, DEFINITE) for f in findings) else 0
    try:
        from airlean import __version__ as ver
    except Exception:  # noqa: BLE001
        ver = "0.0.0"
    return {
        "schema": "airlean-findings", "schema_version": 1, "airlean_version": str(ver),
        "environment": {
            "python": platform.python_version(), "macos": platform.mac_ver()[0] or None, "macos_build": None,
            "machine": platform.machine(), "gpu": None, "metal_compiler": None, "xcode": None,
            "airlean_commit": None, "libraries": [], "recorded": [],
        },
        "cwd": os.getcwd(), "exit_code": exit_code,
        "notes": [] if parsed.get("ok") else [f"metallib parse failed: {parsed.get('error', 'unknown')}"],
        "stats": {
            "total_functions": len(all_fns), "selected_functions": len(selected),
            "analysed_functions": analysed, "not_analysed_functions": len(not_analysed),
            "findings": len(findings), "confirmed": tc.get(CONFIRMED, 0),
            "definite": tc.get(DEFINITE, 0), "suspect": tc.get(SUSPECT, 0), "integrity_issues": len(integrity),
        },
        "coverage": {
            "launches": len(selected), "full": analysed, "sampled": [], "time_limited": [],
            "generated_inputs": 0, "represented": 0,
            "not_analysed": dict(Counter(e["reason"] for e in not_analysed)),
            "inter_dispatch": "not-applicable (static metallib audit)",
            "gpu_validation": "not-applicable (static metallib audit)",
            "recording": [], "recorder": [], "recorder_counts": {},
        },
        "findings": [f.to_dict() for f in findings], "not_analysed": not_analysed,
        "metallib": {
            "path": str(target), "ok": bool(parsed.get("ok")), "version": parsed.get("version"),
            "platform": parsed.get("platform"), "unique_names": parsed.get("unique_names"),
            "all_hashes_verified": parsed.get("all_hashes_verified"),
            "kinds": dict(sorted(Counter(str(fn.get("kind") or "unknown") for fn in all_fns).items())),
            "functions": [{k: fn.get(k) for k in ("name", "kind", "bc_size", "sha256", "hash_verified")} for fn in selected],
        },
    }


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="airlean metallib-audit", description="Whole-archive .metallib audit.")
    ap.add_argument("metallib", help="Path to a .metallib archive")
    ap.add_argument("-k", "--kernel", default=None, help="Regex filter on function names")
    ap.add_argument("--kind", action="append", dest="kinds", default=None)
    ap.add_argument("--no-lints", action="store_true")
    ap.add_argument("--json", nargs="?", const="-", dest="json_out", default=None)
    args = ap.parse_args(argv)
    doc = audit_metallib(args.metallib, kernel_regex=args.kernel, kinds=args.kinds, run_lints=not args.no_lints)
    payload = json.dumps(doc, indent=2) + "\n"
    if args.json_out and args.json_out != "-":
        Path(args.json_out).write_text(payload, encoding="utf-8")
    else:
        print(payload, end="")
    return int(doc["exit_code"])


if __name__ == "__main__":
    sys.exit(main())
