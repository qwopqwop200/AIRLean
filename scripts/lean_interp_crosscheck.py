#!/usr/bin/env python3
"""Compare compiled Lean decider executables against `lake env lean --run` (interpreter) (D6 / #68).

Runs a suite of golden request payloads through both:
  1. the compiled native binary (`lean/.lake/build/bin/<exe>`), and
  2. the Lean interpreter (`lake env lean --run <Root>.lean`)

and verifies that every output line matches exactly. This checks that Lean's native code
generator agrees with the interpreter on the decider paths.

Exit 0 when every decider and golden case agrees, 1 on any mismatch or failure.
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO / "lean"
BIN_DIR = LEAN_DIR / ".lake" / "build" / "bin"


def golden_cases() -> list[tuple[str, str, list[str]]]:
    """Return ``[(exe_name, root_lean_file, stdin_lines)]`` covering core Lean deciders."""
    return [
        (
            "verdictcheck",
            "VerdictCheck.lean",
            [
                json.dumps({"op": "tables"}),
                json.dumps({
                    "op": "guard",
                    "finding": {
                        "kind": "oob-read",
                        "tier": "definite",
                        "kernel": "k",
                        "details": {"source": "sem", "offset": 16, "bytes": 4, "size": 16},
                    },
                }),
                json.dumps({
                    "op": "guard",
                    "finding": {
                        "kind": "oob-read",
                        "tier": "definite",
                        "kernel": "k",
                        "details": {"source": "sem", "offset": 4, "bytes": 4, "size": 16},
                    },
                }),
                json.dumps({
                    "op": "hw_gate",
                    "finding": {"kind": "dispatch-race", "tier": "definite", "kernel": "k",
                                "details": {"rule": "dispatch-race"}},
                    "family": "Apple9", "macos": "27.2", "macos_build": "26B123", "chip": "Apple M4 Pro",
                }),
                json.dumps({
                    "op": "hw_gate",
                    "finding": {"kind": "dispatch-race", "tier": "definite", "kernel": "k",
                                "details": {"rule": "dispatch-race"}},
                    "family": "Apple8", "macos": "26.1", "macos_build": "25A100", "chip": "Apple M2",
                }),
                json.dumps({
                    "op": "observed",
                    "kind": "ggml-exact",
                    "exact": True,
                    "reps": 3,
                    "ref_within": True,
                    "fresh": "REPRODUCED",
                    "apple_code": False,
                }),
                json.dumps({
                    "op": "kernel-identity",
                    "matched": False,
                    "lazy": False,
                    "ambiguous": False,
                    "dispatches_in_call": 1,
                    "apple_code": False,
                }),
            ],
        ),
        (
            "coveragecheck",
            "CoverageCheck.lean",
            [
                json.dumps({
                    "sem": True,
                    "launches": [
                        ["chosen", ["ok", "", "", "k.ll", True, 4, 4, False, True], None],
                        ["filtered", None, None],
                    ],
                }),
                json.dumps({
                    "sem": True,
                    "launches": [
                        ["chosen", ["time_limit", "", "", "k.ll", True, 2, 16, True, True], None],
                    ],
                }),
            ],
        ),
        (
            "fuzzcheck",
            "FuzzCheck.lean",
            [
                "id=c1 op=add dt=f32 gpu=1.5 ref=1.5 x=0.5 y=1.0",
                "id=c2 op=add dt=f32 gpu=9.0 ref=1.5 x=0.5 y=1.0",
                "id=c3 op=mul dt=f16 gpu=6.0 ref=6.0 x=2.0 y=3.0",
            ],
        ),
        (
            "apicheck",
            "ApiCheck.lean",
            [
                json.dumps({
                    "cbs": [],
                    "releases": [],
                    "concurrent": [[10, 20], [10, 10]],
                    "validation": [
                        "Compute Function(k): missing Buffer binding at index 1 for in[0].",
                        "unrelated warning",
                    ],
                    "residency": [],
                }),
            ],
        ),
        (
            "nancheck",
            "NanCheck.lean",
            [
                json.dumps({
                    "op": "birth",
                    "inst": "fdiv",
                    "callee": "",
                    "kind": "float",
                    "operands": [[0], [0]],
                    "result": [0x7FC00000],
                }),
                json.dumps({
                    "op": "origin",
                    "launches": [],
                }),
            ],
        ),
    ]


def _run_compiled(exe: str, payload: str, timeout: float) -> list[str]:
    bin_path = BIN_DIR / exe
    if not bin_path.exists():
        raise RuntimeError(f"missing compiled binary: {bin_path}")
    p = subprocess.run([str(bin_path)], input=payload, capture_output=True, text=True, timeout=timeout)
    if p.returncode != 0:
        raise RuntimeError(f"{exe} failed (exit {p.returncode}): {p.stderr[-500:]}")
    return p.stdout.splitlines()


def _run_interpreted(root_lean: str, payload: str, timeout: float) -> list[str]:
    p = subprocess.run(
        ["lake", "env", "lean", "--run", root_lean],
        cwd=LEAN_DIR,
        input=payload,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    if p.returncode != 0:
        raise RuntimeError(f"lean --run {root_lean} failed (exit {p.returncode}): {p.stderr[-500:]}")
    return p.stdout.splitlines()


def _equal_line(a: str, b: str) -> bool:
    if a == b:
        return True
    try:
        return json.loads(a) == json.loads(b)
    except json.JSONDecodeError:
        return False


def compare_deciders(
    cases: list[tuple[str, str, list[str]]] | None = None,
    *,
    timeout: float = 120.0,
) -> tuple[int, list[str]]:
    """Run compiled vs interpreted deciders; return ``(total_cases, mismatches)``."""
    suite = cases if cases is not None else golden_cases()
    total = 0
    mismatches: list[str] = []
    for exe, root_lean, lines in suite:
        payload = "\n".join(lines) + "\n"
        comp = _run_compiled(exe, payload, timeout=timeout)
        interp = _run_interpreted(root_lean, payload, timeout=timeout)
        if len(comp) != len(interp) or len(comp) != len(lines):
            mismatches.append(
                f"{exe}: line count mismatch (expected {len(lines)}, compiled {len(comp)}, interp {len(interp)})"
            )
            continue
        for i, (c_line, i_line) in enumerate(zip(comp, interp)):
            total += 1
            if not _equal_line(c_line, i_line):
                mismatches.append(f"{exe}[{i}]: compiled={c_line[:160]} != interp={i_line[:160]}")
    return total, mismatches


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--only", nargs="*", help="subset of decider names to check")
    ap.add_argument("--timeout", type=float, default=120.0)
    a = ap.parse_args(argv)
    suite = golden_cases()
    if a.only:
        want = set(a.only)
        suite = [c for c in suite if c[0] in want]
        if not suite:
            print(f"error: no matching deciders for {sorted(want)}", file=sys.stderr)
            return 2
    total, bad = compare_deciders(suite, timeout=a.timeout)
    if bad:
        for m in bad:
            print(f"MISMATCH: {m}", file=sys.stderr)
        print(f"lean interp crosscheck FAILED: {len(bad)} mismatch(es) across {total} golden case(s)", file=sys.stderr)
        return 1
    print(f"lean interp crosscheck ok: {len(suite)} deciders, {total} golden cases matched")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
