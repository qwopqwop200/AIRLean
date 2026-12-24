#!/usr/bin/env python3
"""Mutant testing for `airlean prove` soundness gates (`lean/AIRLean/Prove/` and `Cmd/ProveCheck.lean`).

    .venv/bin/python scripts/prove_mutants.py [--list] [--only NAME ...] [--proof-only] [--json]

Mutates one soundness check at a time in `lean/AIRLean/Prove/Goal.lean` and
`lean/Cmd/ProveCheck.lean`, then rebuilds `airlean-bin` and runs the targeted `airlean prove`
pytest suite:

- `killed-proof`: `lake build airlean-bin` fails because a Lean theorem (`Prove.Sound` /
  `Prove.SoundAux`) refutes the weakened check at compile time.
- `killed-test`: `lake build airlean-bin` succeeds and the targeted pytest suite fails.
- `survived`: `lake build airlean-bin` succeeds AND the targeted pytest suite still passes.

Original Lean source files are always restored in `finally`, and `airlean-bin` is rebuilt from
clean sources before exiting. Exit 0 when all selected mutants are killed, exit 1 if any survive.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

REPO = Path(__file__).resolve().parents[1]
LEAN = REPO / "lean"


@dataclass(frozen=True)
class Mutant:
    name: str
    rel_path: str
    old: str
    new: str
    tests: tuple[str, ...]
    why: str


PROVE_TESTS = (
    "tests/symb/test_prove.py",
    "tests/symb/test_prove_cache_vacuity.py",
    "tests/symb/test_prove_crossrace_perf_cli.py",
)

MUTANTS: tuple[Mutant, ...] = (
    Mutant(
        name="goal-skip-spec-typed",
        rel_path="lean/AIRLean/Prove/Goal.lean",
        old="def proveOKSym (s : Sym) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=\n  proveOKCore s proof && specTyped s",
        new="def proveOKSym (s : Sym) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=\n  proveOKCore s proof",
        tests=PROVE_TESTS,
        why="accepts proveOKSym without verifying specTyped (breaks copySpec_val soundness)",
    ),
    Mutant(
        name="goal-skip-lrat-check",
        rel_path="lean/AIRLean/Prove/Goal.lean",
        old="| .node _ => Std.Tactic.BVDecide.LRAT.check proof (pf.cnfOf st)",
        new="| .node _ => true",
        tests=PROVE_TESTS,
        why="accepts any goal in checkGoalArg without checking LRAT proof",
    ),
    Mutant(
        name="goal-skip-simp-imm-parity",
        rel_path="lean/AIRLean/Prove/Goal.lean",
        old="        if proof.isEmpty then v % 2 == 1",
        new="        if proof.isEmpty then true",
        tests=PROVE_TESTS,
        why="treats constant-false simplified goal (.imm 0) as proved",
    ),
    Mutant(
        name="goal-skip-dag-wf",
        rel_path="lean/AIRLean/Prove/Goal.lean",
        old="def proveHeaderOK (s : Sym) : Bool :=\n  s.dag.wfB && s.dag.outputs.toList.all (fun (k, _) => s.nReq ≤ k) && specTyped s",
        new="def proveHeaderOK (s : Sym) : Bool :=\n  true",
        tests=PROVE_TESTS,
        why="skips DAG well-formedness, output-ordering, and specTyped header checks",
    ),
    Mutant(
        name="provecheck-skip-header-gate",
        rel_path="lean/Cmd/ProveCheck.lean",
        old="  unless proveHeaderOK s do\n    unknown \"internal: symbolic DAG or spec typing check failed\" base",
        new="  if false then\n    unknown \"internal: symbolic DAG or spec typing check failed\" base",
        tests=PROVE_TESTS,
        why="bypasses proveHeaderOK gate in ProveCheck.run",
    ),
    Mutant(
        name="provecheck-trust-cache-without-lrat",
        rel_path="lean/Cmd/ProveCheck.lean",
        old="          match proofSteps cproof with\n          | some steps => if LRAT.check steps cnf then some steps else none",
        new="          match proofSteps cproof with\n          | some steps => some steps",
        tests=("tests/symb/test_prove_cache_vacuity.py",),
        why="accepts corrupted cached LRAT proof without re-running LRAT.check",
    ),
    Mutant(
        name="provecheck-skip-vacuity-check",
        rel_path="lean/Cmd/ProveCheck.lean",
        old="  if reqs.isEmpty || samplesPassedReq > 0 then",
        new="  if true then",
        tests=("tests/symb/test_prove_cache_vacuity.py",),
        why="silences vacuous precondition detection when requires is unsatisfiable",
    ),
)


def _check_unique(m: Mutant) -> None:
    src = (REPO / m.rel_path).read_text(encoding="utf-8")
    n = src.count(m.old)
    if n != 1:
        raise RuntimeError(f"mutant {m.name!r}: expected 1 match in {m.rel_path}, found {n}")


def _lake_build() -> tuple[int | None, str]:
    try:
        r = subprocess.run(
            ["lake", "build", "airlean-bin"],
            cwd=LEAN,
            capture_output=True,
            text=True,
            timeout=300,
        )
    except subprocess.TimeoutExpired:
        return None, "lake build timed out after 300s"
    return r.returncode, r.stdout + "\n" + r.stderr


def _run_tests(tests: tuple[str, ...]) -> tuple[int | None, str]:
    env = os.environ.copy()
    env.setdefault("AIRLEAN_PROVE_NO_CACHE", "1")
    try:
        r = subprocess.run(
            [sys.executable, "-m", "pytest", "-q", "-x", *tests],
            cwd=REPO,
            env=env,
            capture_output=True,
            text=True,
            timeout=300,
        )
    except subprocess.TimeoutExpired:
        return None, "pytest timed out after 300s"
    return r.returncode, (r.stdout + "\n" + r.stderr)[-1200:]


# Error substrings indicating a compiler crash, parse/syntax error, missing import,
# kernel error, or resource exhaustion rather than a genuine Lean proof refutation.
# Any mutant build failing with one of these is classified as `"error"`, never `"killed-proof"`.
NON_KILL_ERROR_MARKERS: tuple[str, ...] = (
    "maxRecDepth",
    "maximum recursion depth",
    "recursion_depth_exceeded",
    "deterministic timeout",
    "(deterministic) timeout",
    "maximum number of heartbeats",
    "heartbeat_limit_exceeded",
    "(kernel)",
    "unexpected token",
    "expected token",
    "expected '",
    "expected command",
    "unexpected end of input",
    "unknown identifier",
    "unknown constant",
    "unknown module",
    "unknown namespace",
    "unknown tactic",
    "import failed",
    "invalid import",
    "bad import",
    "SIGKILL",
    "SIGSEGV",
    "Segmentation fault",
    "Killed: 9",
    "PANIC",
    "internal exception",
    "out of memory",
)

# Case-insensitive diagnostic substrings produced by Lean 4 when a theorem/proof fails
# to type-check or a tactic fails to close a goal because a mutated definition broke
# the proof obligation.
EXPECTED_PROOF_FAILURE_MARKERS: tuple[str, ...] = (
    "type mismatch",
    "unsolved goals",
    "failed to synthesize",
    "tactic '",
    "tactic `",
    "application type mismatch",
    "declaration has metavariables",
    "function expected",
    "made no progress",
    "not definitionally equal",
    "omega could not prove",
    "did not find instance",
    "failed to rewrite",
    "could not unify",
    "cannot be proved",
    "failed to prove",
    "failed to show",
    "is expected to have type",
    "no goals to be solved",
)

_LAKE_DIAG_RE = re.compile(r"^\s*error:\s+([^\s:]+\.lean):(\d+):\d+:\s*(.*)$")
_LEAN_DIAG_RE = re.compile(r"^\s*([^\s:]+\.lean):(\d+):\d+:\s*error:\s*(.*)$")


def _norm_lean_path(path: str) -> str:
    s = path.replace("\\", "/")
    while s.startswith("./"):
        s = s[2:]
    if "/lean/" in s:
        s = s.split("/lean/", 1)[1]
    elif s.startswith("lean/"):
        s = s[len("lean/"):]
    return s


def _parse_lean_diagnostics(output: str) -> list[tuple[str, int, str]]:
    """Return `(file_path, line_no, raw_line)` for each Lean file error diagnostic."""
    diags: list[tuple[str, int, str]] = []
    for raw in output.splitlines():
        m = _LAKE_DIAG_RE.match(raw) or _LEAN_DIAG_RE.match(raw)
        if m is not None:
            diags.append((m.group(1), int(m.group(2)), raw.strip()))
    return diags


def classify_proof_kill(
    returncode: int | None,
    output: str,
    *,
    mutated_file: str | None = None,
    expected_proof_file: str | None = None,
    mutated_lines: tuple[int, int] | None = None,
) -> tuple[str, str]:
    """Classify a failed `lake build` on a mutated Lean file as `"killed-proof"` or `"error"`.

    Requires `returncode == 1`, zero non-proof crash/parse/timeout/kernel markers, at least one
    Lean file diagnostic with a genuine proof/type-mismatch marker, and (when specified) a
    diagnostic in `expected_proof_file` or outside the mutated definition's line span.
    """
    if returncode != 1:
        fallback = next(
            (ln.strip() for ln in output.splitlines() if "error:" in ln or ln.strip()),
            f"lake build exit {returncode}",
        )
        return ("error", f"lake build exit {returncode} (expected 1): {fallback}"[:200])

    for marker in NON_KILL_ERROR_MARKERS:
        if marker in output:
            first_line = next((ln.strip() for ln in output.splitlines() if marker in ln), marker)
            return ("error", f"non-proof error marker {marker!r}: {first_line}"[:200])

    diags = _parse_lean_diagnostics(output)
    if not diags:
        fallback = next(
            (ln.strip() for ln in output.splitlines() if "error:" in ln or ln.strip()),
            "no Lean file diagnostic",
        )
        return ("error", f"lake build exit 1 without Lean file diagnostic: {fallback}"[:200])

    lower_out = output.lower()
    if not any(m in lower_out for m in EXPECTED_PROOF_FAILURE_MARKERS):
        return (
            "error",
            f"no recognized proof/type-mismatch marker in diagnostic: {diags[0][2]}"[:200],
        )

    if expected_proof_file is not None:
        want = _norm_lean_path(expected_proof_file)
        matching = [d for d in diags if _norm_lean_path(d[0]) == want]
        if not matching:
            seen_files = sorted({_norm_lean_path(d[0]) for d in diags})
            return (
                "error",
                f"no diagnostic in expected proof file {want} (saw {seen_files})"[:200],
            )
        return ("killed-proof", matching[0][2][:200])

    if mutated_file is not None and mutated_lines is not None:
        mut_norm = _norm_lean_path(mutated_file)
        lo, hi = mutated_lines
        outside = [
            d for d in diags
            if _norm_lean_path(d[0]) != mut_norm or not (lo <= d[1] <= hi)
        ]
        if not outside:
            return (
                "error",
                f"diagnostic only inside mutated definition span {mut_norm}:{lo}-{hi}: {diags[0][2]}"[:200],
            )
        return ("killed-proof", outside[0][2][:200])

    return ("killed-proof", diags[0][2][:200])


def run_mutant(m: Mutant, *, proof_only: bool = False) -> dict[str, Any]:
    path = REPO / m.rel_path
    orig = path.read_text(encoding="utf-8")
    _check_unique(m)
    mut_pos = orig.index(m.old)
    mut_start = orig[:mut_pos].count("\n") + 1
    mutated_lines = (mut_start, mut_start + m.new.count("\n"))
    t0 = time.monotonic()
    try:
        path.write_text(orig.replace(m.old, m.new, 1), encoding="utf-8")
        rc_build, build_log = _lake_build()
        rc_norm = (0 if rc_build else 1) if isinstance(rc_build, bool) else rc_build
        if rc_norm != 0:
            if rc_norm is None:
                return {
                    "name": m.name,
                    "status": "error",
                    "seconds": round(time.monotonic() - t0, 2),
                    "why": m.why,
                    "detail": build_log[:200],
                }
            status, detail = classify_proof_kill(
                rc_norm,
                build_log,
                mutated_file=m.rel_path,
                mutated_lines=mutated_lines,
            )
            res: dict[str, Any] = {
                "name": m.name,
                "status": status,
                "seconds": round(time.monotonic() - t0, 2),
                "why": m.why,
                "detail": detail,
            }
            if status == "error":
                res["tail"] = build_log[-1200:]
            return res
        if proof_only:
            return {
                "name": m.name,
                "status": "survived",
                "seconds": round(time.monotonic() - t0, 2),
                "why": m.why,
                "tail": "built airlean-bin cleanly (proof-only mode)",
            }
        rc, test_log = _run_tests(m.tests)
        if rc == 0:
            status = "survived"
        elif rc == 1:
            status = "killed-test"
        else:
            status = "error"
        return {
            "name": m.name,
            "status": status,
            "seconds": round(time.monotonic() - t0, 2),
            "why": m.why,
            "tail": "" if status == "killed-test" else test_log,
        }
    finally:
        path.write_text(orig, encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Mutant testing for airlean prove soundness gates.")
    ap.add_argument("--list", action="store_true", help="List mutants and verify unique source anchors.")
    ap.add_argument("--only", action="append", default=[], help="Run only named mutant(s) (repeatable).")
    ap.add_argument("--proof-only", action="store_true", help="Only check compile-time Lean proof kills.")
    ap.add_argument("--json", action="store_true", help="Print JSON summary.")
    args = ap.parse_args(argv)

    selected = list(MUTANTS)
    if args.only:
        want = set(args.only)
        selected = [m for m in MUTANTS if m.name in want]
        missing = want - {m.name for m in selected}
        if missing:
            print(f"unknown mutant(s): {sorted(missing)}", file=sys.stderr)
            return 2

    for m in selected:
        _check_unique(m)

    if args.list:
        if args.json:
            print(json.dumps([{"name": m.name, "path": m.rel_path, "why": m.why} for m in selected], indent=2))
        else:
            for m in selected:
                print(f"{m.name:40s} {m.rel_path}  ({m.why})")
        return 0

    results = []
    try:
        for m in selected:
            res = run_mutant(m, proof_only=args.proof_only)
            results.append(res)
            if not args.json:
                print(f"[{res['status']:12s}] {res['name']} ({res['seconds']}s)")
    finally:
        _lake_build()

    survived = [r for r in results if r["status"] == "survived"]
    errors = [r for r in results if r["status"] == "error"]
    killed = [r for r in results if r["status"] in ("killed-proof", "killed-test")]
    if args.json:
        print(json.dumps({
            "total": len(results),
            "killed": len(killed),
            "survived": len(survived),
            "error": len(errors),
            "results": results,
        }, indent=2))
    else:
        print(f"prove_mutants: {len(killed)}/{len(results)} killed, {len(survived)} survived, {len(errors)} error")
    return 1 if (survived or errors) else 0


if __name__ == "__main__":
    raise SystemExit(main())
