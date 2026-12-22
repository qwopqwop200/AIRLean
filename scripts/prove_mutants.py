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


def run_mutant(m: Mutant, *, proof_only: bool = False) -> dict[str, Any]:
    path = REPO / m.rel_path
    orig = path.read_text(encoding="utf-8")
    _check_unique(m)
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
            diag_line = next(
                (ln.strip() for ln in build_log.splitlines() if "error:" in ln and ".lean:" in ln),
                None,
            )
            if rc_norm < 0 or diag_line is None:
                err_line = next(
                    (ln.strip() for ln in build_log.splitlines() if "error:" in ln or ln.strip()),
                    f"lake build exit {rc_norm}",
                )
                return {
                    "name": m.name,
                    "status": "error",
                    "seconds": round(time.monotonic() - t0, 2),
                    "why": m.why,
                    "detail": f"lake build exit {rc_build}: {err_line}"[:200],
                    "tail": build_log[-1200:],
                }
            return {
                "name": m.name,
                "status": "killed-proof",
                "seconds": round(time.monotonic() - t0, 2),
                "why": m.why,
                "detail": diag_line[:200],
            }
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
