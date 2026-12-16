#!/usr/bin/env python3
"""Mutant testing for Lean verdict deciders and taint shadow rules (E3 / #81).

    .venv/bin/python scripts/lean_mutants.py [--list] [--group verdict|shadow|all]
                                             [--only NAME ...] [--json]

Mutates one rule at a time in `lean/AIRLean/Verdict/*.lean`, `lean/AIRLean/Sem/Shadow.lean`,
and `lean/AIRLean/Sem/Rules.lean`, then rebuilds only the affected Lean target and runs its
targeted pytest suite:

- `killed-proof`: `lake build <target>` fails because a Lean soundness theorem refutes the
  weakened rule at compile time.
- `killed-test`: `lake build <target>` succeeds and the targeted pytest suite fails.
- `survived`: `lake build <target>` succeeds AND the targeted pytest suite still passes.

Original Lean source files are always restored in `finally`, and affected Lean executables are
rebuilt from the clean sources before exiting. Exit 0 when all selected mutants are killed,
exit 1 if any mutant survives.
"""
from __future__ import annotations

import argparse
import json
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
    group: str              # "verdict" or "shadow"
    rel_path: str           # relative to REPO
    target_exe: str         # lake build target (e.g. "verdictcheck", "leaneval", "monitorcheck")
    old: str                # exact unique snippet to replace
    new: str                # mutated replacement
    tests: tuple[str, ...]  # pytest paths relative to REPO
    why: str                # what false positive or unsoundness the mutant introduces


VERDICT_TESTS = (
    "tests/test_findings.py",
    "tests/test_lean_verdict.py",
    "tests/test_rule_id_coverage.py",
    "tests/test_seal.py",
    "tests/test_buildfail.py",
    "tests/test_kernel_identity.py",
    "tests/test_stage_a.py",
    "tests/test_diffexec.py",
)

SHADOW_TESTS = (
    "tests/test_sem_tiers.py",
    "tests/test_taint_memory.py",
    "tests/test_sem_control.py",
    "tests/test_lean_monitor.py",
    "tests/test_regression_fp.py",
)

MUTANTS: tuple[Mutant, ...] = (
    # ---- lean/AIRLean/Verdict/Guards.lean ----
    Mutant(
        name="guards-sem-oob-inbounds",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Guards.lean",
        target_exe="verdictcheck",
        old="if 0 ≤ o && o + n ≤ size then",
        new="if false then",
        tests=("tests/test_findings.py",),
        why="accepts forged DEFINITE OOB whose access lies inside its allocation",
    ),
    Mutant(
        name="guards-sem-race-partner",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Guards.lean",
        target_exe="verdictcheck",
        old='if f.kind == "race" && (f.otherThread == .null || pyEq f.otherThread f.thread) then',
        new="if false then",
        tests=("tests/test_findings.py",),
        why="accepts DEFINITE race without a distinct second thread",
    ),
    Mutant(
        name="guards-sem-non-resident",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Guards.lean",
        target_exe="verdictcheck",
        old='else if f.kind == "non-resident" then',
        new="else if false then",
        tests=("tests/test_findings.py",),
        why="allows interpreter non-resident finding to bypass api-residency promotion",
    ),
    Mutant(
        name="guards-promoted-exact",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Guards.lean",
        target_exe="verdictcheck",
        old='else if !isTrue (f.d "inputs_exact") then some "CONFIRMED without a GPU replay on exact inputs"',
        new='else if false then some "CONFIRMED without a GPU replay on exact inputs"',
        tests=("tests/test_findings.py",),
        why="allows CONFIRMED OOB without exact GPU replay inputs",
    ),
    Mutant(
        name="guards-tensorop-scope",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Guards.lean",
        target_exe="verdictcheck",
        old='else if pyEq (f.d "scope_simdgroups") (f.d "launch_simdgroups") then',
        new="else if false then",
        tests=("tests/test_findings.py",),
        why="accepts tensor-op-scope launch-limit when scope matches launch SIMD-groups",
    ),
    Mutant(
        name="guards-lint-cmpxchg",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Guards.lean",
        target_exe="verdictcheck",
        old='else if !truthy (f.d "cmpxchg_line") || !truthy (f.d "predicate") then',
        new="else if false then",
        tests=("tests/test_findings.py",),
        why="accepts float-cas-compare DEFINITE without cmpxchg_line or predicate",
    ),
    Mutant(
        name="guards-symb-witness",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Guards.lean",
        target_exe="verdictcheck",
        old='if f.tier == DEFINITE && (f.d "witness_tg" == .null || !truthy (f.d "symb_condition")) then',
        new="if false then",
        tests=("tests/test_findings.py",),
        why="accepts symbolic DEFINITE without witness_tg and symb_condition",
    ),
    # ---- lean/AIRLean/Verdict/BuildFail.lean ----
    Mutant(
        name="buildfail-apple-guard",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/BuildFail.lean",
        target_exe="verdictcheck",
        old="  if isApple libPath callerImg then",
        new="  if false then",
        tests=("tests/test_buildfail.py",),
        why="promotes Apple-owned library build failure to DEFINITE",
    ),
    Mutant(
        name="buildfail-recovered-probe",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/BuildFail.lean",
        target_exe="verdictcheck",
        old="  else if exitCode == 0 then",
        new="  else if false then",
        tests=("tests/test_buildfail.py",),
        why="promotes recovered feature probe (exit 0) to DEFINITE",
    ),
    Mutant(
        name="buildfail-stderr-match",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/BuildFail.lean",
        target_exe="verdictcheck",
        old="  else if !errorMatchesExit errText fnName stderrTail then",
        new="  else if false then",
        tests=("tests/test_buildfail.py",),
        why="promotes unrelated build failure when stderr does not match",
    ),
    # ---- lean/AIRLean/Verdict/KernelIdentity.lean ----
    Mutant(
        name="kernelid-lazy-cap",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/KernelIdentity.lean",
        target_exe="verdictcheck",
        old="  else if apple || lazy || ambiguous || dispatchesInCall != 1 then .suspect",
        new="  else if apple || ambiguous || dispatchesInCall != 1 then .suspect",
        tests=("tests/test_kernel_identity.py",),
        why="promotes lazily-evaluated kernel identity mismatch to DEFINITE",
    ),
    Mutant(
        name="kernelid-ambiguous-cap",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/KernelIdentity.lean",
        target_exe="verdictcheck",
        old="  else if apple || lazy || ambiguous || dispatchesInCall != 1 then .suspect",
        new="  else if apple || lazy || dispatchesInCall != 1 then .suspect",
        tests=("tests/test_kernel_identity.py",),
        why="promotes ambiguous mark-bracket kernel identity mismatch to DEFINITE",
    ),
    # ---- lean/AIRLean/Verdict/StageA.lean ----
    Mutant(
        name="stagea-validation-exact",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/StageA.lean",
        target_exe="verdictcheck",
        old="  if OOB.contains (findingKind r.op) && exact && about r kernel && !late &&",
        new="  if OOB.contains (findingKind r.op) && true && about r kernel && !late &&",
        tests=("tests/test_lean_verdict.py",),
        why="confirms stage A GPU validation finding on inexact inputs",
    ),
    Mutant(
        name="stagea-nondet-atomics",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/StageA.lean",
        target_exe="verdictcheck",
        old="  if exact && plainOk && atomics == some false && differs then",
        new="  if exact && plainOk && true && differs then",
        tests=("tests/test_lean_verdict.py",),
        why="confirms stage A nondeterminism race on a kernel with atomics",
    ),
    # ---- lean/AIRLean/Verdict/Seal.lean ----
    Mutant(
        name="seal-tier-rank",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Seal.lean",
        target_exe="verdictcheck",
        old="  decide (tierRank r.tier ≤ tierRank c.tier) &&",
        new="  true &&",
        tests=("tests/test_seal.py",),
        why="allows a DEFINITE seal record to authorize a CONFIRMED report finding",
    ),
    Mutant(
        name="seal-authorized-decider",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Seal.lean",
        target_exe="verdictcheck",
        old="  (allowed c).contains (r.decider, r.source) &&",
        new="  true &&",
        tests=("tests/test_seal.py",),
        why="allows any decider seal record to authorize an unrelated finding source",
    ),
    # ---- lean/AIRLean/Sem/Shadow.lean (taint shadow) ----
    Mutant(
        name="shadow-lvl-join-drop-gen",
        group="shadow",
        rel_path="lean/AIRLean/Sem/Shadow.lean",
        target_exe="monitorcheck",
        old="def Lvl.join : Lvl → Lvl → Lvl\n  | .exact, b => b\n  | a, .exact => a",
        new="def Lvl.join : Lvl → Lvl → Lvl\n  | .exact, _ => .exact\n  | a, .exact => a",
        tests=("tests/test_sem_tiers.py", "tests/test_lean_monitor.py"),
        why="drops taint when joining exact with generated/approx value",
    ),
    Mutant(
        name="shadow-bits-exact-ignore-varies",
        group="shadow",
        rel_path="lean/AIRLean/Sem/Shadow.lean",
        target_exe="monitorcheck",
        old="def Sh.bitsExact (s : Sh) : Bool := s.lvl == .exact && s.bad.all fun b => !b.kind.varies && !b.taint",
        new="def Sh.bitsExact (s : Sh) : Bool := s.lvl == .exact",
        tests=("tests/test_sem_tiers.py", "tests/test_lean_monitor.py"),
        why="treats varying undef/uninit bits as exact for sdiv-overflow",
    ),
    Mutant(
        name="shadow-raise-path-taint",
        group="shadow",
        rel_path="lean/AIRLean/Sem/Shadow.lean",
        target_exe="monitorcheck",
        old="def Sh.raise (s : Sh) : Sh := { lvl := .both, bad := s.bad.map ({ · with taint := true }) }",
        new="def Sh.raise (s : Sh) : Sh := s",
        tests=("tests/test_sem_control.py", "tests/test_lean_monitor.py"),
        why="drops path taint when storing/assigning under a tainted branch",
    ),
    Mutant(
        name="shadow-approx-op",
        group="shadow",
        rel_path="lean/AIRLean/Sem/Shadow.lean",
        target_exe="monitorcheck",
        old="def Sh.approx (s : Sh) : Sh := { lvl := s.lvl.join .apx, bad := s.bad.map ({ · with taint := true }) }",
        new="def Sh.approx (s : Sh) : Sh := s",
        tests=("tests/test_sem_tiers.py", "tests/test_lean_monitor.py"),
        why="drops approximate-operation taint",
    ),
    Mutant(
        name="shadow-freeze-drop-stale",
        group="shadow",
        rel_path="lean/AIRLean/Sem/Shadow.lean",
        target_exe="leaneval",
        old="def Kind.keptByFreeze : Kind → Bool\n  | .inactive | .stale | .race => true",
        new="def Kind.keptByFreeze : Kind → Bool\n  | .race => true",
        tests=("tests/test_sem_extent.py", "tests/test_lean_monitor.py"),
        why="lets LLVM freeze erase hardware inactive-lane/stale garbage",
    ),
    # ---- lean/AIRLean/Sem/Rules.lean (monitor verdict rules) ----
    Mutant(
        name="rules-tier-ignore-path",
        group="shadow",
        rel_path="lean/AIRLean/Sem/Rules.lean",
        target_exe="monitorcheck",
        old="def tierOf (p : Path) (s : Sh) : Tier := if !p.high && s.isExact then .definite else .suspect",
        new="def tierOf (p : Path) (s : Sh) : Tier := if s.isExact then .definite else .suspect",
        tests=("tests/test_sem_control.py", "tests/test_lean_monitor.py"),
        why="ignores path taint when deciding DEFINITE fault tier",
    ),
    Mutant(
        name="rules-oob-ignore-roundtrip",
        group="shadow",
        rel_path="lean/AIRLean/Sem/Rules.lean",
        target_exe="monitorcheck",
        old="def oobTier (p : Path) (addr : Sh) (roundtrip : Bool) : Tier :=\n  if roundtrip then .suspect else tierOf p addr",
        new="def oobTier (p : Path) (addr : Sh) (roundtrip : Bool) : Tier :=\n  tierOf p addr",
        tests=("tests/test_sem_tiers.py", "tests/test_lean_monitor.py"),
        why="promotes gep-roundtrip OOB to DEFINITE",
    ),
    Mutant(
        name="rules-unreachable-ignore-path",
        group="shadow",
        rel_path="lean/AIRLean/Sem/Rules.lean",
        target_exe="monitorcheck",
        old="def unreachableTier (p : Path) : Tier := if p.high then .suspect else .definite",
        new="def unreachableTier (p : Path) : Tier := .definite",
        tests=("tests/test_sem_control.py", "tests/test_lean_monitor.py"),
        why="promotes unreachable on a tainted path to DEFINITE",
    ),
)


def validate_mutants(mutants: tuple[Mutant, ...] = MUTANTS) -> list[str]:
    """Check that every mutant's file exists, its `old` snippet matches uniquely, and its test
    files exist. Returns a list of problems (empty when valid)."""
    problems: list[str] = []
    seen: set[str] = set()
    for m in mutants:
        if m.name in seen:
            problems.append(f"duplicate mutant name: {m.name}")
        seen.add(m.name)
        p = REPO / m.rel_path
        if not p.is_file():
            problems.append(f"{m.name}: missing file {m.rel_path}")
            continue
        text = p.read_text()
        n = text.count(m.old)
        if n != 1:
            problems.append(f"{m.name}: expected 1 match in {m.rel_path}, found {n}")
        if m.old == m.new:
            problems.append(f"{m.name}: old == new")
        for t in m.tests:
            if not (REPO / t).is_file():
                problems.append(f"{m.name}: missing test file {t}")
    return problems


@dataclass
class MutantResult:
    name: str
    group: str
    status: str       # "killed-proof", "killed-test", "survived"
    seconds: float
    detail: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "group": self.group,
            "status": self.status,
            "seconds": round(self.seconds, 2),
            "detail": self.detail,
        }


def run_mutant(m: Mutant, *, py: str = sys.executable, build_timeout: float = 180.0,
               test_timeout: float = 120.0) -> MutantResult:
    """Apply `m`, rebuild its Lean target, run its tests, and ALWAYS restore the source file."""
    p = REPO / m.rel_path
    orig = p.read_text()
    if orig.count(m.old) != 1:
        raise ValueError(f"{m.name}: snippet no longer unique in {m.rel_path}")
    t0 = time.monotonic()
    try:
        p.write_text(orig.replace(m.old, m.new, 1))
        b = subprocess.run(
            ["lake", "build", m.target_exe],
            cwd=LEAN, capture_output=True, text=True, timeout=build_timeout,
        )
        if b.returncode != 0:
            err_line = next(
                (ln.strip() for ln in (b.stdout + "\n" + b.stderr).splitlines() if "error:" in ln),
                f"lake build {m.target_exe} exit {b.returncode}",
            )
            return MutantResult(m.name, m.group, "killed-proof", time.monotonic() - t0, err_line[:200])

        t = subprocess.run(
            [py, "-m", "pytest", "-q", "-x", "--tb=short", *m.tests],
            cwd=REPO, capture_output=True, text=True, timeout=test_timeout,
        )
        if t.returncode != 0:
            fail_line = next(
                (ln.strip() for ln in (t.stdout + "\n" + t.stderr).splitlines() if ln.startswith("FAILED ")),
                f"pytest exit {t.returncode}",
            )
            return MutantResult(m.name, m.group, "killed-test", time.monotonic() - t0, fail_line[:200])

        return MutantResult(m.name, m.group, "survived", time.monotonic() - t0,
                            f"passed {m.target_exe} + {' '.join(m.tests)}")
    finally:
        p.write_text(orig)


def run_mutants(selected: list[Mutant], *, py: str = sys.executable) -> list[MutantResult]:
    """Run all `selected` mutants and restore clean Lean executables afterwards."""
    results: list[MutantResult] = []
    touched_exes: set[str] = set()
    try:
        for m in selected:
            touched_exes.add(m.target_exe)
            results.append(run_mutant(m, py=py))
    finally:
        if touched_exes:
            subprocess.run(["lake", "build", *sorted(touched_exes)], cwd=LEAN, check=False,
                           capture_output=True, text=True, timeout=300)
    return results


def summarize(results: list[MutantResult]) -> dict[str, Any]:
    total = len(results)
    killed_proof = sum(1 for r in results if r.status == "killed-proof")
    killed_test = sum(1 for r in results if r.status == "killed-test")
    survived = [r for r in results if r.status == "survived"]
    kill_rate = (killed_proof + killed_test) / total if total else 1.0
    return {
        "total": total,
        "killed": killed_proof + killed_test,
        "killed_proof": killed_proof,
        "killed_test": killed_test,
        "survived": len(survived),
        "kill_rate": round(kill_rate, 4),
        "results": [r.to_dict() for r in results],
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Lean verdict & taint-shadow mutant testing (E3).")
    ap.add_argument("--list", action="store_true", help="list mutants and exit")
    ap.add_argument("--group", choices=("verdict", "shadow", "all"), default="all")
    ap.add_argument("--only", nargs="*", help="run only named mutants")
    ap.add_argument("--json", action="store_true", help="emit JSON report")
    args = ap.parse_args(argv)

    problems = validate_mutants()
    if problems:
        for pr in problems:
            print(f"INVALID MUTANT: {pr}", file=sys.stderr)
        return 2

    selected = [m for m in MUTANTS if args.group == "all" or m.group == args.group]
    if args.only:
        want = set(args.only)
        selected = [m for m in selected if m.name in want]
        unknown = want - {m.name for m in selected}
        if unknown:
            print(f"unknown mutant(s): {sorted(unknown)}", file=sys.stderr)
            return 2

    if args.list:
        for m in selected:
            print(f"{m.name:34s} [{m.group:7s}] {m.target_exe:13s} {m.rel_path}  -- {m.why}")
        return 0

    results = run_mutants(selected)
    rep = summarize(results)
    if args.json:
        print(json.dumps(rep, indent=2))
    else:
        print(f"lean-mutants: {rep['killed']}/{rep['total']} killed ({rep['kill_rate'] * 100:.1f}%: "
              f"{rep['killed_proof']} by Lean proof, {rep['killed_test']} by pytest, "
              f"{rep['survived']} survived)")
        for r in results:
            print(f"  {r.status:12s} {r.name:34s} ({r.seconds:5.1f}s) {r.detail}")
    return 1 if rep["survived"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
