#!/usr/bin/env python3
"""Lean decider verification harness: compiled-vs-interpreter cross-check (`crosscheck`) and
mutant testing (`mutants`).

Usage:
    python3 scripts/lean_verify.py crosscheck [--timeout 120]
    python3 scripts/lean_verify.py mutants [--list] [--group ...] [--only NAME ...] [--proof-only] [--json]
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

REPO = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO / "lean"
BIN_DIR = LEAN_DIR / ".lake" / "build" / "bin"

_CLEAN_LL = """\
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-n8:16:32:64"
target triple = "air64-apple-macosx14.0.0"

define void @k(i32 addrspace(1)* %out, i32 addrspace(1)* %in, i32 %gid) {
entry:
  %i = and i32 %gid, 3
  %q = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %i
  %v = load i32, i32 addrspace(1)* %q, align 4
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 %v, i32 addrspace(1)* %p, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1}
!5 = !{i32 2, !"air.thread_position_in_grid"}
"""

_OVF_NOINLINE_LL = """\
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-n8:16:32:64"
target triple = "air64-apple-macosx14.0.0"

define i32 @idx_helper(i32 %a, i32 %b) noinline {
entry:
  %p = mul i32 %a, %b
  ret i32 %p
}

define void @k(i32 addrspace(1)* %out, i32 %gid) {
entry:
  %idx = call i32 @idx_helper(i32 %gid, i32 100000)
  %ext = zext i32 %idx to i64
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 %ext
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1}
!4 = !{i32 1, !"air.thread_position_in_grid"}
"""

_BUGGY_LL = """\
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-n8:16:32:64"
target triple = "air64-apple-macosx14.0.0"

define void @k(i32 addrspace(1)* %out, i32 addrspace(1)* %in, i32 %gid) {
entry:
  %i = add i32 %gid, 4
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1}
!5 = !{i32 2, !"air.thread_position_in_grid"}
"""

_PROVE_SPEC = """\
kernel k
grid 4
threadgroup 4
buffer 0 out u32[4]
buffer 1 in u32[4]
ensure for i in 0..4: out[i] == in[i]
"""


def _find_cadical() -> str | None:
    """Locate Lean's bundled cadical (or system cadical) without importing airlean."""
    elan = shutil.which("elan") or str(Path.home() / ".elan" / "bin" / "elan")
    try:
        r = subprocess.run([elan, "which", "cadical"], cwd=LEAN_DIR, capture_output=True, text=True, timeout=10)
        if r.returncode == 0 and r.stdout.strip():
            return r.stdout.strip()
    except (OSError, subprocess.SubprocessError):
        pass
    return shutil.which("cadical")


def golden_cases() -> list[tuple[str, str, list[str]]]:
    """Return ``[(exe_name, cmd_lean_file, stdin_lines)]`` covering stdin-driven Lean deciders."""
    return [
        (
            "verdictcheck",
            "Cmd/VerdictCheck.lean",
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
                    "path": "ggml-exact",
                    "kernel": "k",
                    "exact_op": True,
                    "exact_fill": True,
                    "cpu_consistent": True,
                    "exact_diff": 1,
                    "reps": 3,
                    "fresh": "REPRODUCED",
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
            "Cmd/CoverageCheck.lean",
            [
                json.dumps({
                    "sem": True,
                    "launches": [
                        ["chosen", ["ok", "", "", True, True, 4, 4, False, True], False, None],
                        ["filtered", None, False, None],
                    ],
                }),
                json.dumps({
                    "sem": True,
                    "launches": [
                        ["chosen", ["time_limit", "", "", True, True, 2, 16, True, True], False, None],
                    ],
                }),
                json.dumps({"below": [1, 2, 3, 4]}),
            ],
        ),
        (
            "fuzzcheck",
            "Cmd/FuzzCheck.lean",
            [
                "id=c0 op=torch.right_shift dt=int32 odt=int32 gpu=-12 ref=-1 x=-12 y=32",
                "id=c1 op=torch.right_shift dt=int32 odt=int32 gpu=-1 ref=-1 x=-12 y=32",
                "id=c2 op=torch.add dt=float32 odt=float32 gpu=4008000000000000 ref=4008000000000000 x=3ff0000000000000 y=4000000000000000",
                "id=c3 op=torch.exp dt=float32 odt=float32 gpu=4005bf0a80000000 ref=4005bf0a8b145769 x=3ff0000000000000",
            ],
        ),
        (
            "apicheck",
            "Cmd/ApiCheck.lean",
            [
                json.dumps({
                    "cbs": [],
                    "releases": [],
                    "concurrent": [[10, 20], [10, 10]],
                    "validation": [
                        "Compute Function(k): missing Buffer binding at index 1 for in[0].",
                        "unrelated warning",
                    ],
                    "residency": [[None, False]],
                }),
            ],
        ),
        (
            "nancheck",
            "Cmd/NanCheck.lean",
            [
                json.dumps({
                    "op": "birth",
                    "inst": "fdiv",
                    "callee": "",
                    "kind": "float",
                    "operands": [[0], [0]],
                    "result": [0x7FF8000000000000],
                }),
                json.dumps({
                    "op": "origin",
                    "launches": [],
                }),
            ],
        ),
        (
            "hazardcheck",
            "Cmd/HazardCheck.lean",
            [
                json.dumps({
                    "launch": [[[32, 1, 1], 1024, True, 0, 0], [[2048, 1, 1], 1024, True, 0, 0]],
                    "unwritten": [[True, True, False, False, False, False]],
                }),
                json.dumps({
                    "trace": {
                        "cbs": [[1, 10, 5, None, None, None]],
                        "encs": [[2, 1, 1, True, True]],
                        "ops": [[2, 2, 1, [7]], [3, 2, 1, [7]]],
                        "may_write": [[2, 7]],
                    },
                    "order": [[2, 3, 7]],
                }),
            ],
        ),
        (
            "overflowcheck",
            "Cmd/OverflowCheck.lean",
            [
                json.dumps({"text": _CLEAN_LL, "kernel": "k"}),
                json.dumps({"text": _OVF_NOINLINE_LL, "kernel": "k"}),
            ],
        ),
    ]


def _run_compiled_rc(exe: str, payload: str, timeout: float,
                     *, extra_args: list[str] | None = None, allow_nonzero: bool = False) -> tuple[int, list[str]]:
    bin_path = BIN_DIR / "airlean-bin"
    if not bin_path.exists():
        raise RuntimeError(f"missing compiled binary: {bin_path}")
    argv = [str(bin_path), exe, *(extra_args or ())]
    p = subprocess.run(argv, input=payload, capture_output=True, text=True, timeout=timeout)
    if not allow_nonzero and p.returncode != 0:
        raise RuntimeError(f"{exe} failed (exit {p.returncode}): {p.stderr[-500:]}")
    return p.returncode, p.stdout.splitlines()


def _run_compiled(exe: str, payload: str, timeout: float,
                  *, extra_args: list[str] | None = None, allow_nonzero: bool = False) -> list[str]:
    _, lines = _run_compiled_rc(exe, payload, timeout, extra_args=extra_args, allow_nonzero=allow_nonzero)
    return lines


def _run_interpreted_rc(exe: str, payload: str, timeout: float,
                        *, extra_args: list[str] | None = None, allow_nonzero: bool = False) -> tuple[int, list[str]]:
    argv = ["lake", "env", "lean", "--run", "AirleanBin.lean", exe, *(extra_args or ())]
    p = subprocess.run(
        argv,
        cwd=LEAN_DIR,
        input=payload,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    if not allow_nonzero and p.returncode != 0:
        raise RuntimeError(f"lean --run AirleanBin.lean {exe} failed (exit {p.returncode}): {p.stderr[-500:]}")
    return p.returncode, p.stdout.splitlines()


def _run_interpreted(exe: str, payload: str, timeout: float,
                     *, extra_args: list[str] | None = None, allow_nonzero: bool = False) -> list[str]:
    _, lines = _run_interpreted_rc(exe, payload, timeout, extra_args=extra_args, allow_nonzero=allow_nonzero)
    return lines


_TIMING_TOKEN = re.compile(r"\b(?:ms|blast|sat|check)=[0-9.]+")


def _strip_timing_json(obj):
    if isinstance(obj, dict):
        return {k: _strip_timing_json(v) for k, v in obj.items() if k not in ("ms", "time_ms", "times")}
    if isinstance(obj, list):
        return [_strip_timing_json(x) for x in obj]
    return obj


def _equal_line(a: str, b: str) -> bool:
    if a == b:
        return True
    try:
        return _strip_timing_json(json.loads(a)) == _strip_timing_json(json.loads(b))
    except json.JSONDecodeError:
        return _TIMING_TOKEN.sub("T", a).split() == _TIMING_TOKEN.sub("T", b).split()


def _compare_cli_deciders(timeout: float) -> tuple[int, list[str]]:
    """Cross-check CLI/solver deciders: symbcheck (formula + --air), airlean-check, and proveCheck."""
    total = 0
    mismatches: list[str] = []
    cadical = _find_cadical()
    cargs = ["--cadical", cadical] if cadical else []

    with tempfile.TemporaryDirectory(prefix="airlean-xcheck-") as td:
        tmp = Path(td)
        clean_ll = tmp / "clean.ll"
        buggy_ll = tmp / "buggy.ll"
        spec_p = tmp / "clean.spec"
        clean_ll.write_text(_CLEAN_LL)
        buggy_ll.write_text(_BUGGY_LL)
        spec_p.write_text(_PROVE_SPEC)

        # 1. symbcheck formula mode
        formula_payload = "var 8 x\neq 1 0 0\ngoal 1\nvar 8 x\neq 1 0 #1\ngoal 1\n"
        comp = _run_compiled("symbcheck", formula_payload, timeout=timeout, extra_args=[*cargs, "--timeout", "5"])
        interp = _run_interpreted("symbcheck", formula_payload, timeout=timeout, extra_args=[*cargs, "--timeout", "5"])
        if len(comp) != len(interp) or len(comp) != 2:
            mismatches.append(f"symbcheck(formula): line count mismatch (compiled {len(comp)}, interp {len(interp)})")
        else:
            for i, (c_line, i_line) in enumerate(zip(comp, interp)):
                total += 1
                if not _equal_line(c_line, i_line):
                    mismatches.append(f"symbcheck(formula)[{i}] mismatch:\n  compiled:    {c_line}\n  interpreted: {i_line}")

        # 2. symbcheck --air mode
        air_req = json.dumps({
            "air": str(clean_ll), "kernel": "k", "ftz": False,
            "allocs": [
                {"id": 1, "size": 16, "file": None, "known": []},
                {"id": 2, "size": 16, "file": None, "known": []},
            ],
            "globals": {},
            "args": [1 << 40, 2 << 40, "thread_position_in_grid"],
            "dispatch": "threads", "grid": [4, 1, 1], "threadgroup_size": [4, 1, 1],
            "threadgroups_per_grid": [1, 1, 1], "tg": [0, 0, 0], "lid": [0, 0, 0],
            "kind": "oob-write", "line": 9, "fuel": 200,
        }) + "\n"
        comp = _run_compiled("symbcheck", air_req, timeout=timeout, extra_args=["--air", *cargs, "--timeout", "5"])
        interp = _run_interpreted("symbcheck", air_req, timeout=timeout, extra_args=["--air", *cargs, "--timeout", "5"])
        total += 1
        if len(comp) != 1 or len(interp) != 1 or not _equal_line(comp[0], interp[0]):
            mismatches.append(f"symbcheck(--air) mismatch:\n  compiled:    {comp}\n  interpreted: {interp}")

        # 3. airlean-check (verified & refuted decider certs)
        certs = [
            ("verified-fuzz", {
                "schema": "airlean-witness", "version": 2, "decider": "fuzzcheck",
                "finding": {"kind": "numeric", "tier": "confirmed", "kernel": "k", "source": "fuzz"},
                "payload": {"request": "id=0 op=torch.right_shift dt=int32 odt=int32 gpu=-12 ref=-1 x=-12 y=32"},
            }),
            ("refuted-observed", {
                "schema": "airlean-witness", "version": 2, "decider": "observed",
                "finding": {"kind": "ggml-exact", "tier": "confirmed", "kernel": "k", "source": "observed"},
                "payload": {"op": "observed", "request": {
                    "path": "ggml-exact", "kernel": "k", "exact_op": True, "exact_fill": True,
                    "cpu_consistent": True, "exact_diff": 0, "reps": 3, "fresh": "REPRODUCED",
                }},
            }),
        ]
        for label, cert in certs:
            cp = tmp / f"{label}.cert.json"
            cp.write_text(json.dumps(cert))
            comp_rc, comp = _run_compiled_rc("airlean-check", "", timeout=timeout, extra_args=[str(cp)], allow_nonzero=True)
            interp_rc, interp = _run_interpreted_rc("airlean-check", "", timeout=timeout, extra_args=[str(cp)], allow_nonzero=True)
            total += 1
            if comp_rc != interp_rc or comp != interp or not comp:
                mismatches.append(
                    f"airlean-check({label}) mismatch:\n"
                    f"  compiled (rc={comp_rc}):    {comp}\n"
                    f"  interpreted (rc={interp_rc}): {interp}"
                )

        # 4. proveCheck (proved clean kernel + refuted buggy kernel)
        for label, ll_p in (("proved", clean_ll), ("refuted", buggy_ll)):
            args = [str(spec_p), str(ll_p), *cargs, "--timeout", "10", "--samples", "4", "--seed", "1"]
            comp_rc, comp = _run_compiled_rc("proveCheck", "", timeout=timeout, extra_args=args, allow_nonzero=True)
            interp_rc, interp = _run_interpreted_rc("proveCheck", "", timeout=timeout, extra_args=args, allow_nonzero=True)
            total += 1
            if comp_rc != interp_rc or len(comp) != 1 or len(interp) != 1 or not _equal_line(comp[0], interp[0]):
                mismatches.append(
                    f"proveCheck({label}) mismatch:\n"
                    f"  compiled (rc={comp_rc}):    {comp}\n"
                    f"  interpreted (rc={interp_rc}): {interp}"
                )

    return total, mismatches


def compare_deciders(
    cases: list[tuple[str, str, list[str]]] | None = None,
    *,
    timeout: float = 120.0,
    include_cli: bool | None = None,
) -> tuple[int, list[str]]:
    """Run compiled vs interpreted deciders; return ``(total_cases, mismatches)``."""
    suite = cases if cases is not None else golden_cases()
    run_cli = (cases is None) if include_cli is None else include_cli
    total = 0
    mismatches: list[str] = []
    for exe, _root_lean, lines in suite:
        payload = "\n".join(lines) + "\n"
        comp = _run_compiled(exe, payload, timeout=timeout)
        interp = _run_interpreted(exe, payload, timeout=timeout)
        if len(comp) != len(interp) or len(comp) != len(lines):
            mismatches.append(
                f"{exe}: line count mismatch (expected {len(lines)}, compiled {len(comp)}, interp {len(interp)})"
            )
            continue
        for i, (c_line, i_line) in enumerate(zip(comp, interp)):
            total += 1
            if not _equal_line(c_line, i_line):
                mismatches.append(
                    f"{exe}[{i}] mismatch:\n  compiled:    {c_line}\n  interpreted: {i_line}"
                )
    if run_cli:
        cli_total, cli_bad = _compare_cli_deciders(timeout=timeout)
        total += cli_total
        mismatches.extend(cli_bad)
    return total, mismatches


def main_crosscheck(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Cross-check compiled Lean deciders vs Lean interpreter.")
    ap.add_argument("--timeout", type=float, default=120.0, help="per-process timeout in seconds")
    args = ap.parse_args(argv)
    total, bad = compare_deciders(timeout=args.timeout)
    if bad:
        print(f"FAIL: {len(bad)} mismatch(es) across {total} golden cases:", file=sys.stderr)
        for m in bad:
            print(" ", m, file=sys.stderr)
        return 1
    print(f"OK: compiled binaries match Lean interpreter on all {total} golden cases.")
    return 0


# --- Mutant testing harness (formerly scripts/lean_mutants.py) ---

LEAN = REPO / "lean"


@dataclass(frozen=True)
class Mutant:
    name: str
    group: str              # "verdict", "shadow", or "deciders"
    rel_path: str           # relative to REPO
    target_exe: str         # airlean-bin subcommand (mapped to airlean-bin via airlean.lean.host_bin)
    old: str                # exact unique snippet to replace
    new: str                # mutated replacement
    tests: tuple[str, ...]  # pytest paths relative to REPO
    why: str                # what false positive or unsoundness the mutant introduces



MUTANTS: tuple[Mutant, ...] = (
    # ---- lean/AIRLean/Verdict/Guards.lean ----
    Mutant(
        name="guards-sem-oob-inbounds",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Guards.lean",
        target_exe="verdictcheck",
        old="if 0 ≤ o && o + n ≤ size then",
        new="if false then",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="accepts forged DEFINITE OOB whose access lies inside its allocation",
    ),
    Mutant(
        name="guards-sem-race-partner",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Guards.lean",
        target_exe="verdictcheck",
        old='if f.kind == "race" && (f.otherThread == .null || pyEq f.otherThread f.thread) then',
        new="if false then",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="accepts DEFINITE race without a distinct second thread",
    ),
    Mutant(
        name="guards-sem-non-resident",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Guards.lean",
        target_exe="verdictcheck",
        old='else if f.kind == "non-resident" then',
        new="else if false then",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="allows interpreter non-resident finding to bypass api-residency promotion",
    ),
    Mutant(
        name="guards-promoted-exact",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Guards.lean",
        target_exe="verdictcheck",
        old='else if !isTrue (f.d "inputs_exact") then some "CONFIRMED without a GPU replay on exact inputs"',
        new='else if false then some "CONFIRMED without a GPU replay on exact inputs"',
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="allows CONFIRMED OOB without exact GPU replay inputs",
    ),
    Mutant(
        name="guards-tensorop-scope",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Guards.lean",
        target_exe="verdictcheck",
        old="else if sc == lc then",
        new="else if false then",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="accepts tensor-op-scope launch-limit when scope matches launch SIMD-groups",
    ),
    Mutant(
        name="guards-lint-cmpxchg",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Guards.lean",
        target_exe="verdictcheck",
        old='else if !truthy (f.d "cmpxchg_line") || !truthy (f.d "predicate") then',
        new="else if false then",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="accepts float-cas-compare DEFINITE without cmpxchg_line or predicate",
    ),
    Mutant(
        name="guards-symb-witness",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Guards.lean",
        target_exe="verdictcheck",
        old='if f.tier == DEFINITE && (f.d "witness_tg" == .null || !truthy (f.d "symb_condition")) then',
        new="if false then",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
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
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="promotes Apple-owned library build failure to DEFINITE",
    ),
    Mutant(
        name="buildfail-recovered-probe",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/BuildFail.lean",
        target_exe="verdictcheck",
        old="  else if exitCode == 0 then",
        new="  else if false then",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="promotes recovered feature probe (exit 0) to DEFINITE",
    ),
    Mutant(
        name="buildfail-stderr-match",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/BuildFail.lean",
        target_exe="verdictcheck",
        old="  else if !errorMatchesExit errText fnName stderrTail then",
        new="  else if false then",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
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
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="promotes lazily-evaluated kernel identity mismatch to DEFINITE",
    ),
    Mutant(
        name="kernelid-ambiguous-cap",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/KernelIdentity.lean",
        target_exe="verdictcheck",
        old="  else if apple || lazy || ambiguous || dispatchesInCall != 1 then .suspect",
        new="  else if apple || lazy || dispatchesInCall != 1 then .suspect",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="promotes ambiguous mark-bracket kernel identity mismatch to DEFINITE",
    ),
    # ---- lean/AIRLean/Verdict/StageA.lean ----
    Mutant(
        name="stagea-validation-exact",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/StageA.lean",
        target_exe="verdictcheck",
        old="  if GPU_VALIDATION_KINDS.contains (findingKind r.op) && exact && about r kernel && !late &&",
        new="  if GPU_VALIDATION_KINDS.contains (findingKind r.op) && true && about r kernel && !late &&",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="confirms stage A GPU validation finding on inexact inputs",
    ),
    Mutant(
        name="stagea-nondet-atomics",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/StageA.lean",
        target_exe="verdictcheck",
        old="  if exact && plainOk && atomics == some false && differs then",
        new="  if exact && plainOk && true && differs then",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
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
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="allows a DEFINITE seal record to authorize a CONFIRMED report finding",
    ),
    Mutant(
        name="seal-authorized-decider",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Seal.lean",
        target_exe="verdictcheck",
        old="  (allowed c).contains (r.decider, r.source) &&",
        new="  true &&",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="allows any decider seal record to authorize an unrelated finding source",
    ),
    # ---- lean/AIRLean/Verdict/Observed.lean ----
    Mutant(
        name="observed-failing-drop",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Observed.lean",
        target_exe="verdictcheck",
        old="def failing (cs : List (String × Bool)) : List String :=\n  cs.filterMap fun p => if p.2 then none else some p.1",
        new="def failing (cs : List (String × Bool)) : List String :=\n  cs.filterMap fun _ => none",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="accepts observed CONFIRMED findings even when required conditions fail",
    ),
    Mutant(
        name="observed-rejection-bypass",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Observed.lean",
        target_exe="verdictcheck",
        old="  if signal.isNone && rejectionTypes.contains et then (REJECTION, et)",
        new="  if false then (REJECTION, et)",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="misclassifies clean ValueError/RuntimeError rejection as internal GPU crash",
    ),
    # ---- lean/AIRLean/Verdict/FuzzGate.lean ----
    Mutant(
        name="fuzzgate-lean-element-bypass",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/FuzzGate.lean",
        target_exe="verdictcheck",
        old='    | .arr #[g, c] => pyEq g (.str "confirmed") && pyEq c (.str "within")',
        new='    | .arr #[g, _] => pyEq g (.str "confirmed")',
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="promotes fuzz finding even when CPU reference is not within the Lean bound",
    ),
    Mutant(
        name="fuzzgate-reps3-bypass",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/FuzzGate.lean",
        target_exe="verdictcheck",
        old="  | some r => r == 3",
        new="  | some _ => true",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="promotes fuzz finding with fewer than 3 reproducible GPU runs",
    ),
    # ---- lean/AIRLean/Verdict/StageD.lean & Diffexec.lean ----
    Mutant(
        name="staged-detmask-ignore-nondet",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/StageD.lean",
        target_exe="verdictcheck",
        old="      if o.get! i != base.get! i then det := det.set! i 0",
        new="      if false then det := det.set! i 0",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="treats nondeterministic GPU bytes as deterministic in Stage D diffexec",
    ),
    Mutant(
        name="diffexec-format-sig-close8",
        group="verdict",
        rel_path="lean/AIRLean/Verdict/Diffexec.lean",
        target_exe="verdictcheck",
        old="      if w == 0 || close8 (scaled k g) w then none",
        new="      if false then none",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="flags close/zero float values as bfloat-vs-half format mismatch",
    ),
    # ---- lean/AIRLean/Sem/Shadow.lean (taint shadow) ----
    Mutant(
        name="shadow-lvl-join-drop-gen",
        group="shadow",
        rel_path="lean/AIRLean/Sem/Shadow.lean",
        target_exe="monitorcheck",
        old="def Lvl.join : Lvl → Lvl → Lvl\n  | .exact, b => b\n  | a, .exact => a",
        new="def Lvl.join : Lvl → Lvl → Lvl\n  | .exact, _ => .exact\n  | a, .exact => a",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="drops taint when joining exact with generated/approx value",
    ),
    Mutant(
        name="shadow-bits-exact-ignore-varies",
        group="shadow",
        rel_path="lean/AIRLean/Sem/Shadow.lean",
        target_exe="monitorcheck",
        old="def Sh.bitsExact (s : Sh) : Bool := s.lvl == .exact && s.bad.all fun b => !b.kind.varies && !b.taint",
        new="def Sh.bitsExact (s : Sh) : Bool := s.lvl == .exact",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="treats varying undef/uninit bits as exact for sdiv-overflow",
    ),
    Mutant(
        name="shadow-raise-path-taint",
        group="shadow",
        rel_path="lean/AIRLean/Sem/Shadow.lean",
        target_exe="monitorcheck",
        old="def Sh.raise (s : Sh) : Sh := { lvl := .both, bad := s.bad.map ({ · with taint := true }) }",
        new="def Sh.raise (s : Sh) : Sh := s",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="drops path taint when storing/assigning under a tainted branch",
    ),
    Mutant(
        name="shadow-approx-op",
        group="shadow",
        rel_path="lean/AIRLean/Sem/Shadow.lean",
        target_exe="monitorcheck",
        old="def Sh.approx (s : Sh) : Sh := { lvl := s.lvl.join .apx, bad := s.bad.map ({ · with taint := true }) }",
        new="def Sh.approx (s : Sh) : Sh := s",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="drops approximate-operation taint",
    ),
    Mutant(
        name="shadow-freeze-drop-stale",
        group="shadow",
        rel_path="lean/AIRLean/Sem/Shadow.lean",
        target_exe="leaneval",
        old="def Kind.keptByFreeze : Kind → Bool\n  | .inactive | .stale | .race => true",
        new="def Kind.keptByFreeze : Kind → Bool\n  | .race => true",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="lets LLVM freeze erase hardware inactive-lane or stale values",
    ),
    # ---- lean/AIRLean/Sem/RulesDefs.lean (monitor verdict rules) ----
    Mutant(
        name="rules-tier-ignore-path",
        group="shadow",
        rel_path="lean/AIRLean/Sem/RulesDefs.lean",
        target_exe="monitorcheck",
        old="def tierOf (p : Path) (s : Sh) : Tier := if !p.high && s.isExact then .definite else .suspect",
        new="def tierOf (p : Path) (s : Sh) : Tier := if s.isExact then .definite else .suspect",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="ignores path taint when deciding DEFINITE fault tier",
    ),
    Mutant(
        name="rules-oob-ignore-roundtrip",
        group="shadow",
        rel_path="lean/AIRLean/Sem/RulesDefs.lean",
        target_exe="monitorcheck",
        old="def oobTier (p : Path) (addr : Sh) (roundtrip : Bool) : Tier :=\n  if roundtrip then .suspect else tierOf p addr",
        new="def oobTier (p : Path) (addr : Sh) (roundtrip : Bool) : Tier :=\n  tierOf p addr",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="promotes gep-roundtrip OOB to DEFINITE",
    ),
    Mutant(
        name="rules-unreachable-ignore-path",
        group="shadow",
        rel_path="lean/AIRLean/Sem/RulesDefs.lean",
        target_exe="monitorcheck",
        old="def unreachableTier (p : Path) : Tier := if p.high then .suspect else .definite",
        new="def unreachableTier (p : Path) : Tier := .definite",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="promotes unreachable on a tainted path to DEFINITE",
    ),
    # ---- leaneval semantics (PackedFloat, Texture, Finder) ----
    Mutant(
        name="packedfloat-e4m3-nan-drop",
        group="shadow",
        rel_path="lean/AIRLean/Sem/PackedFloat.lean",
        target_exe="leaneval",
        old="  if exp == 0xF && mant == 0x7 then",
        new="  if false then",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="decodes FP8 E4M3 NaN (0x7F/0xFF) as a finite normal instead of NaN",
    ),
    Mutant(
        name="texture-race-same-thread",
        group="shadow",
        rel_path="lean/AIRLean/Sem/Texture.lean",
        target_exe="leaneval",
        old="  if read then\n    if inb then\n      for wa in dyn.writes.getD key #[] do\n        if wa.tid != tid then",
        new="  if read then\n    if inb then\n      for wa in dyn.writes.getD key #[] do\n        if true then",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="reports a false texture data race when a thread reads its own write",
    ),
    Mutant(
        name="finder-simdbar-drop-check",
        group="shadow",
        rel_path="lean/AIRLean/Sem/Finder.lean",
        target_exe="leaneval",
        old="  if syncs.isEmpty then pure r",
        new="  if true then pure r",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="skips intra-SIMD-group barrier divergence checking",
    ),
    # ---- lean/AIRLean/Coverage/Rules.lean (coveragecheck) ----
    Mutant(
        name="coverage-sampled-as-full",
        group="deciders",
        rel_path="lean/AIRLean/Coverage/Rules.lean",
        target_exe="coveragecheck",
        old="  else if r.run < r.total then (if r.timeLimited then .timeLimited else .sampled)",
        new="  else if false then (if r.timeLimited then .timeLimited else .sampled)",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="counts sampled/time-limited launches as full 100% coverage",
    ),
    Mutant(
        name="coverage-inexact-as-full",
        group="deciders",
        rel_path="lean/AIRLean/Coverage/Rules.lean",
        target_exe="coveragecheck",
        old="  else if !r.exact || skipped then .generated",
        new="  else if false then .generated",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="counts generated/inexact-input launches as full exact coverage",
    ),
    Mutant(
        name="coverage-represented-as-own",
        group="deciders",
        rel_path="lean/AIRLean/Coverage/Rules.lean",
        target_exe="coveragecheck",
        old="  if !r.own then .represented",
        new="  if false then .represented",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="counts represented deduplicated launches as directly analysed",
    ),
    # ---- lean/AIRLean/Hazard/HazardRules.lean (hazardcheck) ----
    Mutant(
        name="hazard-backs-drop-diff",
        group="deciders",
        rel_path="lean/AIRLean/Hazard/HazardRules.lean",
        target_exe="hazardcheck",
        old="  if x.hit && x.writes && x.known && x.seen x.dir true != x.seen x.dir false then some x.dir else none",
        new="  if x.hit && x.writes && x.known then some x.dir else none",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="marks benign identical-value inter-dispatch overlap as DEFINITE race",
    ),
    Mutant(
        name="hazard-known-ignore-aiV",
        group="deciders",
        rel_path="lean/AIRLean/Hazard/HazardRules.lean",
        target_exe="hazardcheck",
        old="    (!(x.aw != 0 && x.bw == 0) || x.aiV == 1) && (!(x.bw != 0 && x.aw == 0) || x.biV == 1)",
        new="    true",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="promotes RAW/WAR inter-dispatch race without knowing the byte before the writer",
    ),
    Mutant(
        name="hazard-measured-all-true",
        group="deciders",
        rel_path="lean/AIRLean/Hazard/HazardRules.lean",
        target_exe="hazardcheck",
        old="  | .crossQueue, _ => true\n  | _, _ => false",
        new="  | .crossQueue, _ => true\n  | _, _ => true",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="treats unmeasured partialBarrier/crossEncoder relations as GPU-confirmed",
    ),
    Mutant(
        name="hazard-rel-ignore-barrier",
        group="deciders",
        rel_path="lean/AIRLean/Hazard/HazardRules.lean",
        target_exe="hazardcheck",
        old="    if ∃ br ∈ t.barriers, br.enc = a.enc ∧ a.n < br.n ∧ br.n < b.n then .partialBarrier",
        new="    if false then .partialBarrier",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="ignores partial barrier between concurrent dispatches",
    ),
    # ---- lean/AIRLean/Api/ApiRules.lean (apicheck) ----
    Mutant(
        name="api-uaf-ignore-unretained",
        group="deciders",
        rel_path="lean/AIRLean/Api/ApiRules.lean",
        target_exe="apicheck",
        old="  else if r.how.isDestroy && !ci.unretained then (.none, f)",
        new="  else if false then (.none, f)",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="reports false UAF on retained command buffers (which retain their buffers)",
    ),
    Mutant(
        name="api-uaf-ignore-how-free",
        group="deciders",
        rel_path="lean/AIRLean/Api/ApiRules.lean",
        target_exe="apicheck",
        old="  else if !reclaims r p then (.suspect, f)",
        new="  else if false then (.suspect, f)",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="promotes volatile/empty purgeable release to DEFINITE UAF",
    ),
    Mutant(
        name="api-uaf-ignore-seen-sig",
        group="deciders",
        rel_path="lean/AIRLean/Api/ApiRules.lean",
        target_exe="apicheck",
        old="  else if (t.cb p.cb).isSome && p.access && (commitAfter ci r.n || !(f.seen || f.sig)) then (.definite, f)",
        new="  else if (t.cb p.cb).isSome && p.access then (.definite, f)",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="promotes UAF to DEFINITE even when completion or a signal already happened",
    ),
    # ---- lean/AIRLean/Fuzz/Check.lean & More.lean (fuzzcheck) ----
    Mutant(
        name="fuzz-judge-num-drop-far",
        group="deciders",
        rel_path="lean/AIRLean/Fuzz/Check.lean",
        target_exe="fuzzcheck",
        old="    else if m.encl.all (far m.bound v) then",
        new="    else if true then",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="confirms every numeric GPU output even when within the exact error bound",
    ),
    Mutant(
        name="fuzz-judge-nan-drop-finite",
        group="deciders",
        rel_path="lean/AIRLean/Fuzz/Check.lean",
        target_exe="fuzzcheck",
        old='    if m.finite then { o with verdict := .confirmed, why := "NaN where every evaluation in the model is finite" }',
        new='    if true then { o with verdict := .confirmed, why := "NaN where every evaluation in the model is finite" }',
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="confirms NaN output even when the model permits non-finite results",
    ),
    Mutant(
        name="fuzz-judge-inf-drop-omax",
        group="deciders",
        rel_path="lean/AIRLean/Fuzz/Check.lean",
        target_exe="fuzzcheck",
        old="    if m.finite ∧ m.encl.all (fun I => I.mag + m.bound < m.omax) then",
        new="    if m.finite then",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="confirms Inf output even when rounding can legally overflow to Inf",
    ),
    Mutant(
        name="fuzz-exact-drop-evEq",
        group="deciders",
        rel_path="lean/AIRLean/Fuzz/More.lean",
        target_exe="fuzzcheck",
        old='  return if es.any (evEq f g) then o else { o with verdict := .confirmed, why := s!"the GPU value is not {what}" }',
        new='  return { o with verdict := .confirmed, why := s!"the GPU value is not {what}" }',
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="confirms exact-op fuzz cases even when GPU matches the expected value",
    ),
    # ---- lean/AIRLean/Overflow/RunNI.lean (overflowcheck) ----
    Mutant(
        name="overflow-definite-ignore-taint",
        group="deciders",
        rel_path="lean/AIRLean/Overflow/RunNI.lean",
        target_exe="overflowcheck",
        old="  !f.tainted && decide (0 ≤ f.ex) && decide (f.ex + size ≤ cap) && flags.isEmpty",
        new="  decide (0 ≤ f.ex) && decide (f.ex + size ≤ cap) && flags.isEmpty",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="promotes tainted data-dependent 32-bit wrap to DEFINITE overflow",
    ),
    Mutant(
        name="overflow-definite-ignore-cap",
        group="deciders",
        rel_path="lean/AIRLean/Overflow/RunNI.lean",
        target_exe="overflowcheck",
        old="  !f.tainted && decide (0 ≤ f.ex) && decide (f.ex + size ≤ cap) && flags.isEmpty",
        new="  !f.tainted && decide (0 ≤ f.ex) && flags.isEmpty",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="promotes 32-bit wrap outside the buffer cap to DEFINITE overflow",
    ),
    Mutant(
        name="overflow-definite-ignore-flags",
        group="deciders",
        rel_path="lean/AIRLean/Overflow/RunNI.lean",
        target_exe="overflowcheck",
        old="  !f.tainted && decide (0 ≤ f.ex) && decide (f.ex + size ≤ cap) && flags.isEmpty",
        new="  !f.tainted && decide (0 ≤ f.ex) && decide (f.ex + size ≤ cap)",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="promotes nsw/nuw-poisoned 32-bit wrap to DEFINITE overflow",
    ),
    # ---- lean/AIRLean/Nan/OriginDefs.lean & Precision.lean (nancheck) ----
    Mutant(
        name="nan-origin-ignore-inexact-bind",
        group="deciders",
        rel_path="lean/AIRLean/Nan/OriginDefs.lean",
        target_exe="nancheck",
        old='  else if !b.exact then [s!"binding {b.index} is not exact"] else []',
        new="  else if false then [] else []",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="judges NaN origin as clean-input birth even when an input snapshot is inexact",
    ),
    Mutant(
        name="nan-origin-witness-drop-changed",
        group="deciders",
        rel_path="lean/AIRLean/Nan/OriginDefs.lean",
        target_exe="nancheck",
        old="  | some w => w.toNat < 2 ^ k.bits && (isNaN k w || isInf k w) && o.old != some w",
        new="  | some w => w.toNat < 2 ^ k.bits && (isNaN k w || isInf k w)",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="accepts unchanged pre-existing NaN as newly created NaN origin",
    ),
    Mutant(
        name="nan-precision-loses-ignore-noloss",
        group="deciders",
        rel_path="lean/AIRLean/Nan/Precision.lean",
        target_exe="nancheck",
        old="    b == 0 || (!noLoss k x s && decide (b ≤ k.p) && decide (pow2 (ulpExp k s - k.p + b) ≤ ab (x - s)))",
        new="    b == 0 || (decide (b ≤ k.p) && decide (pow2 (ulpExp k s - k.p + b) ≤ ab (x - s)))",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="reports precision loss on subnormal underflow or equal values",
    ),
    # ---- lean/AIRLean/Rec/DeciderCert.lean & AirCheck.lean (airlean-check) ----
    Mutant(
        name="decidercert-fuzz-always-verified",
        group="deciders",
        rel_path="lean/AIRLean/Rec/DeciderCert.lean",
        target_exe="airlean-check",
        old='  | _ :: "confirmed" :: _ => .verified',
        new='  | _ :: "within" :: _ => .verified\n  | _ :: "confirmed" :: _ => .verified',
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="verifies a fuzzcheck certificate whose GPU value is within the bound",
    ),
    Mutant(
        name="decidercert-observed-always-verified",
        group="deciders",
        rel_path="lean/AIRLean/Rec/DeciderCert.lean",
        target_exe="airlean-check",
        old="def observedVerdict (miss : List String) : Status :=\n  if miss.isEmpty then .verified else .refuted",
        new="def observedVerdict (_miss : List String) : Status :=\n  .verified",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="verifies observed certificates even when required evidence conditions fail",
    ),
    Mutant(
        name="aircheck-seal-trust-json-tier",
        group="deciders",
        rel_path="lean/Cmd/AirCheck.lean",
        target_exe="airlean-check",
        old=(
            '          some { decider := "airlean-check", source, kind,\n'
            "                 tier := AIRLean.Verdict.Seal.DEFINITE, kernel, line, rule }"
        ),
        new=(
            '          some { decider := "airlean-check", source, kind,\n'
            '                 tier := (f.getObjValAs? String "tier").toOption.getD'
            " AIRLean.Verdict.Seal.DEFINITE, kernel, line, rule }"
        ),
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="allows untrusted certificate JSON tier='confirmed' to forge a CONFIRMED seal",
    ),
    # ---- lean/AIRLean/Symb/Solve.lean & SymbCheck.lean (symbcheck) ----
    Mutant(
        name="symb-solve-skip-lrat-check",
        group="deciders",
        rel_path="lean/AIRLean/Symb/Solve.lean",
        target_exe="symbcheck",
        old='      return if ok then .valid times n else .unknown s!"proof rejected {times}" n',
        new="      return .valid times n",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="accepts UNSAT from CaDiCaL without verifying its LRAT proof in Lean",
    ),
    Mutant(
        name="symb-check-ignore-goal-width",
        group="deciders",
        rel_path="lean/Cmd/SymbCheck.lean",
        target_exe="symbcheck",
        old='          match q.expect g 1 with\n          | .error e => pure s!"error {e}"\n          | .ok () => answerLine o q g',
        new='          answerLine o q g',
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="accepts non-boolean goal width in symbcheck formula queries",
    ),
    # ---- lean/Cmd/ProveCheck.lean (proveCheck) ----
    Mutant(
        name="prove-sample-cex-as-proved",
        group="deciders",
        rel_path="lean/Cmd/ProveCheck.lean",
        target_exe="proveCheck",
        old='  if let some j := cex then\n    return result "refuted" (base ++ [("counterexample", j), ("times", times [])])',
        new='  if let some j := cex then\n    return result "proved" (base ++ [("counterexample", j), ("times", times [])])',
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="reports proved when a concrete sample counterexample refuted the kernel",
    ),
    Mutant(
        name="prove-check-cert-ignore-lrat",
        group="deciders",
        rel_path="lean/Cmd/ProveCheck.lean",
        target_exe="proveCheck",
        old='      if ok then\n        return result "proved" (base ++ vac ++ [("mode", Json.str "single"), ("certificate", Json.str dir),',
        new='      if true then\n        return result "proved" (base ++ vac ++ [("mode", Json.str "single"), ("certificate", Json.str dir),',
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="accepts a damaged or forged LRAT certificate in proveCheck --check-cert",
    ),
    # ---- lean/AIRLean/Verdict/LitmusGate.lean (wavecheck) ----
    Mutant(
        name="wavecheck-litmus-drop-repro",
        group="deciders",
        rel_path="lean/AIRLean/Verdict/LitmusGate.lean",
        target_exe="wavecheck",
        old='  obs.hardwareConfirmed && decide (obs.reproducibleRuns ≥ 2) && decide (obs.weakCount ≤ obs.totalIterations)',
        new='  obs.hardwareConfirmed && decide (obs.reproducibleRuns ≥ 1) && decide (obs.weakCount ≤ obs.totalIterations)',
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="confirms a single flaky litmus run instead of requiring >=2 reproducible runs",
    ),
    # ---- lean/AIRLean/Report/Formats.lean (reportcmd) ----
    Mutant(
        name="reportcmd-sarif-definite-note",
        group="deciders",
        rel_path="lean/AIRLean/Report/Formats.lean",
        target_exe="reportcmd",
        old='  | "definite"  => "error"',
        new='  | "definite"  => "note"',
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="downgrades DEFINITE SARIF level from error to note",
    ),
    # ---- lean/AIRLean/Engine/ConfigParse.lean (enginecmd) ----
    Mutant(
        name="enginecmd-config-invert-precedence",
        group="deciders",
        rel_path="lean/AIRLean/Engine/ConfigParse.lean",
        target_exe="enginecmd",
        old="  overlayConfig cli (overlayConfig file defaults)",
        new="  overlayConfig file (overlayConfig cli defaults)",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="lets config file override CLI options",
    ),
    # ---- lean/AIRLean/Rec/Redact.lean (reccmd) ----
    Mutant(
        name="reccmd-redact-ignore-sensitive-env",
        group="deciders",
        rel_path="lean/AIRLean/Rec/Redact.lean",
        target_exe="reccmd",
        old="  sensitiveEnvPatterns.any (fun pat => containsSubstr ku pat)",
        new="  false",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="leaks API_KEY/TOKEN/SECRET env vars unredacted",
    ),
    # ---- lean/AIRLean/Verdict/ClangAbiParse.lean (hazardextcmd) ----
    Mutant(
        name="hazardextcmd-float3-align12",
        group="deciders",
        rel_path="lean/AIRLean/Verdict/ClangAbiParse.lean",
        target_exe="hazardextcmd",
        old='  | "int3" | "uint3" | "float3" => some (16, 16)',
        new='  | "int3" | "uint3" | "float3" => some (12, 4)',
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="treats MSL float3 as 12-byte packed instead of 16-byte aligned",
    ),
    # ---- lean/AIRLean/Report/PerfDiff.lean (explainperfcmd) ----
    Mutant(
        name="explainperfcmd-perf-invert-regression",
        group="deciders",
        rel_path="lean/AIRLean/Report/PerfDiff.lean",
        target_exe="explainperfcmd",
        old="  if newNs > oldNs then .regression",
        new="  if newNs > oldNs then .speedup",
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="classifies slower kernel timing as a speedup instead of regression",
    ),
    # ---- lean/AIRLean/Engine/MutateCore.lean (utilcmd) ----
    Mutant(
        name="utilcmd-mutate-builderr-as-killed",
        group="deciders",
        rel_path="lean/AIRLean/Engine/MutateCore.lean",
        target_exe="utilcmd",
        old='  if inp.hasBuildError || inp.hasSyntaxError ||\n     decide (inp.status = .buildError) || decide (inp.status = .syntaxError) || decide (inp.status = .parseError) then\n    .invalid_mutant',
        new='  if inp.hasBuildError || inp.hasSyntaxError ||\n     decide (inp.status = .buildError) || decide (inp.status = .syntaxError) || decide (inp.status = .parseError) then\n    .killed_proof',
        tests=("tests/test_airlean.py::test_airlean_test_native_suite_passes",),
        why="counts build/syntax errors as proof kills",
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
            if not (REPO / t.split("::", 1)[0]).is_file():
                problems.append(f"{m.name}: missing test file {t}")
    return problems


@dataclass
class MutantResult:
    name: str
    group: str
    status: str       # "killed-proof", "killed-test", "survived", "error"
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


def run_mutant(m: Mutant, *, py: str = sys.executable, build_timeout: float = 180.0,
               test_timeout: float = 120.0, proof_only: bool = False) -> MutantResult:
    """Apply `m`, rebuild its Lean target, run its tests, and ALWAYS restore the source file."""
    p = REPO / m.rel_path
    orig = p.read_text()
    if orig.count(m.old) != 1:
        raise ValueError(f"{m.name}: snippet no longer unique in {m.rel_path}")
    mut_pos = orig.index(m.old)
    mut_start = orig[:mut_pos].count("\n") + 1
    mutated_lines = (mut_start, mut_start + m.new.count("\n"))
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    sys.path.insert(0, str(REPO))
    from airlean import lean as _lx
    build_target = _lx.host_bin(m.target_exe)
    mod_name = (
        m.rel_path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")
        if m.rel_path.startswith("lean/") and m.rel_path.endswith(".lean")
        else None
    )
    comp_mod = None
    if m.rel_path.startswith("lean/") and m.rel_path.endswith("Defs.lean"):
        companion = m.rel_path.removesuffix("Defs.lean") + ".lean"
        if (REPO / companion).is_file():
            comp_mod = companion.removeprefix("lean/").removesuffix(".lean").replace("/", ".")
    if proof_only and mod_name is not None:
        # Proof kills fail during Lean elaboration of the mutated module (or its companion proof
        # module) — avoid relinking the entire executable unless the module-level check survives.
        build_targets = [mod_name] + ([comp_mod] if comp_mod else [])
    else:
        build_targets = [build_target]
        if not proof_only and _lx.TEST_BIN not in build_targets:
            build_targets.append(_lx.TEST_BIN)
        if comp_mod is not None:
            build_targets.append(comp_mod)
    t0 = time.monotonic()
    built_mutated = False
    try:
        p.write_text(orig.replace(m.old, m.new, 1))
        try:
            b = subprocess.run(
                [lake, "build", *build_targets],
                cwd=LEAN, capture_output=True, text=True, timeout=build_timeout,
            )
            # If proof-only module build succeeded, fall back to full build_target in case a
            # downstream proof module catches the mutation.
            if proof_only and b.returncode == 0 and build_target not in build_targets:
                built_mutated = True
                b = subprocess.run(
                    [lake, "build", build_target],
                    cwd=LEAN, capture_output=True, text=True, timeout=build_timeout,
                )
        except subprocess.TimeoutExpired:
            return MutantResult(m.name, m.group, "error", time.monotonic() - t0,
                                f"lake build {m.target_exe} timed out after {build_timeout}s")
        if b.returncode != 0:
            combined = b.stdout + "\n" + b.stderr
            status, detail = classify_proof_kill(
                b.returncode,
                combined,
                mutated_file=m.rel_path,
                mutated_lines=mutated_lines,
            )
            return MutantResult(m.name, m.group, status, time.monotonic() - t0, detail)

        built_mutated = True
        if proof_only:
            return MutantResult(m.name, m.group, "survived", time.monotonic() - t0,
                                f"built {m.target_exe} cleanly (proof-only mode)")

        env = {**os.environ, "AIRLEAN_MUTANT_TARGET": m.target_exe, "AIRLEAN_NO_GPU": "1"}
        try:
            t = subprocess.run(
                [py, "-m", "pytest", "-q", "-x", "--tb=short", "-m", "not gpu and not corpus and not slow", *m.tests],
                cwd=REPO, capture_output=True, text=True, timeout=test_timeout, env=env,
            )
        except subprocess.TimeoutExpired:
            return MutantResult(m.name, m.group, "error", time.monotonic() - t0,
                                f"pytest timed out after {test_timeout}s")
        if t.returncode == 1:
            fail_line = next(
                (ln.strip() for ln in (t.stdout + "\n" + t.stderr).splitlines() if ln.startswith("FAILED ")),
                f"pytest exit {t.returncode}",
            )
            return MutantResult(m.name, m.group, "killed-test", time.monotonic() - t0, fail_line[:200])
        if t.returncode != 0:
            err_line = next(
                (ln.strip() for ln in (t.stderr + "\n" + t.stdout).splitlines() if ln.strip()),
                f"pytest exit {t.returncode}",
            )
            return MutantResult(m.name, m.group, "error", time.monotonic() - t0,
                                f"pytest exit {t.returncode}: {err_line}"[:200])

        return MutantResult(m.name, m.group, "survived", time.monotonic() - t0,
                            f"passed {m.target_exe} + {' '.join(m.tests)}")
    finally:
        p.write_text(orig)
        if built_mutated:
            restore_targets = [build_target] if proof_only else sorted({build_target, _lx.TEST_BIN})
            subprocess.run([lake, "build", *restore_targets], cwd=LEAN, check=False,
                           capture_output=True, text=True, timeout=build_timeout)


def run_mutants(selected: list[Mutant], *, py: str = sys.executable,
                proof_only: bool = False, progress: bool = False) -> list[MutantResult]:
    """Run all `selected` mutants and restore clean Lean executables/oleans afterwards."""
    results: list[MutantResult] = []
    touched_targets: set[str] = set()
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    sys.path.insert(0, str(REPO))
    from airlean import lean as _lx
    try:
        for m in selected:
            r = run_mutant(m, py=py, proof_only=proof_only)
            if r.status != "killed-proof":
                touched_targets.add(_lx.host_bin(m.target_exe))
            elif m.rel_path.startswith("lean/") and m.rel_path.endswith(".lean"):
                # Failed lake build removes the mutated module's .olean; restore it cleanly in batch.
                touched_targets.add(m.rel_path.removeprefix("lean/").removesuffix(".lean").replace("/", "."))
                if m.rel_path.endswith("Defs.lean"):
                    comp = m.rel_path.removesuffix("Defs.lean") + ".lean"
                    if (REPO / comp).is_file():
                        touched_targets.add(comp.removeprefix("lean/").removesuffix(".lean").replace("/", "."))
            results.append(r)
            if progress:
                print(f"  [{len(results):2d}/{len(selected)}] {r.status:12s} {r.name:34s} ({r.seconds:5.1f}s)",
                      file=sys.stderr, flush=True)
    finally:
        if touched_targets:
            subprocess.run([lake, "build", *sorted(touched_targets)], cwd=LEAN, check=False,
                           capture_output=True, text=True, timeout=300)
    return results


def summarize(results: list[MutantResult]) -> dict[str, Any]:
    total = len(results)
    killed_proof = sum(1 for r in results if r.status == "killed-proof")
    killed_test = sum(1 for r in results if r.status == "killed-test")
    survived = [r for r in results if r.status == "survived"]
    errors = [r for r in results if r.status == "error"]
    kill_rate = (killed_proof + killed_test) / total if total else 1.0
    return {
        "total": total,
        "killed": killed_proof + killed_test,
        "killed_proof": killed_proof,
        "killed_test": killed_test,
        "survived": len(survived),
        "error": len(errors),
        "kill_rate": round(kill_rate, 4),
        "results": [r.to_dict() for r in results],
    }


def main_mutants(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Lean verdict & taint-shadow mutant testing.")
    ap.add_argument("--list", action="store_true", help="list mutants and exit")
    ap.add_argument("--group", choices=("verdict", "shadow", "deciders", "all"), default="all")
    ap.add_argument("--only", nargs="*", help="run only named mutants")
    ap.add_argument("--proof-only", action="store_true", help="only check Lean compile-time proof kills (skip pytest)")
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

    results = run_mutants(selected, proof_only=args.proof_only, progress=not args.json)
    rep = summarize(results)
    if args.json:
        print(json.dumps(rep, indent=2))
    else:
        print(f"lean-mutants: {rep['killed']}/{rep['total']} killed ({rep['kill_rate'] * 100:.1f}%: "
              f"{rep['killed_proof']} by Lean proof, {rep['killed_test']} by pytest, "
              f"{rep['survived']} survived, {rep['error']} error)")
        for r in results:
            print(f"  {r.status:12s} {r.name:34s} ({r.seconds:5.1f}s) {r.detail}")
    return 1 if (rep["survived"] or rep["error"]) else 0


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if not args or args[0] in ("-h", "--help"):
        print("usage: lean_verify.py {crosscheck|mutants} [args...]", file=sys.stderr)
        return 0 if args else 2
    cmd, rest = args[0], args[1:]
    if cmd == "crosscheck":
        return main_crosscheck(rest)
    if cmd == "mutants":
        return main_mutants(rest)
    print(f"lean_verify.py: unknown subcommand {cmd!r} (expected 'crosscheck' or 'mutants')", file=sys.stderr)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
