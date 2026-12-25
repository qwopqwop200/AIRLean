#!/usr/bin/env python3
"""Compare compiled Lean decider executables against `lake env lean --run` (interpreter).

Runs a suite of golden request payloads through both:
  1. the compiled native multicall binary (`lean/.lake/build/bin/airlean-bin <exe>`), and
  2. the Lean interpreter (`lake env lean --run AirleanBin.lean <exe>`)

and verifies that every output line matches (ignoring wall-clock timing tokens such as `ms=`).
This checks that Lean's native code generator agrees with the interpreter across 10 of the 22
`airlean-bin` decider subcommands: verdictcheck, coveragecheck, fuzzcheck, apicheck, nancheck,
hazardcheck, overflowcheck (including noinline interprocedural helpers), symbcheck (formula +
--air), airlean-check, and proveCheck.

Exit 0 when every decider and golden case agrees, 1 on any mismatch or failure.
"""
from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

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


def main(argv: list[str] | None = None) -> int:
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


if __name__ == "__main__":
    raise SystemExit(main())
