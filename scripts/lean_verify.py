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
import signal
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


def _elan_bin(env: dict[str, str]) -> Path:
    return Path(env["ELAN_HOME"]).expanduser() / "bin" if env.get("ELAN_HOME") else Path.home() / ".elan" / "bin"


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    eb = str(_elan_bin(env))
    cur = [env["PATH"]] if env.get("PATH") else []
    pre, suf = ([eb], []) if env.get("ELAN_HOME") else ([], [eb])
    env["PATH"] = ":".join([*pre, *cur, *suf, "/opt/homebrew/bin", "/usr/local/bin"])
    return env


def _find_tool(name: str, env: dict[str, str]) -> str:
    return shutil.which(name, path=env["PATH"]) or str(_elan_bin(env) / name)


def _find_cadical() -> str | None:
    """Locate Lean's bundled cadical (or system cadical) without importing airlean."""
    env = _lean_env()
    elan = _find_tool("elan", env)
    try:
        r = subprocess.run([elan, "which", "cadical"], cwd=LEAN_DIR, env=env, capture_output=True, text=True, timeout=10)
        if r.returncode == 0 and r.stdout.strip():
            return r.stdout.strip()
    except (OSError, subprocess.SubprocessError):
        pass
    return shutil.which("cadical", path=env["PATH"])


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
                    "op": "guard",
                    "finding": {
                        "kind": "numeric",
                        "tier": "confirmed",
                        "kernel": "k",
                        "details": {
                            "source": "fuzz", "kind": "value", "reps": 3, "cpu": "pass",
                            "fresh": "REPRODUCED", "lean": [["confirmed", "within"]], "missing": [],
                        },
                    },
                }),
                json.dumps({
                    "op": "guard",
                    "finding": {
                        "kind": "numeric",
                        "tier": "confirmed",
                        "kernel": "k",
                        "details": {
                            "source": "fuzz", "kind": "value", "reps": 2, "cpu": "pass",
                            "fresh": "REPRODUCED", "lean": [["confirmed", "within"]], "missing": [],
                        },
                    },
                }),
                json.dumps({
                    "op": "guard",
                    "finding": {
                        "kind": "numeric",
                        "tier": "confirmed",
                        "kernel": "k",
                        "details": {
                            "source": "fuzz", "kind": "value", "reps": 3, "cpu": "pass",
                            "fresh": "REPRODUCED", "lean": [["within", "within"]], "missing": [],
                        },
                    },
                }),
                json.dumps({
                    "op": "kernel-identity",
                    "expected_source": "kernel void k() { return; }",
                    "pipeline_source": "kernel void other() { return; }",
                    "lazy": False,
                    "ambiguous": False,
                    "dispatches_in_call": 1,
                    "apple": False,
                }),
            ],
        ),
        (
            "enginecmd",
            "Cmd/EngineCmd.lean",
            [
                json.dumps({"op": "ping"}),
                json.dumps({
                    "op": "shard_merge",
                    "reports": [
                        {
                            "schema": "airlean-findings",
                            "shard": {"index": 1, "total": 2},
                            "exit_code": 1,
                            "coverage": {"launches": 2, "full": 2},
                            "findings": [{
                                "kind": "oob-write", "tier": "definite", "kernel": "k",
                                "line": 8, "message": "oob", "rule": "out-of-bounds",
                            }],
                        },
                        {
                            "schema": "airlean-findings",
                            "shard": {"index": 2, "total": 2},
                            "exit_code": 0,
                            "coverage": {"launches": 2, "full": 2},
                            "findings": [],
                        },
                    ],
                    "fail_on": ["confirmed", "definite"],
                }),
            ],
        ),
        (
            "reccmd",
            "Cmd/RecCmd.lean",
            [
                json.dumps({
                    "op": "rec_redact",
                    "env": {"API_KEY": "secret-token-value", "PATH": "/usr/bin"},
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
                        **dict.fromkeys(("untracked", "barriers", "fence_updates", "fence_waits",
                                         "signals", "waits", "host_events", "host_signals", "mlx"), []),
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
                     *, extra_args: list[str] | None = None, allow_nonzero: bool = False,
                     env: dict[str, str] | None = None) -> tuple[int, list[str]]:
    bin_path = BIN_DIR / "airlean-bin"
    if not bin_path.exists():
        raise RuntimeError(f"missing compiled binary: {bin_path}")
    argv = [str(bin_path), exe, *(extra_args or ())]
    p = subprocess.run(argv, input=payload, capture_output=True, text=True, timeout=timeout, env=env)
    if not allow_nonzero and p.returncode != 0:
        raise RuntimeError(f"{exe} failed (exit {p.returncode}): {p.stderr[-500:]}")
    return p.returncode, p.stdout.splitlines()


def _run_compiled(exe: str, payload: str, timeout: float,
                  *, extra_args: list[str] | None = None, allow_nonzero: bool = False,
                  env: dict[str, str] | None = None) -> list[str]:
    _, lines = _run_compiled_rc(exe, payload, timeout, extra_args=extra_args, allow_nonzero=allow_nonzero, env=env)
    return lines


def _run_interpreted_rc(exe: str, payload: str, timeout: float,
                        *, extra_args: list[str] | None = None, allow_nonzero: bool = False,
                        env_overrides: dict[str, str | None] | None = None) -> tuple[int, list[str]]:
    env = _lean_env()
    if env_overrides:
        for k, v in env_overrides.items():
            if v is None:
                env.pop(k, None)
            else:
                env[k] = v
    lake = _find_tool("lake", env)
    argv = [lake, "env", "lean", "--run", "AirleanBin.lean", exe, *(extra_args or ())]
    p = subprocess.run(
        argv,
        cwd=LEAN_DIR,
        env=env,
        input=payload,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    if not allow_nonzero and p.returncode != 0:
        raise RuntimeError(f"lean --run AirleanBin.lean {exe} failed (exit {p.returncode}): {p.stderr[-500:]}")
    return p.returncode, p.stdout.splitlines()


def _run_interpreted(exe: str, payload: str, timeout: float,
                     *, extra_args: list[str] | None = None, allow_nonzero: bool = False,
                     env_overrides: dict[str, str | None] | None = None) -> list[str]:
    _, lines = _run_interpreted_rc(
        exe, payload, timeout, extra_args=extra_args, allow_nonzero=allow_nonzero, env_overrides=env_overrides
    )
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
    """Cross-check CLI/solver deciders: symbcheck (formula + --air) and airlean-check."""
    total = 0
    mismatches: list[str] = []
    cadical = _find_cadical()
    cargs = ["--cadical", cadical] if cadical else []

    with tempfile.TemporaryDirectory(prefix="airlean-xcheck-") as td:
        tmp = Path(td)
        clean_ll = tmp / "clean.ll"
        buggy_ll = tmp / "buggy.ll"
        clean_ll.write_text(_CLEAN_LL)
        buggy_ll.write_text(_BUGGY_LL)

        # 1. symbcheck formula mode
        formula_payload = "var 8 x\neq 1 0 0\ngoal 1\nvar 8 x\neq 1 0 #1\ngoal 1\n"
        comp = _run_compiled("symbcheck", formula_payload, timeout=timeout, extra_args=[*cargs, "--timeout", "5"])
        interp = _run_interpreted("symbcheck", formula_payload, timeout=timeout, extra_args=[*cargs, "--timeout", "5"])
        if len(comp) != len(interp) or len(comp) != 2:
            mismatches.append(f"symbcheck(formula): line count mismatch (compiled {len(comp)}, interp {len(interp)})")
        else:
            for i, (c_line, i_line) in enumerate(zip(comp, interp)):
                total += 1
                if c_line.startswith(("error ", "unsupported ")) or not _equal_line(c_line, i_line):
                    mismatches.append(f"symbcheck(formula)[{i}] mismatch:\n  compiled:    {c_line}\n  interpreted: {i_line}")

        # 2. symbcheck --air mode (alloc IDs >= 256, pointers biased by +2^39)
        air_req = json.dumps({
            "air": str(buggy_ll), "kernel": "k", "ftz": False,
            "allocs": [
                {"id": 256, "size": 16, "file": None, "known": []},
                {"id": 257, "size": 16, "file": None, "known": []},
            ],
            "globals": {},
            "args": [(256 << 40) + (1 << 39), (257 << 40) + (1 << 39), "thread_position_in_grid"],
            "dispatch": "threads", "grid": [4, 1, 1], "threadgroup_size": [4, 1, 1],
            "threadgroups_per_grid": [1, 1, 1], "tg": [0, 0, 0], "lid": [0, 0, 0],
            "kind": "oob-write", "line": 8, "fuel": 200,
        }) + "\n"
        comp = _run_compiled("symbcheck", air_req, timeout=timeout, extra_args=["--air", *cargs, "--timeout", "5"])
        interp = _run_interpreted("symbcheck", air_req, timeout=timeout, extra_args=["--air", *cargs, "--timeout", "5"])
        total += 1
        if len(comp) != 1 or len(interp) != 1 or comp[0].startswith(("error ", "unsupported ")) or not _equal_line(comp[0], interp[0]):
            mismatches.append(f"symbcheck(--air) mismatch:\n  compiled:    {comp}\n  interpreted: {interp}")

        # 3. airlean-check (verified & refuted decider certs)
        certs = [
            ("verified-fuzz", 0, {
                "schema": "airlean-witness", "schema_version": 2, "decider": "fuzzcheck",
                "finding": {"kind": "numeric", "tier": "confirmed", "kernel": "k", "source": "fuzz"},
                "payload": {"request": "id=0 op=torch.right_shift dt=int32 odt=int32 gpu=-12 ref=-1 x=-12 y=32"},
            }),
            ("refuted-observed", 1, {
                "schema": "airlean-witness", "schema_version": 2, "decider": "observed",
                "finding": {"kind": "ggml-exact", "tier": "confirmed", "kernel": "k", "source": "observed"},
                "payload": {"op": "observed", "request": {
                    "path": "ggml-exact", "kernel": "k", "exact_op": True, "exact_fill": True,
                    "cpu_consistent": True, "exact_diff": 0, "reps": 3, "fresh": "REPRODUCED",
                }},
            }),
        ]
        for label, want_rc, cert in certs:
            cp = tmp / f"{label}.cert.json"
            cp.write_text(json.dumps(cert))
            comp_rc, comp = _run_compiled_rc("airlean-check", "", timeout=timeout, extra_args=[str(cp)], allow_nonzero=True)
            interp_rc, interp = _run_interpreted_rc("airlean-check", "", timeout=timeout, extra_args=[str(cp)], allow_nonzero=True)
            total += 1
            if comp_rc != want_rc or comp_rc != interp_rc or comp != interp or not comp:
                mismatches.append(
                    f"airlean-check({label}) mismatch (expected rc={want_rc}):\n"
                    f"  compiled (rc={comp_rc}):    {comp}\n"
                    f"  interpreted (rc={interp_rc}): {interp}"
                )

        # 4. verdictcheck verify_seals (matching seal passes, forged & missing seals fail)
        claim = {
            "kind": "oob-write", "tier": "definite", "kernel": "k", "line": 8,
            "thread": [0, 0], "details": {"source": "sem", "rule": "out-of-bounds"},
        }
        seal_ok = tmp / "seals_ok.jsonl"
        seal_ok.write_text(json.dumps({
            "decider": "airlean-check", "source": "sem", "kind": "oob-write",
            "tier": "definite", "kernel": "k", "line": 8, "rule": "out-of-bounds",
        }) + "\n")
        seal_forged = tmp / "seals_forged.jsonl"
        seal_forged.write_text(json.dumps({
            "decider": "verdictcheck", "source": "gpu-validation", "kind": "oob-write",
            "tier": "definite", "kernel": "k", "line": 8, "rule": "out-of-bounds",
        }) + "\n")
        seal_missing = tmp / "seals_missing.jsonl"
        seal_missing.write_text("")
        seal_reqs = [
            ("ok", True, {"op": "verify_seals", "seal_log": str(seal_ok), "findings": [claim]}),
            ("forged", False, {"op": "verify_seals", "seal_log": str(seal_forged), "findings": [claim]}),
            ("missing", False, {"op": "verify_seals", "seal_log": str(seal_missing), "findings": [claim]}),
        ]
        seal_payload = "".join(json.dumps(r) + "\n" for _, _, r in seal_reqs)
        clean_env = {k: v for k, v in os.environ.items() if k not in ("AIRLEAN_SEAL_LOG", "AIRLEAN_SEAL_NONCE")}
        comp = _run_compiled("verdictcheck", seal_payload, timeout=timeout, env=clean_env)
        interp = _run_interpreted(
            "verdictcheck", seal_payload, timeout=timeout,
            env_overrides={"AIRLEAN_SEAL_LOG": None, "AIRLEAN_SEAL_NONCE": None},
        )
        if len(comp) != len(interp) or len(comp) != len(seal_reqs):
            mismatches.append(
                f"verdictcheck(verify_seals): line count mismatch (expected {len(seal_reqs)}, "
                f"compiled {len(comp)}, interp {len(interp)})"
            )
        else:
            for (label, want_ok, _), c_line, i_line in zip(seal_reqs, comp, interp):
                total += 1
                try:
                    c_obj = json.loads(c_line)
                except json.JSONDecodeError:
                    c_obj = {}
                if not _equal_line(c_line, i_line) or c_obj.get("ok") is not want_ok:
                    mismatches.append(
                        f"verdictcheck(verify_seals:{label}) mismatch (expected ok={want_ok}):\n"
                        f"  compiled:    {c_line}\n  interpreted: {i_line}"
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
                continue
            try:
                if isinstance((parsed := json.loads(c_line)), dict) and parsed.get("error"):
                    mismatches.append(f"{exe}[{i}] returned unexpected parse/runtime error: {c_line}")
            except json.JSONDecodeError:
                pass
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
    why: str                # what false positive or unsoundness the mutant introduces
    tests: tuple[str, ...] = ("tests/test_airlean.py::test_airlean_test_native_suite_passes",)
    proof_modules: tuple[str, ...] = ()



MUTANTS: tuple[Mutant, ...] = (
    Mutant('guards-sem-oob-inbounds', 'verdict', 'lean/AIRLean/Verdict/Guards.lean', 'verdictcheck',
           'if 0 ≤ o && o + n ≤ size then', 'if false then', 'accepts forged DEFINITE OOB whose access lies inside its allocation'),
    Mutant('guards-sem-race-partner', 'verdict', 'lean/AIRLean/Verdict/Guards.lean', 'verdictcheck',
           'if f.kind == "race" && (f.otherThread == .null || pyEq f.otherThread f.thread) then', 'if false then', 'accepts DEFINITE race without a distinct second thread'),
    Mutant('guards-sem-non-resident', 'verdict', 'lean/AIRLean/Verdict/Guards.lean', 'verdictcheck',
           'else if f.kind == "non-resident" then', 'else if false then', 'allows interpreter non-resident finding to bypass api-residency promotion'),
    Mutant('guards-promoted-exact', 'verdict', 'lean/AIRLean/Verdict/Guards.lean', 'verdictcheck',
           'else if !isTrue (f.d "inputs_exact") then some "CONFIRMED without a GPU replay on exact inputs"', 'else if false then some "CONFIRMED without a GPU replay on exact inputs"', 'allows CONFIRMED OOB without exact GPU replay inputs'),
    Mutant('guards-tensorop-scope', 'verdict', 'lean/AIRLean/Verdict/Guards.lean', 'verdictcheck',
           'else if sc == lc then', 'else if false then', 'accepts tensor-op-scope launch-limit when scope matches launch SIMD-groups'),
    Mutant('guards-lint-cmpxchg', 'verdict', 'lean/AIRLean/Verdict/Guards.lean', 'verdictcheck',
           'else if !truthy (f.d "cmpxchg_line") || !truthy (f.d "predicate") then', 'else if false then', 'accepts float-cas-compare DEFINITE without cmpxchg_line or predicate'),
    Mutant('guards-symb-witness', 'verdict', 'lean/AIRLean/Verdict/Guards.lean', 'verdictcheck',
           'if f.tier == DEFINITE && (f.d "witness_tg" == .null || !truthy (f.d "symb_condition")) then', 'if false then', 'accepts symbolic DEFINITE without witness_tg and symb_condition'),
    Mutant('buildfail-apple-guard', 'verdict', 'lean/AIRLean/Verdict/BuildFail.lean', 'verdictcheck',
           '  if isApple libPath callerImg then', '  if false then', 'promotes Apple-owned library build failure to DEFINITE'),
    Mutant('buildfail-recovered-probe', 'verdict', 'lean/AIRLean/Verdict/BuildFail.lean', 'verdictcheck',
           '  else if exitCode == 0 then', '  else if false then', 'promotes recovered feature probe (exit 0) to DEFINITE'),
    Mutant('buildfail-stderr-match', 'verdict', 'lean/AIRLean/Verdict/BuildFail.lean', 'verdictcheck',
           '  else if !errorMatchesExit errText fnName stderrTail then', '  else if false then', 'promotes unrelated build failure when stderr does not match'),
    Mutant('kernelid-lazy-cap', 'verdict', 'lean/AIRLean/Verdict/KernelIdentity.lean', 'verdictcheck',
           '  else if apple || lazy || ambiguous || dispatchesInCall != 1 then .suspect', '  else if apple || ambiguous || dispatchesInCall != 1 then .suspect', 'promotes lazily-evaluated kernel identity mismatch to DEFINITE'),
    Mutant('kernelid-ambiguous-cap', 'verdict', 'lean/AIRLean/Verdict/KernelIdentity.lean', 'verdictcheck',
           '  else if apple || lazy || ambiguous || dispatchesInCall != 1 then .suspect', '  else if apple || lazy || dispatchesInCall != 1 then .suspect', 'promotes ambiguous mark-bracket kernel identity mismatch to DEFINITE'),
    Mutant('stagea-validation-exact', 'verdict', 'lean/AIRLean/Verdict/StageA.lean', 'verdictcheck',
           '  if GPU_VALIDATION_KINDS.contains (findingKind r.op) && exact && about r kernel && !late &&', '  if GPU_VALIDATION_KINDS.contains (findingKind r.op) && true && about r kernel && !late &&', 'confirms stage A GPU validation finding on inexact inputs'),
    Mutant('stagea-nondet-atomics', 'verdict', 'lean/AIRLean/Verdict/StageA.lean', 'verdictcheck',
           '  if exact && plainOk && atomics == some false && differs then', '  if exact && plainOk && true && differs then', 'confirms stage A nondeterminism race on a kernel with atomics'),
    Mutant('seal-tier-rank', 'verdict', 'lean/AIRLean/Verdict/Seal.lean', 'verdictcheck',
           '  decide (tierRank r.tier ≤ tierRank c.tier) &&', '  true &&', 'allows a DEFINITE seal record to authorize a CONFIRMED report finding'),
    Mutant('seal-authorized-decider', 'verdict', 'lean/AIRLean/Verdict/Seal.lean', 'verdictcheck',
           '  (allowed c).contains (r.decider, r.source) &&', '  true &&', 'allows any decider seal record to authorize an unrelated finding source'),
    Mutant('observed-failing-drop', 'verdict', 'lean/AIRLean/Verdict/Observed.lean', 'verdictcheck',
           'def failing (cs : List (String × Bool)) : List String :=\n  cs.filterMap fun p => if p.2 then none else some p.1', 'def failing (cs : List (String × Bool)) : List String :=\n  cs.filterMap fun _ => none', 'accepts observed CONFIRMED findings even when required conditions fail'),
    Mutant('observed-rejection-bypass', 'verdict', 'lean/AIRLean/Verdict/Observed.lean', 'verdictcheck',
           '  if signal.isNone && rejectionTypes.contains et then (REJECTION, et)', '  if false then (REJECTION, et)', 'misclassifies clean ValueError/RuntimeError rejection as internal GPU crash'),
    Mutant('fuzzgate-lean-element-bypass', 'verdict', 'lean/AIRLean/Verdict/FuzzGate.lean', 'verdictcheck',
           '    | .arr #[g, c] => pyEq g (.str "confirmed") && pyEq c (.str "within")', '    | .arr #[g, _] => pyEq g (.str "confirmed")', 'promotes fuzz finding even when CPU reference is not within the Lean bound'),
    Mutant('fuzzgate-reps3-bypass', 'verdict', 'lean/AIRLean/Verdict/FuzzGate.lean', 'verdictcheck',
           '  | some r => r == 3', '  | some _ => true', 'promotes fuzz finding with fewer than 3 reproducible GPU runs'),
    Mutant('staged-detmask-ignore-nondet', 'verdict', 'lean/AIRLean/Verdict/StageD.lean', 'verdictcheck',
           '      if o.get! i != base.get! i then det := det.set! i 0', '      if false then det := det.set! i 0', 'treats nondeterministic GPU bytes as deterministic in Stage D diffexec'),
    Mutant('diffexec-format-sig-close8', 'verdict', 'lean/AIRLean/Verdict/Diffexec.lean', 'verdictcheck',
           '      if w == 0 || close8 (scaled k g) w then none', '      if false then none', 'flags close/zero float values as bfloat-vs-half format mismatch'),
    Mutant('shadow-lvl-join-drop-gen', 'shadow', 'lean/AIRLean/Sem/Shadow.lean', 'monitorcheck',
           'def Lvl.join : Lvl → Lvl → Lvl\n  | .exact, b => b\n  | a, .exact => a', 'def Lvl.join : Lvl → Lvl → Lvl\n  | .exact, _ => .exact\n  | a, .exact => a', 'drops taint when joining exact with generated/approx value'),
    Mutant('shadow-bits-exact-ignore-varies', 'shadow', 'lean/AIRLean/Sem/Shadow.lean', 'monitorcheck',
           'def Sh.bitsExact (s : Sh) : Bool := s.lvl == .exact && s.bad.all fun b => !b.kind.varies && !b.taint', 'def Sh.bitsExact (s : Sh) : Bool := s.lvl == .exact', 'treats varying undef/uninit bits as exact for sdiv-overflow',
           proof_modules=('AIRLean.Sem.ShadowSound', 'AIRLean.Sem.MonitorSound')),
    Mutant('shadow-raise-path-taint', 'shadow', 'lean/AIRLean/Sem/Shadow.lean', 'monitorcheck',
           'def Sh.raise (s : Sh) : Sh := { lvl := .both, bad := s.bad.map ({ · with taint := true }) }', 'def Sh.raise (s : Sh) : Sh := s', 'drops path taint when storing/assigning under a tainted branch'),
    Mutant('shadow-approx-op', 'shadow', 'lean/AIRLean/Sem/Shadow.lean', 'monitorcheck',
           'def Sh.approx (s : Sh) : Sh := { lvl := s.lvl.join .apx, bad := s.bad.map ({ · with taint := true }) }', 'def Sh.approx (s : Sh) : Sh := s', 'drops approximate-operation taint'),
    Mutant('shadow-freeze-drop-stale', 'shadow', 'lean/AIRLean/Sem/Shadow.lean', 'leaneval',
           'def Kind.keptByFreeze : Kind → Bool\n  | .inactive | .stale | .race => true', 'def Kind.keptByFreeze : Kind → Bool\n  | .race => true', 'lets LLVM freeze erase hardware inactive-lane or stale values',
           proof_modules=('AIRLean.Sem.ShadowSound', 'AIRLean.Sem.MonitorSound')),
    Mutant('rules-tier-ignore-path', 'shadow', 'lean/AIRLean/Sem/RulesDefs.lean', 'monitorcheck',
           'def tierOf (p : Path) (s : Sh) : Tier := if !p.high && s.isExact then .definite else .suspect', 'def tierOf (p : Path) (s : Sh) : Tier := if s.isExact then .definite else .suspect', 'ignores path taint when deciding DEFINITE fault tier'),
    Mutant('rules-oob-ignore-roundtrip', 'shadow', 'lean/AIRLean/Sem/RulesDefs.lean', 'monitorcheck',
           'def oobTier (p : Path) (addr : Sh) (roundtrip : Bool) : Tier :=\n  if roundtrip then .suspect else tierOf p addr', 'def oobTier (p : Path) (addr : Sh) (roundtrip : Bool) : Tier :=\n  tierOf p addr', 'promotes gep-roundtrip OOB to DEFINITE'),
    Mutant('rules-unreachable-ignore-path', 'shadow', 'lean/AIRLean/Sem/RulesDefs.lean', 'monitorcheck',
           'def unreachableTier (p : Path) : Tier := if p.high then .suspect else .definite', 'def unreachableTier (p : Path) : Tier := .definite', 'promotes unreachable on a tainted path to DEFINITE'),
    Mutant('packedfloat-e4m3-nan-drop', 'shadow', 'lean/AIRLean/Sem/PackedFloat.lean', 'leaneval',
           '  if exp == 0xF && mant == 0x7 then', '  if false then', 'decodes FP8 E4M3 NaN (0x7F/0xFF) as a finite normal instead of NaN'),
    Mutant('texture-race-same-thread', 'shadow', 'lean/AIRLean/Sem/Texture.lean', 'leaneval',
           '  if read then\n    if inb then\n      for wa in dyn.writes.getD key #[] do\n        if wa.tid != tid then', '  if read then\n    if inb then\n      for wa in dyn.writes.getD key #[] do\n        if true then', 'reports a false texture data race when a thread reads its own write'),
    Mutant('finder-simdbar-drop-check', 'shadow', 'lean/AIRLean/Sem/Finder.lean', 'leaneval',
           '  if syncs.isEmpty then pure r', '  if true then pure r', 'skips intra-SIMD-group barrier divergence checking'),
    Mutant('coverage-sampled-as-full', 'deciders', 'lean/AIRLean/Coverage/Rules.lean', 'coveragecheck',
           '  else if r.run < r.total then (if r.timeLimited then .timeLimited else .sampled)', '  else if false then (if r.timeLimited then .timeLimited else .sampled)', 'counts sampled/time-limited launches as full 100% coverage',
           proof_modules=('AIRLean.Coverage.Proofs',)),
    Mutant('coverage-inexact-as-full', 'deciders', 'lean/AIRLean/Coverage/Rules.lean', 'coveragecheck',
           '  else if !r.exact || skipped then .generated', '  else if false then .generated', 'counts generated/inexact-input launches as full exact coverage',
           proof_modules=('AIRLean.Coverage.Proofs',)),
    Mutant('coverage-represented-as-own', 'deciders', 'lean/AIRLean/Coverage/Rules.lean', 'coveragecheck',
           '  if !r.own then .represented', '  if false then .represented', 'counts represented deduplicated launches as directly analysed',
           proof_modules=('AIRLean.Coverage.Proofs',)),
    Mutant('hazard-backs-drop-diff', 'deciders', 'lean/AIRLean/Hazard/HazardRules.lean', 'hazardcheck',
           '  if x.hit && x.writes && x.known && x.seen x.dir true != x.seen x.dir false then some x.dir else none', '  if x.hit && x.writes && x.known then some x.dir else none', 'marks benign identical-value inter-dispatch overlap as DEFINITE race',
           proof_modules=('AIRLean.Hazard.HazardRulesProofs',)),
    Mutant('hazard-known-ignore-aiV', 'deciders', 'lean/AIRLean/Hazard/HazardRules.lean', 'hazardcheck',
           '    (!(x.aw != 0 && x.bw == 0) || x.aiV == 1) && (!(x.bw != 0 && x.aw == 0) || x.biV == 1)', '    true', 'promotes RAW/WAR inter-dispatch race without knowing the byte before the writer',
           proof_modules=('AIRLean.Hazard.HazardRulesProofs',)),
    Mutant('hazard-measured-all-true', 'deciders', 'lean/AIRLean/Hazard/HazardRules.lean', 'hazardcheck',
           '  | .crossQueue, _ => true\n  | _, _ => false', '  | .crossQueue, _ => true\n  | _, _ => true', 'treats unmeasured partialBarrier/crossEncoder relations as GPU-confirmed',
           proof_modules=('AIRLean.Hazard.HazardRulesProofs',)),
    Mutant('hazard-rel-ignore-barrier', 'deciders', 'lean/AIRLean/Hazard/HazardRules.lean', 'hazardcheck',
           '    if ∃ br ∈ t.barriers, br.enc = a.enc ∧ a.n < br.n ∧ br.n < b.n then .partialBarrier', '    if false then .partialBarrier', 'ignores partial barrier between concurrent dispatches',
           proof_modules=('AIRLean.Hazard.HazardRulesProofs',)),
    Mutant('api-uaf-ignore-unretained', 'deciders', 'lean/AIRLean/Api/ApiRules.lean', 'apicheck',
           '  else if r.how.isDestroy && !ci.unretained then (.none, f)', '  else if false then (.none, f)', 'reports false UAF on retained command buffers (which retain their buffers)',
           proof_modules=('AIRLean.Api.ApiRulesProofs',)),
    Mutant('api-uaf-ignore-how-free', 'deciders', 'lean/AIRLean/Api/ApiRules.lean', 'apicheck',
           '  else if !reclaims r p then (.suspect, f)', '  else if false then (.suspect, f)', 'promotes volatile/empty purgeable release to DEFINITE UAF',
           proof_modules=('AIRLean.Api.ApiRulesProofs',)),
    Mutant('api-uaf-ignore-seen-sig', 'deciders', 'lean/AIRLean/Api/ApiRules.lean', 'apicheck',
           '  else if (t.cb p.cb).isSome && p.access && (commitAfter ci r.n || !(f.seen || f.sig)) then (.definite, f)', '  else if (t.cb p.cb).isSome && p.access then (.definite, f)', 'promotes UAF to DEFINITE even when completion or a signal already happened',
           proof_modules=('AIRLean.Api.ApiRulesProofs',)),
    Mutant('fuzz-judge-num-drop-far', 'deciders', 'lean/AIRLean/Fuzz/Check.lean', 'fuzzcheck',
           '    else if m.encl.all (far m.bound v) then', '    else if true then', 'confirms every numeric GPU output even when within the exact error bound'),
    Mutant('fuzz-judge-nan-drop-finite', 'deciders', 'lean/AIRLean/Fuzz/Check.lean', 'fuzzcheck',
           '    if m.finite then { o with verdict := .confirmed, why := "NaN where every evaluation in the model is finite" }', '    if true then { o with verdict := .confirmed, why := "NaN where every evaluation in the model is finite" }', 'confirms NaN output even when the model permits non-finite results'),
    Mutant('fuzz-judge-inf-drop-omax', 'deciders', 'lean/AIRLean/Fuzz/Check.lean', 'fuzzcheck',
           '    if m.finite ∧ m.encl.all (fun I => I.mag + m.bound < m.omax) then', '    if m.finite then', 'confirms Inf output even when rounding can legally overflow to Inf'),
    Mutant('fuzz-exact-drop-evEq', 'deciders', 'lean/AIRLean/Fuzz/More.lean', 'fuzzcheck',
           '  return if es.any (evEq f g) then o else { o with verdict := .confirmed, why := s!"the GPU value is not {what}" }', '  return { o with verdict := .confirmed, why := s!"the GPU value is not {what}" }', 'confirms exact-op fuzz cases even when GPU matches the expected value'),
    Mutant('overflow-definite-ignore-taint', 'deciders', 'lean/AIRLean/Overflow/RunNI.lean', 'overflowcheck',
           '  !f.tainted && decide (0 ≤ f.ex) && decide (f.ex + size ≤ cap) && flags.isEmpty', '  decide (0 ≤ f.ex) && decide (f.ex + size ≤ cap) && flags.isEmpty', 'promotes tainted data-dependent 32-bit wrap to DEFINITE overflow',
           proof_modules=('AIRLean.Overflow.RunNIProofs',)),
    Mutant('overflow-definite-ignore-cap', 'deciders', 'lean/AIRLean/Overflow/RunNI.lean', 'overflowcheck',
           '  !f.tainted && decide (0 ≤ f.ex) && decide (f.ex + size ≤ cap) && flags.isEmpty', '  !f.tainted && decide (0 ≤ f.ex) && flags.isEmpty', 'promotes 32-bit wrap outside the buffer cap to DEFINITE overflow',
           proof_modules=('AIRLean.Overflow.RunNIProofs',)),
    Mutant('overflow-definite-ignore-flags', 'deciders', 'lean/AIRLean/Overflow/RunNI.lean', 'overflowcheck',
           '  !f.tainted && decide (0 ≤ f.ex) && decide (f.ex + size ≤ cap) && flags.isEmpty', '  !f.tainted && decide (0 ≤ f.ex) && decide (f.ex + size ≤ cap)', 'promotes nsw/nuw-poisoned 32-bit wrap to DEFINITE overflow',
           proof_modules=('AIRLean.Overflow.RunNIProofs',)),
    Mutant('nan-origin-ignore-inexact-bind', 'deciders', 'lean/AIRLean/Nan/OriginDefs.lean', 'nancheck',
           '  else if !b.exact then [s!"binding {b.index} is not exact"] else []', '  else if false then [] else []', 'judges NaN origin as clean-input birth even when an input snapshot is inexact'),
    Mutant('nan-origin-witness-drop-changed', 'deciders', 'lean/AIRLean/Nan/OriginDefs.lean', 'nancheck',
           '  | some w => w.toNat < 2 ^ k.bits && (isNaN k w || isInf k w) && o.old != some w', '  | some w => w.toNat < 2 ^ k.bits && (isNaN k w || isInf k w)', 'accepts unchanged pre-existing NaN as newly created NaN origin'),
    Mutant('nan-precision-loses-ignore-noloss', 'deciders', 'lean/AIRLean/Nan/Precision.lean', 'nancheck',
           '    b == 0 || (!noLoss k x s && decide (b ≤ k.p) && decide (pow2 (ulpExp k s - k.p + b) ≤ ab (x - s)))', '    b == 0 || (decide (b ≤ k.p) && decide (pow2 (ulpExp k s - k.p + b) ≤ ab (x - s)))', 'reports precision loss on subnormal underflow or equal values'),
    Mutant('decidercert-fuzz-always-verified', 'deciders', 'lean/AIRLean/Rec/DeciderCert.lean', 'airlean-check',
           '  | _ :: "confirmed" :: _ => .verified', '  | _ :: "within" :: _ => .verified\n  | _ :: "confirmed" :: _ => .verified', 'verifies a fuzzcheck certificate whose GPU value is within the bound'),
    Mutant('decidercert-observed-always-verified', 'deciders', 'lean/AIRLean/Rec/DeciderCert.lean', 'airlean-check',
           'def observedVerdict (miss : List String) : Status :=\n  if miss.isEmpty then .verified else .refuted', 'def observedVerdict (_miss : List String) : Status :=\n  .verified', 'verifies observed certificates even when required evidence conditions fail'),
    Mutant('aircheck-seal-trust-json-tier', 'deciders', 'lean/Cmd/AirCheck.lean', 'airlean-check',
           '          some { decider := "airlean-check", source, kind,\n                 tier := AIRLean.Verdict.Seal.DEFINITE, kernel, line, rule }', '          some { decider := "airlean-check", source, kind,\n                 tier := (f.getObjValAs? String "tier").toOption.getD AIRLean.Verdict.Seal.DEFINITE, kernel, line, rule }', "allows untrusted certificate JSON tier='confirmed' to forge a CONFIRMED seal"),
    Mutant('symb-solve-skip-lrat-check', 'deciders', 'lean/AIRLean/Symb/Solve.lean', 'symbcheck',
           '      return if ok then .valid times n else .unknown s!"proof rejected {times}" n', '      return .valid times n', 'accepts UNSAT from CaDiCaL without verifying its LRAT proof in Lean',
           proof_modules=('AIRLean.Symb.SolveProofs',)),
    Mutant('symb-check-ignore-goal-width', 'deciders', 'lean/Cmd/SymbCheck.lean', 'symbcheck',
           '          match q.expect g 1 with\n          | .error e => pure s!"error {e}"\n          | .ok () => answerLine o q g', '          answerLine o q g', 'accepts non-boolean goal width in symbcheck formula queries'),
    Mutant('reportcmd-sarif-definite-note', 'deciders', 'lean/AIRLean/Report/Formats.lean', 'reportcmd',
           '  | "definite"  => "error"', '  | "definite"  => "note"', 'downgrades DEFINITE SARIF level from error to note'),
    Mutant('enginecmd-config-invert-precedence', 'deciders', 'lean/AIRLean/Engine/ConfigParse.lean', 'enginecmd',
           '  overlayConfig cli (overlayConfig file defaults)', '  overlayConfig file (overlayConfig cli defaults)', 'lets config file override CLI options'),
    Mutant('reccmd-redact-ignore-sensitive-env', 'deciders', 'lean/AIRLean/Rec/Redact.lean', 'reccmd',
           '  sensitiveEnvPatterns.any (fun pat => containsSubstr ku pat)', '  false', 'leaks API_KEY/TOKEN/SECRET env vars unredacted',
           proof_modules=('AIRLean.Rec.RedactProofs',)),
    Mutant('hazardextcmd-float3-align12', 'deciders', 'lean/AIRLean/Verdict/ClangAbiParse.lean', 'hazardextcmd',
           '  | "int3" | "uint3" | "float3" => some (16, 16)', '  | "int3" | "uint3" | "float3" => some (12, 4)', 'treats MSL float3 as 12-byte packed instead of 16-byte aligned'),
    Mutant('explainperfcmd-perf-invert-regression', 'deciders', 'lean/AIRLean/Report/PerfDiff.lean', 'explainperfcmd',
           '  if newNs > oldNs then .regression', '  if newNs > oldNs then .speedup', 'classifies slower kernel timing as a speedup instead of regression'),
    Mutant('utilcmd-mutate-builderr-as-killed', 'deciders', 'lean/AIRLean/Engine/MutateCore.lean', 'utilcmd',
           '  if inp.hasBuildError || inp.hasSyntaxError ||\n     decide (inp.status = .buildError) || decide (inp.status = .syntaxError) || decide (inp.status = .parseError) then\n    .invalid_mutant', '  if inp.hasBuildError || inp.hasSyntaxError ||\n     decide (inp.status = .buildError) || decide (inp.status = .syntaxError) || decide (inp.status = .parseError) then\n    .killed_proof', 'counts build/syntax errors as proof kills'),
    Mutant('pipeline-replay-zero-passed', 'deciders', 'lean/AIRLean/Native/Pipeline.lean', 'nativecli',
           '  else if replayed == 0 then .notRun', '  else if replayed == 0 then .passed',
           'reports Stage A / Stage D as passed even when 0 launches executed'),
    Mutant('pipeline-eval-not-ran-passed', 'deciders', 'lean/AIRLean/Native/Pipeline.lean', 'nativecli',
           '  else if !ran then .notRun', '  else if !ran then .passed',
           'reports Stage B / Stage C as passed even when nothing ran'),
    Mutant('pipeline-inter-no-events-passed', 'deciders', 'lean/AIRLean/Native/Pipeline.lean', 'nativecli',
           '  else if !hasEvents then .notRun', '  else if !hasEvents then .passed',
           'reports inter-dispatch hazard check as passed even without .events.jsonl'),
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
        for pm in m.proof_modules:
            pm_path = LEAN / (pm.replace(".", "/") + ".lean")
            if not pm_path.is_file():
                problems.append(f"{m.name}: missing proof module {pm} ({pm_path})")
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
    "invalid field",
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
    "dependent elimination failed",
    "failed to solve equation",
    "`grind` failed",
    "missing cases:",
    "not a definitional equality",
    "invalid projection",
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

    lower_out = output.lower()
    for marker in NON_KILL_ERROR_MARKERS:
        hit = (lambda s, m=marker: m in s) if marker.isupper() else (lambda s, m=marker.lower(): m in s.lower())
        if (marker in output) if marker.isupper() else (marker.lower() in lower_out):
            first_line = next((ln.strip() for ln in output.splitlines() if hit(ln)), marker)
            return ("error", f"non-proof error marker {marker!r}: {first_line}"[:200])

    diags = _parse_lean_diagnostics(output)
    if not diags:
        fallback = next(
            (ln.strip() for ln in output.splitlines() if "error:" in ln or ln.strip()),
            "no Lean file diagnostic",
        )
        return ("error", f"lake build exit 1 without Lean file diagnostic: {fallback}"[:200])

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
        mut_norm, (lo, hi) = _norm_lean_path(mutated_file), mutated_lines
        inside = [d for d in diags if _norm_lean_path(d[0]) == mut_norm and lo <= d[1] <= hi]
        if inside:
            return ("error", f"diagnostic inside mutated definition span {mut_norm}:{lo}-{hi}: {inside[0][2]}"[:200])
        return ("killed-proof", diags[0][2][:200])

    return ("killed-proof", diags[0][2][:200])


def _companion_proof_mods(m: Mutant) -> list[str]:
    mods: list[str] = []
    if m.rel_path.startswith("lean/") and m.rel_path.endswith("Defs.lean"):
        companion = m.rel_path.removesuffix("Defs.lean") + ".lean"
        if (REPO / companion).is_file():
            mods.append(companion.removeprefix("lean/").removesuffix(".lean").replace("/", "."))
    return list(dict.fromkeys([*mods, *m.proof_modules]))


def _stamp_hosts(lx, targets: list[str] | set[str]) -> None:
    hosts = tuple(h for h in (lx.PROD_BIN, lx.TEST_BIN) if h in targets)
    if hosts:
        lx.stamp_prebuilt(hosts=hosts)
        lx.ensure_shims(names=tuple(n for n in lx.EXES if lx.host_bin(n) in hosts))


def _restore_lake_targets(lake: str, env: dict[str, str], targets: list[str], *, timeout: float, lx) -> None:
    if not targets:
        return
    try:
        r = subprocess.run([lake, "build", *targets], cwd=LEAN, env=env, check=False, capture_output=True, text=True, timeout=timeout)
    except (subprocess.TimeoutExpired, OSError) as exc:
        print(f"lean_verify: restore `lake build {' '.join(targets)}` failed: {exc}", file=sys.stderr)
        return
    if r.returncode != 0:
        print(f"lean_verify: restore `lake build {' '.join(targets)}` exited {r.returncode}: {r.stderr[-300:]}", file=sys.stderr)
        return
    _stamp_hosts(lx, targets)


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
    lean_env = _lean_env()
    lake = _find_tool("lake", lean_env)
    sys.path.insert(0, str(REPO))
    from airlean import lean as _lx
    build_target = _lx.host_bin(m.target_exe)
    mod_name = (
        m.rel_path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")
        if m.rel_path.startswith("lean/") and m.rel_path.endswith(".lean")
        else None
    )
    comp_mods = _companion_proof_mods(m)
    if proof_only and mod_name is not None:
        # Proof kills fail during Lean elaboration of the mutated module (or its companion proof
        # modules) — avoid relinking the entire executable unless the module-level check survives.
        build_targets = [mod_name, *comp_mods]
    else:
        build_targets = [build_target]
        if not proof_only and _lx.TEST_BIN not in build_targets:
            build_targets.append(_lx.TEST_BIN)
        build_targets.extend(cm for cm in comp_mods if cm not in build_targets)
    t0 = time.monotonic()
    dirty_targets: set[str] = set()
    try:
        p.write_text(orig.replace(m.old, m.new, 1))
        dirty_targets.update(build_targets)
        try:
            b = subprocess.run([lake, "build", *build_targets], cwd=LEAN, env=lean_env, capture_output=True, text=True, timeout=build_timeout)
            if proof_only and b.returncode == 0 and build_target not in build_targets:
                dirty_targets.add(build_target)
                b = subprocess.run([lake, "build", build_target], cwd=LEAN, env=lean_env, capture_output=True, text=True, timeout=build_timeout)
        except subprocess.TimeoutExpired:
            return MutantResult(m.name, m.group, "error", time.monotonic() - t0,
                                f"lake build {m.target_exe} timed out after {build_timeout}s")
        if b.returncode != 0:
            status, detail = classify_proof_kill(
                b.returncode, b.stdout + "\n" + b.stderr, mutated_file=m.rel_path, mutated_lines=mutated_lines,
            )
            return MutantResult(m.name, m.group, status, time.monotonic() - t0, detail)

        if proof_only:
            return MutantResult(m.name, m.group, "survived", time.monotonic() - t0,
                                f"built {m.target_exe} cleanly (proof-only mode)")

        _stamp_hosts(_lx, build_targets)
        env = {k: v for k, v in os.environ.items()
               if not k.startswith(("DYLD_", "MTLREC_")) and k not in ("AIRLEAN_SKIP_LOG", "PYTEST_XDIST_WORKER")}
        env.update(AIRLEAN_PREBUILT_LEAN="1", AIRLEAN_NO_GPU="1")
        try:
            t = subprocess.run(
                [py, "-m", "pytest", "-q", "-x", "--tb=short", "-m", "not gpu and not corpus and not slow", *m.tests],
                cwd=REPO, capture_output=True, text=True, timeout=test_timeout, env=env,
            )
        except subprocess.TimeoutExpired:
            return MutantResult(m.name, m.group, "error", time.monotonic() - t0,
                                f"pytest timed out after {test_timeout}s")
        if t.returncode != 0:
            if t.returncode == 1:
                fail_line = next((ln.strip() for ln in (t.stdout + "\n" + t.stderr).splitlines() if ln.startswith("FAILED ")), None)
                if fail_line is not None:
                    return MutantResult(m.name, m.group, "killed-test", time.monotonic() - t0, fail_line[:200])
            err_line = next((ln.strip() for ln in (t.stderr + "\n" + t.stdout).splitlines() if ln.strip()), f"pytest exit {t.returncode}")
            prefix = "pytest exit 1 without FAILED test" if t.returncode == 1 else f"pytest exit {t.returncode}"
            return MutantResult(m.name, m.group, "error", time.monotonic() - t0, f"{prefix}: {err_line}"[:200])

        return MutantResult(m.name, m.group, "survived", time.monotonic() - t0,
                            f"passed {m.target_exe} + {' '.join(m.tests)}")
    finally:
        p.write_text(orig)
        if dirty_targets:
            _restore_lake_targets(lake, lean_env, sorted(dirty_targets), timeout=build_timeout, lx=_lx)


def run_mutants(selected: list[Mutant], *, py: str = sys.executable,
                proof_only: bool = False, progress: bool = False) -> list[MutantResult]:
    """Run all `selected` mutants and restore clean Lean executables/oleans afterwards."""
    results: list[MutantResult] = []
    touched_targets: set[str] = set()
    lean_env = _lean_env()
    lake = _find_tool("lake", lean_env)
    sys.path.insert(0, str(REPO))
    from airlean import lean as _lx

    def _on_sigterm(_signum, _frame):
        raise SystemExit(143)
    prev_sigterm = signal.signal(signal.SIGTERM, _on_sigterm)
    try:
        for m in selected:
            touched_targets.add(_lx.host_bin(m.target_exe))
            if not proof_only:
                touched_targets.add(_lx.TEST_BIN)
            if m.rel_path.startswith("lean/") and m.rel_path.endswith(".lean"):
                touched_targets.add(m.rel_path.removeprefix("lean/").removesuffix(".lean").replace("/", "."))
            touched_targets.update(_companion_proof_mods(m))
            r = run_mutant(m, py=py, proof_only=proof_only)
            results.append(r)
            if progress:
                print(f"  [{len(results):2d}/{len(selected)}] {r.status:12s} {r.name:34s} ({r.seconds:5.1f}s)",
                      file=sys.stderr, flush=True)
    finally:
        signal.signal(signal.SIGTERM, prev_sigterm)
        if touched_targets:
            _restore_lake_targets(lake, lean_env, sorted(touched_targets), timeout=300.0, lx=_lx)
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
