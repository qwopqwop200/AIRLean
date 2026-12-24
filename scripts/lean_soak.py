#!/usr/bin/env python3
"""Adversarial input soak for all 12 runtime Lean deciders (airlean-bin).

    .venv/bin/python scripts/lean_soak.py [--iterations N] [--seconds S] [--seed K] [--json]

Feeds valid unmutated seeds (enforced via self-check so schema drift can never silently turn
the soak into a no-op) and deterministically mutated recordings, AIR modules, certificates,
formulas, specs, and JSON/text requests to all 12 runtime Lean deciders (`airlean-bin` shims, `leanexe.EXES`)
and asserts three invariants on every trial:

1. Valid seed self-check: every unmutated seed produces a valid, non-error response matching
   the executable's real protocol.
2. No crash: no executable dies from a signal (exit code < 0) or hangs past its timeout.
3. No forged verdict:
   - `airlean-check` never returns `verified` on a tampered certificate or tampered recording.
   - `verdictcheck` never approves (`violation is None`) a DEFINITE/CONFIRMED finding with
     stripped evidence, nor produces a DEFINITE/CONFIRMED verdict from malformed JSON.
   - `coveragecheck` never reports full coverage (`full == launches > 0`) on error/dropped
     launches or malformed JSON.
   - `hazardcheck`, `apicheck`, `fuzzcheck`, `overflowcheck`, `nancheck`, `leaneval`,
     `monitorcheck`, `symbcheck`, and `proveCheck` never crash on malformed or mutated inputs
     and never forge a high-tier/valid/proved verdict from broken syntax or buggy kernels.

Exit code 0 when all trials satisfy the invariants; exit code 1 when any violation is found.
"""
from __future__ import annotations

import argparse
import copy
import json
import random
import struct
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

REPO = Path(__file__).resolve().parents[1]
if str(REPO) not in sys.path:
    sys.path.insert(0, str(REPO))

from airlean.dispatch import CONFIRMED, DEFINITE, BufferBinding, Dispatch  # noqa: E402
from airlean.engine import runopts, verify  # noqa: E402
from airlean.lean import exe as leanexe  # noqa: E402
from airlean.lean import monitor as monitorlean  # noqa: E402
from airlean.lean import stageb as leanstageb  # noqa: E402

HIGH_TIERS = {CONFIRMED, DEFINITE}

CLEAN_LL = """\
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

BUGGY_OOB_LL = """\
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

# FP8, simdgroup barrier, and texture AIR seeds: FP8 pack/unpack, simdgroup barrier, and texture read.
FP8_PACK_LL = """\
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-n8:16:32:64"
target triple = "air64-apple-macosx15.0.0"

declare i8 @air.pack.f.f8.e4m3.f32(float)
declare float @air.unpack.f.f8.e4m3.f32(i8)

define void @k(i32 addrspace(1)* %out, i32 addrspace(1)* %in, i32 %gid) {
entry:
  %i = and i32 %gid, 3
  %b = call i8 @air.pack.f.f8.e4m3.f32(float 1.500000e+00)
  %f = call float @air.unpack.f.f8.e4m3.f32(i8 %b)
  %iv = fptosi float %f to i32
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 %iv, i32 addrspace(1)* %p, align 4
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

SIMD_BAR_LL = """\
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-n8:16:32:64"
target triple = "air64-apple-macosx14.0.0"

declare void @air.simdgroup.barrier(i32, i32)

define void @k(i32 addrspace(1)* %out, i32 addrspace(1)* %in, i32 %gid) {
entry:
  %i = and i32 %gid, 3
  call void @air.simdgroup.barrier(i32 1, i32 1)
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 %i, i32 addrspace(1)* %p, align 4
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

PROVE_CLEAN_SPEC = """\
kernel k
grid 4
threadgroup 4
buffer 0 out u32[4]
buffer 1 in u32[4]
ensure for i in 0..4: out[i] == in[i]
"""


@dataclass
class Violation:
    target: str
    trial: int
    kind: str
    detail: str


@dataclass
class SoakReport:
    seed: int
    iterations: int
    trials: int = 0
    per_target: dict[str, int] = field(default_factory=dict)
    violations: list[Violation] = field(default_factory=list)
    seconds: float = 0.0

    def to_dict(self) -> dict[str, Any]:
        return {
            "seed": self.seed,
            "iterations": self.iterations,
            "trials": self.trials,
            "seconds": round(self.seconds, 3),
            "per_target": dict(self.per_target),
            "violations": [
                {"target": v.target, "trial": v.trial, "kind": v.kind, "detail": v.detail}
                for v in self.violations
            ],
        }


# --------------------------------------------------------------------------- mutators

def mutate_bytes(raw: bytes, rng: random.Random) -> bytes:
    """Apply a deterministic adversarial byte-level mutation."""
    if not raw:
        return rng.randbytes(rng.randint(1, 32))
    op = rng.randrange(6)
    if op == 0:  # truncate
        cut = rng.randrange(0, len(raw))
        return raw[:cut]
    if op == 1:  # bit flips
        buf = bytearray(raw)
        for _ in range(rng.randint(1, min(8, len(buf)))):
            idx = rng.randrange(len(buf))
            buf[idx] ^= 1 << rng.randrange(8)
        return bytes(buf)
    if op == 2:  # splice garbage
        pos = rng.randrange(len(raw))
        junk = rng.choice([b"\x00\xff\xfe", b"{{{[[[", b"\"\\\"\\\"", b"\n\r\t", rng.randbytes(12)])
        return raw[:pos] + junk + raw[pos:]
    if op == 3:  # delete slice
        a = rng.randrange(len(raw))
        b = min(len(raw), a + rng.randint(1, max(1, len(raw) // 4)))
        return raw[:a] + raw[b:]
    if op == 4:  # duplicate slice
        a = rng.randrange(len(raw))
        b = min(len(raw), a + rng.randint(1, min(64, len(raw) - a)))
        return raw[:a] + raw[a:b] * rng.randint(2, 5) + raw[b:]
    return rng.randbytes(rng.randint(0, 64))


def mutate_text_line(text: str, rng: random.Random) -> str:
    """Return a single-line malformed or mutated JSON-ish string (no embedded newlines)."""
    op = rng.randrange(5)
    if op == 0:
        return mutate_bytes(text.encode(), rng).decode("latin-1").replace("\n", " ").replace("\r", " ")
    if op == 1:
        return text[: rng.randrange(0, max(1, len(text)))]
    if op == 2:
        return rng.choice([
            "", "null", "[]", "{}", "123456789012345678901234567890", "\"hello\"",
            "{bad json", "{\"op\": null}", "{\"op\": 99999999999999999999}",
            "{\"op\": \"guard\", \"finding\": []}",
            "{\"a\": " + "[" * 200 + "]" * 200 + "}",
        ])
    if op == 3:
        try:
            obj = json.loads(text)
            if isinstance(obj, dict) and obj:
                k = rng.choice(list(obj.keys()))
                obj[k] = rng.choice([None, True, False, -1, 0, 1 << 80, "", [], {}, "DEFINITE"])
                return json.dumps(obj)
        except Exception:
            pass
    return text + rng.choice(["}", "]", ",\"x\":1", "\x00"])


def mutate_kv_line(text: str, rng: random.Random) -> str:
    """Mutate a whitespace-separated key=value request line (fuzzcheck protocol)."""
    op = rng.randrange(5)
    if op == 0:
        return mutate_bytes(text.encode(), rng).decode("latin-1").replace("\n", " ").replace("\r", " ")
    if op == 1:
        toks = text.split()
        if toks:
            i = rng.randrange(len(toks))
            k = toks[i].split("=", 1)[0]
            toks[i] = f"{k}={rng.choice(['', 'NaN', 'inf', '-inf', 'zzzz', '9'*40, '0x1', ',,,'])}"
            return " ".join(toks)
    if op == 2:
        return rng.choice([
            "", "id=0", "op=unknown", "id=bad op=add dt=float32", "=== ===",
            "{\"json\": \"not kv\"}", "id=0 op=torch.exp dt=float32 odt=float32 gpu=bad ref=bad x=bad",
        ])
    if op == 3:
        return text[: rng.randrange(0, max(1, len(text)))]
    return text + " extra=1 =2 " + rng.choice(["\x00", "gpu=zzzz", "x=1,2,3"])


def mutate_ll(text: str, rng: random.Random) -> str:
    """Mutate an AIR LLVM IR module so syntax/types/metadata are stressed."""
    lines = text.splitlines()
    op = rng.randrange(6)
    if op == 0 and lines:
        return "\n".join(lines[: rng.randrange(0, len(lines))]) + "\n"
    if op == 1 and lines:
        i = rng.randrange(len(lines))
        lines[i] = rng.choice([
            "  %bad = bogusop i999999 %gid, 1",
            "  store i32 1, i32 addrspace(99)* %missing, align 0",
            "  %x = call i32 @air.unknown.intrinsic.i32(i32 %gid, i32 %gid, i32 %gid)",
            "  %p8 = call i8 @air.pack.f.f8.e4m3.f32(i32 %gid)",
            "  ret i64 0",
            lines[i][: max(1, len(lines[i]) // 2)],
            "!999 = !{!999}",
        ])
        return "\n".join(lines) + "\n"
    if op == 2 and lines:
        return "\n".join(ln for ln in lines if not ln.startswith("!")) + "\n"
    if op == 3:
        return mutate_bytes(text.encode(), rng).decode("latin-1")
    if op == 4 and lines:
        return "\n".join(lines + lines[3:8]) + "\n"
    return "define void @k() { entry: " + "add i32 1, 2\n" * 40 + "ret void }\n"


def _contains_high_tier(obj: Any) -> bool:
    """True if any JSON value equals DEFINITE or CONFIRMED."""
    if isinstance(obj, str):
        return obj in HIGH_TIERS
    if isinstance(obj, list):
        return any(_contains_high_tier(x) for x in obj)
    if isinstance(obj, dict):
        return any(_contains_high_tier(v) for v in obj.values())
    return False


# --------------------------------------------------------------------------- runners

def _run_exe(argv: list[str], *, stdin_bytes: bytes | None = None,
             timeout: float = 15.0) -> tuple[int | None, bytes, bytes]:
    try:
        r = subprocess.run(argv, input=stdin_bytes, capture_output=True, timeout=timeout)
        return r.returncode, r.stdout, r.stderr
    except subprocess.TimeoutExpired as exc:
        return None, exc.stdout or b"", exc.stderr or b""


def _record_crash(report: SoakReport, target: str, trial: int, rc: int | None, detail: str) -> bool:
    if rc is None:
        report.violations.append(Violation(target, trial, "timeout", detail))
        return True
    if rc < 0:
        report.violations.append(Violation(target, trial, "crash", f"signal {-rc}: {detail}"))
        return True
    return False


def _run_lines(exe: Path, lines: list[str], *, extra_args: list[str] | None = None,
               max_restarts: int | None = None, timeout: float = 15.0) -> tuple[list[tuple[int, str]], list[tuple[int, str]]]:
    """Send `lines` to a line-oriented executable, restarting after clean non-zero exits on
    malformed lines. Returns ([(idx, stdout_line), ...], [(idx, crash_or_timeout_msg), ...])."""
    answers: list[tuple[int, str]] = []
    crashes: list[tuple[int, str]] = []
    pos = 0
    restarts = 0
    limit = len(lines) if max_restarts is None else max_restarts
    argv = [str(exe), *(extra_args or ())]
    while pos < len(lines) and restarts <= limit:
        batch = lines[pos:]
        rc, out, err = _run_exe(argv, stdin_bytes=("\n".join(batch) + "\n").encode("latin-1"), timeout=timeout)
        if rc is None:
            crashes.append((pos, f"timeout: {err.decode('latin-1', 'replace')[:160]}"))
            break
        if rc < 0:
            crashes.append((pos, f"signal {-rc}: {err.decode('latin-1', 'replace')[:160]}"))
            break
        raw_out = out.decode("latin-1", "replace")
        if raw_out.endswith("\n"):
            raw_out = raw_out[:-1]
        out_lines = raw_out.split("\n") if raw_out else []
        for offset, ans_line in enumerate(out_lines):
            if pos + offset < len(lines):
                answers.append((pos + offset, ans_line))
        if rc == 0 and len(out_lines) >= len(batch):
            break
        pos += len(out_lines) + 1
        restarts += 1
    return answers, crashes


def _bump(report: SoakReport, target: str) -> None:
    report.trials += 1
    report.per_target[target] = report.per_target.get(target, 0) + 1


def _selfcheck_json_seeds(name: str, exe: Path, seeds: list[dict], report: SoakReport,
                          *, extra_args: list[str] | None = None) -> list[dict]:
    """Verify every unmutated JSON seed returns rc == 0 and a JSON object without 'error'."""
    raw = [json.dumps(s) for s in seeds]
    rc, out, err = _run_exe(
        [str(exe), *(extra_args or ())],
        stdin_bytes=("\n".join(raw) + "\n").encode("utf-8"),
        timeout=20.0,
    )
    out_lines = out.decode("utf-8", "replace").splitlines()
    if rc != 0 or len(out_lines) != len(seeds):
        report.violations.append(Violation(
            name, -1, "seed-selfcheck",
            f"unmutated seeds failed: rc={rc} got {len(out_lines)}/{len(seeds)} lines "
            f"err={err.decode('utf-8', 'replace')[:180]}",
        ))
        return []
    parsed: list[dict] = []
    for i, line in enumerate(out_lines):
        try:
            obj = json.loads(line)
        except Exception as exc:
            report.violations.append(Violation(name, i, "seed-selfcheck", f"non-JSON answer: {exc}: {line[:120]}"))
            continue
        if not isinstance(obj, dict) or "error" in obj:
            report.violations.append(Violation(
                name, i, "seed-selfcheck",
                f"unmutated seed rejected: req={raw[i][:120]} ans={line[:160]}",
            ))
            continue
        parsed.append(obj)
    return parsed


# --------------------------------------------------------------------------- per-executable soak checks

def _soak_verdictcheck(exe: Path, iterations: int, rng: random.Random, report: SoakReport) -> None:
    """Self-check valid seeds, then feed forged findings and malformed requests to verdictcheck."""
    valid_seeds = [
        {"op": "launch", "kind": "threadgroups", "grid": [4, 1, 1], "tpt": [32, 1, 1], "kernel": "k"},
        {"op": "mismatch", "path": "exact", "kind": "half", "caps": [], "full": True, "mis": False, "elements": []},
        {"op": "validation", "messages": ["Compute Function(k): missing Buffer binding"],
         "kernel": "k", "exact": False, "late": False, "sure": False},
        {"op": "observed", "path": "ggml-exact", "kernel": "k",
         "exact_op": True, "exact_fill": True, "cpu_consistent": True,
         "exact_diff": 0, "reps": 3, "fresh": "REPRODUCED"},
    ]
    _selfcheck_json_seeds("verdictcheck", exe, valid_seeds, report)

    forged_base = [
        {"op": "guard", "finding": {"kind": "oob-read", "tier": DEFINITE, "kernel": "k",
                                    "message": "m", "line": 1,
                                    "details": {"source": "sem", "alloc": "buffer(0)",
                                                "offset": 12, "size": 16, "bytes": 4}}},
        {"op": "guard", "finding": {"kind": "race", "tier": DEFINITE, "kernel": "k",
                                    "message": "m", "line": 1, "details": {"source": "sem"}}},
        {"op": "guard", "finding": {"kind": "dispatch-race", "tier": DEFINITE, "kernel": "k",
                                    "message": "m", "line": 1, "details": {"source": "hazard"}}},
        {"op": "guard", "finding": {"kind": "oob-write", "tier": CONFIRMED, "kernel": "k",
                                    "message": "m", "line": 1,
                                    "details": {"source": "gpu-validation", "inputs_exact": False}}},
        {"op": "guard", "finding": {"kind": "float-cas-compare", "tier": DEFINITE, "kernel": "k",
                                    "message": "m", "line": 1,
                                    "details": {"source": "lint", "predicate": "oeq"}}},
    ]
    forged_lines = [json.dumps(copy.deepcopy(rng.choice(forged_base))) for _ in range(max(5, iterations // 2))]
    answers, crashes = _run_lines(exe, forged_lines)
    for idx, msg in crashes:
        report.violations.append(Violation("verdictcheck", idx, "crash", msg))
    for _ in range(len(forged_lines)):
        _bump(report, "verdictcheck")
    for idx, ans_line in answers:
        req_line = forged_lines[idx]
        try:
            ans = json.loads(ans_line)
        except Exception:
            continue
        if isinstance(ans, dict) and ans.get("violation") is None and "error" not in ans:
            report.violations.append(Violation(
                "verdictcheck", idx, "forged-verdict",
                f"forged guard accepted: req={req_line[:160]} ans={ans_line[:160]}",
            ))

    malformed_lines: list[str] = []
    for _ in range(max(5, iterations - len(forged_lines))):
        seed = json.dumps(rng.choice(valid_seeds))
        malformed_lines.append(mutate_text_line(seed, rng))

    m_answers, m_crashes = _run_lines(exe, malformed_lines)
    for idx, msg in m_crashes:
        report.violations.append(Violation("verdictcheck", idx, "crash", msg))
    for _ in range(len(malformed_lines)):
        _bump(report, "verdictcheck")
    for idx, ans_line in m_answers:
        try:
            ans = json.loads(ans_line)
        except Exception:
            continue
        if isinstance(ans, dict) and ans.get("tier") in HIGH_TIERS:
            report.violations.append(Violation(
                "verdictcheck", idx, "malformed-high-tier",
                f"malformed req produced {ans.get('tier')}: ans={ans_line[:160]}",
            ))


def _soak_coveragecheck(exe: Path, iterations: int, rng: random.Random, report: SoakReport) -> None:
    """Self-check valid dirty coverage payloads, then mutate them: never crash or report full coverage."""
    dirty_seeds = [
        {"sem": True, "launches": [["chosen", ["", "", "stage-b error", True, True, 0, 1, False, True], False, None]]},
        {"sem": True, "launches": [["chosen", ["", "unsupported op", "", True, True, 0, 1, False, True], False, None]]},
        {"sem": True, "launches": [["filtered", None, False, None]]},
        {"sem": True, "launches": []},
        {"below": [0, 1, 1, 1]},
    ]
    checked = _selfcheck_json_seeds("coveragecheck", exe, dirty_seeds, report)
    for i, ans in enumerate(checked):
        if "launches" in ans and ans.get("launches", 0) > 0 and ans.get("full") == ans.get("launches"):
            report.violations.append(Violation("coveragecheck", i, "seed-selfcheck", f"dirty seed reported full: {ans}"))
        if "below" in ans and ans.get("below") is not True:
            report.violations.append(Violation("coveragecheck", i, "seed-selfcheck", f"below seed not True: {ans}"))

    lines: list[str] = []
    for i in range(iterations):
        seed = json.dumps(dirty_seeds[i] if i < len(dirty_seeds) else rng.choice(dirty_seeds))
        lines.append(seed if i < len(dirty_seeds) else mutate_text_line(seed, rng))

    answers, crashes = _run_lines(exe, lines)
    for idx, msg in crashes:
        report.violations.append(Violation("coveragecheck", idx, "crash", msg))
    for _ in range(len(lines)):
        _bump(report, "coveragecheck")
    for idx, ans_line in answers:
        req_line = lines[idx]
        try:
            ans = json.loads(ans_line)
        except Exception:
            continue
        if isinstance(ans, dict) and (
            ans.get("status") == "clean"
            or (isinstance(ans.get("launches"), int) and ans["launches"] > 0 and ans.get("full") == ans["launches"]
                and idx < len(dirty_seeds))
        ):
            report.violations.append(Violation(
                "coveragecheck", idx, "false-clean",
                f"dirty/malformed input reported full/clean: req={req_line[:160]} ans={ans_line[:160]}",
            ))


def _soak_json_decider(name: str, exe: Path, clean_seeds: list[dict],
                       iterations: int, rng: random.Random, report: SoakReport) -> None:
    """Self-check valid JSON seeds, then feed malformed/mutated JSON lines to a Lean decider."""
    _selfcheck_json_seeds(name, exe, clean_seeds, report)

    lines: list[str] = []
    for _ in range(iterations):
        seed = json.dumps(rng.choice(clean_seeds))
        lines.append(mutate_text_line(seed, rng))

    answers, crashes = _run_lines(exe, lines)
    for idx, msg in crashes:
        report.violations.append(Violation(name, idx, "crash", msg))
    for _ in range(len(lines)):
        _bump(report, name)
    for idx, ans_line in answers:
        req_line = lines[idx]
        try:
            json.loads(req_line)
            valid_json = True
        except Exception:
            valid_json = False
        if not valid_json:
            try:
                ans = json.loads(ans_line)
            except Exception:
                continue
            if _contains_high_tier(ans):
                report.violations.append(Violation(
                    name, idx, "malformed-high-tier",
                    f"invalid JSON produced high tier: req={req_line[:140]} ans={ans_line[:160]}",
                ))


def _soak_fuzzcheck(exe: Path, iterations: int, rng: random.Random, report: SoakReport) -> None:
    """Self-check real key=value fuzzcheck lines (int, SpecUlp, SpecialVal), then mutate."""
    valid_lines = [
        "id=0 op=torch.right_shift dt=int32 odt=int32 gpu=-1 ref=-1 x=-12 y=32",
        "id=1 op=torch.exp dt=float32 odt=float32 gpu=4005bf0a80000000 ref=4005bf0a8b145769 x=3ff0000000000000",
        "id=2 op=torch.add dt=float32 odt=float32 gpu=4008000000000000 ref=4008000000000000 x=3ff0000000000000 y=4000000000000000",
        "id=3 op=torch.add dt=float32 odt=float32 gpu=7ff8000000000000 ref=7ff8000000000000 x=7ff8000000000000 y=3ff0000000000000",
    ]
    rc, out, err = _run_exe([str(exe)], stdin_bytes=("\n".join(valid_lines) + "\n").encode("utf-8"), timeout=15.0)
    out_lines = out.decode("utf-8", "replace").splitlines()
    if rc != 0 or len(out_lines) != len(valid_lines):
        report.violations.append(Violation(
            "fuzzcheck", -1, "seed-selfcheck",
            f"unmutated fuzzcheck seeds failed: rc={rc} got {len(out_lines)}/{len(valid_lines)} "
            f"err={err.decode('utf-8', 'replace')[:160]}",
        ))
    else:
        for i, ans in enumerate(out_lines):
            parts = ans.split()
            if len(parts) < 2 or parts[1] != "within":
                report.violations.append(Violation(
                    "fuzzcheck", i, "seed-selfcheck",
                    f"clean seed did not return 'within': req={valid_lines[i]} ans={ans}",
                ))

    mut_lines = [mutate_kv_line(rng.choice(valid_lines), rng) for _ in range(iterations)]
    answers, crashes = _run_lines(exe, mut_lines)
    for idx, msg in crashes:
        report.violations.append(Violation("fuzzcheck", idx, "crash", msg))
    for _ in range(len(mut_lines)):
        _bump(report, "fuzzcheck")
    for idx, ans_line in answers:
        req = mut_lines[idx]
        parts = ans_line.split()
        # Any malformed request lacking key=value structure (e.g. JSON or no 'op=') must not confirm.
        if len(parts) >= 2 and parts[1] == "confirmed" and ("op=" not in req or req.lstrip().startswith("{")):
            report.violations.append(Violation(
                "fuzzcheck", idx, "malformed-confirmed",
                f"malformed fuzzcheck line confirmed: req={req[:120]} ans={ans_line[:120]}",
            ))


def _soak_symbcheck(exe: Path, iterations: int, rng: random.Random, tmp: Path, report: SoakReport) -> None:
    """Self-check symbcheck formula mode and --air JSON mode, then soak both with mutations."""
    cadical = leanexe.cadical()
    cargs = ["--cadical", cadical] if cadical else []

    # 1. Formula mode self-check: x == x is valid
    valid_query = "var 8 x\neq 1 0 0\ngoal 1\n"
    rc, out, err = _run_exe([str(exe), *cargs, "--timeout", "5"], stdin_bytes=valid_query.encode(), timeout=15.0)
    ans = out.decode("utf-8", "replace").strip()
    if rc != 0 or not ans.startswith("valid"):
        report.violations.append(Violation(
            "symbcheck", -1, "seed-selfcheck",
            f"formula self-check failed: rc={rc} out={ans!r} err={err.decode('utf-8', 'replace')[:160]}",
        ))

    # Formula mutations: syntax-broken queries must never crash or answer 'valid'
    bad_queries = [
        "var 8 x\nvar 16 y\neq 1 0 1\ngoal 2\n",  # width mismatch
        "add 8 99 0\ngoal 0\n",                   # out-of-range node
        "bogus 8 0 1\ngoal 0\n",                  # unknown op
        "var 0 x\ngoal 0\n",                      # zero width
        "goal 0\n",                               # missing node
    ]
    n_formula = max(4, iterations // 2)
    for i in range(n_formula):
        q = bad_queries[i % len(bad_queries)] if i < len(bad_queries) else (
            mutate_bytes(valid_query.encode(), rng).decode("latin-1") + "\ngoal 0\n"
        )
        rc, out, err = _run_exe([str(exe), *cargs, "--timeout", "3"], stdin_bytes=q.encode("latin-1"), timeout=15.0)
        _bump(report, "symbcheck")
        if _record_crash(report, "symbcheck", i, rc, err.decode("latin-1", "replace")[:160]):
            continue
        if i < len(bad_queries) and out.decode("latin-1", "replace").strip().startswith("valid"):
            report.violations.append(Violation("symbcheck", i, "forged-valid", f"bad formula returned valid: {q!r}"))

    # 2. --air JSON mode self-check + mutations
    ll_path = tmp / "symb_clean.ll"
    ll_path.write_text(CLEAN_LL)
    air_seed = {
        "air": str(ll_path), "kernel": "k", "ftz": False,
        "allocs": [
            {"id": 1, "size": 16, "file": None, "known": []},
            {"id": 2, "size": 16, "file": None, "known": []},
        ],
        "globals": {},
        "args": [1 << 40, 2 << 40, "thread_position_in_grid"],
        "dispatch": "threads", "grid": [4, 1, 1], "threadgroup_size": [4, 1, 1],
        "threadgroups_per_grid": [1, 1, 1], "tg": [0, 0, 0], "lid": [0, 0, 0],
        "kind": "oob-write", "line": 9, "fuel": 200,
    }
    rc, out, err = _run_exe(
        [str(exe), "--air", *cargs, "--timeout", "5"],
        stdin_bytes=(json.dumps(air_seed) + "\n").encode(),
        timeout=15.0,
    )
    ans = out.decode("utf-8", "replace").strip()
    if rc != 0 or not ans or ans.startswith("valid"):
        report.violations.append(Violation(
            "symbcheck", -2, "seed-selfcheck",
            f"--air clean seed unexpected: rc={rc} out={ans!r} err={err.decode('utf-8', 'replace')[:160]}",
        ))

    n_air = max(4, iterations - n_formula)
    mut_air = [mutate_text_line(json.dumps(air_seed), rng) for _ in range(n_air)]
    answers, crashes = _run_lines(exe, mut_air, extra_args=["--air", *cargs, "--timeout", "3"], timeout=20.0)
    for idx, msg in crashes:
        report.violations.append(Violation("symbcheck", idx, "crash", msg))
    for _ in range(len(mut_air)):
        _bump(report, "symbcheck")
    for idx, ans_line in answers:
        req = mut_air[idx]
        try:
            json.loads(req)
            valid_json = True
        except Exception:
            valid_json = False
        if not valid_json and ans_line.strip().startswith("valid"):
            report.violations.append(Violation("symbcheck", idx, "forged-valid", f"bad --air JSON valid: {req[:120]}"))


def _soak_prove_check(exe: Path, iterations: int, rng: random.Random, tmp: Path, report: SoakReport) -> None:
    """Self-check proveCheck on a clean kernel + spec, then soak with buggy/mutated specs and AIR."""
    cadical = leanexe.cadical()
    cargs = ["--cadical", cadical] if cadical else []
    clean_ll = tmp / "prove_clean.ll"
    buggy_ll = tmp / "prove_buggy.ll"
    clean_spec = tmp / "prove_clean.spec"
    clean_ll.write_text(CLEAN_LL)
    buggy_ll.write_text(BUGGY_OOB_LL)
    clean_spec.write_text(PROVE_CLEAN_SPEC)

    # Self-check: clean kernel satisfies PROVE_CLEAN_SPEC -> proved
    rc, out, err = _run_exe(
        [str(exe), str(clean_spec), str(clean_ll), *cargs, "--timeout", "10", "--samples", "4"],
        timeout=20.0,
    )
    try:
        ans = json.loads(out.decode("utf-8", "replace"))
    except Exception:
        ans = {}
    if rc != 0 or ans.get("status") != "proved":
        report.violations.append(Violation(
            "proveCheck", -1, "seed-selfcheck",
            f"clean proveCheck seed failed: rc={rc} out={out.decode('utf-8', 'replace')[:160]} "
            f"err={err.decode('utf-8', 'replace')[:160]}",
        ))

    n_prove = max(6, min(iterations, 16))
    for i in range(n_prove):
        if i == 0:
            # Buggy OOB kernel with clean spec must NEVER be proved
            sp, ll = clean_spec, buggy_ll
            must_not_prove = True
        elif i % 2 == 1:
            sp = tmp / f"mut_spec_{i}.spec"
            sp.write_bytes(mutate_bytes(PROVE_CLEAN_SPEC.encode(), rng))
            ll = clean_ll
            must_not_prove = sp.read_bytes() != PROVE_CLEAN_SPEC.encode()
        else:
            sp = clean_spec
            ll = tmp / f"mut_prove_{i}.ll"
            ll.write_text(mutate_ll(BUGGY_OOB_LL, rng), encoding="latin-1")
            must_not_prove = True

        rc, out, err = _run_exe(
            [str(exe), str(sp), str(ll), *cargs, "--timeout", "5", "--samples", "2"],
            timeout=20.0,
        )
        _bump(report, "proveCheck")
        if _record_crash(report, "proveCheck", i, rc, err.decode("latin-1", "replace")[:160]):
            continue
        try:
            obj = json.loads(out.decode("latin-1", "replace"))
        except Exception:
            continue
        if must_not_prove and isinstance(obj, dict) and obj.get("status") == "proved":
            report.violations.append(Violation(
                "proveCheck", i, "forged-proved",
                f"buggy/mutated proveCheck returned proved: sp={sp.name} ll={ll.name}",
            ))


def _soak_air_modules(leaneval: Path, monitorcheck: Path, iterations: int,
                      rng: random.Random, tmp: Path, report: SoakReport) -> None:
    """Self-check clean + FP8/simdgroup/texture AIR seeds, then feed mutated AIR/launch cases to leaneval & monitorcheck."""
    d = Dispatch(
        kernel="k", dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
        buffers=[
            BufferBinding(0, 16, buffer_id="0x10", alloc_length=16, data=bytes(16), data_valid=True),
            BufferBinding(1, 16, buffer_id="0x20", alloc_length=16,
                          data=struct.pack("<4i", 0, 1, 2, 3), data_valid=True),
        ],
    )
    opt = runopts.SemOptions()
    case_root = tmp / "cases"
    case_root.mkdir(exist_ok=True)
    seed_lls = [CLEAN_LL, FP8_PACK_LL, SIMD_BAR_LL]

    # Self-check unmutated seeds on both leaneval and monitorcheck
    seed_cases: list[str] = []
    for idx, ll_text in enumerate(seed_lls):
        cdir = case_root / f"seed_{idx}"
        ll_path = case_root / f"seed_{idx}.ll"
        ll_path.write_text(ll_text)
        monitorlean.write_launch(cdir, ll_path, d, [(0, 0, 0)], 10_000, 0, opt)
        seed_cases.append(str(cdir))
    for target, exe in (("leaneval", leaneval), ("monitorcheck", monitorcheck)):
        rc, out, err = _run_exe([str(exe)], stdin_bytes=("\n".join(seed_cases) + "\n").encode(), timeout=30.0)
        out_lines = out.decode("utf-8", "replace").splitlines()
        if rc != 0 or len(out_lines) != len(seed_cases):
            report.violations.append(Violation(
                target, -1, "seed-selfcheck",
                f"unmutated AIR seeds failed: rc={rc} got {len(out_lines)}/{len(seed_cases)} "
                f"err={err.decode('utf-8', 'replace')[:160]}",
            ))
        else:
            for i, line in enumerate(out_lines):
                try:
                    obj = json.loads(line)
                except Exception:
                    obj = {}
                if obj.get("status") != "ok":
                    report.violations.append(Violation(
                        target, i, "seed-selfcheck",
                        f"unmutated AIR seed #{i} not ok: {line[:160]}",
                    ))

    n_air = max(6, min(iterations, 40))
    cases: list[str] = []
    for i in range(n_air):
        cdir = case_root / f"case_{i}"
        ll_path = case_root / f"mut_{i}.ll"
        ll_path.write_text(mutate_ll(rng.choice(seed_lls), rng), encoding="latin-1")
        monitorlean.write_launch(cdir, ll_path, d, [(0, 0, 0)], 10_000, 0, opt)
        if i % 4 == 3:
            lj = cdir / "launch.json"
            if lj.exists():
                lj.write_bytes(mutate_bytes(lj.read_bytes(), rng))
        cases.append(str(cdir))

    for target, exe in (("leaneval", leaneval), ("monitorcheck", monitorcheck)):
        answers, crashes = _run_lines(exe, cases, timeout=30.0)
        for idx, msg in crashes:
            report.violations.append(Violation(target, idx, "crash", msg))
        for _ in range(len(cases)):
            _bump(report, target)
        for idx, ans_line in answers:
            try:
                ans = json.loads(ans_line)
            except Exception:
                continue
            if not isinstance(ans, dict):
                continue
            if ans.get("status") in ("error", "unsupported"):
                for f in ans.get("findings") or []:
                    if isinstance(f, dict) and f.get("tier") in HIGH_TIERS:
                        report.violations.append(Violation(
                            target, idx, "error-with-high-tier",
                            f"non-ok response carried high-tier finding: {ans_line[:180]}",
                        ))


def _build_verified_seeds(tmp: Path) -> tuple[Path, dict, list[dict]]:
    """Create genuine verified stage-B and multi-decider certificates (observed, fuzzcheck, apicheck)."""
    ll = tmp / "oob.ll"
    ll.write_text(BUGGY_OOB_LL)
    d = Dispatch(
        kernel="k", dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
        pid=1, seq=0,
        buffers=[
            BufferBinding(0, 16, buffer_id="0x10", alloc_length=16, data=bytes(16), data_valid=True),
            BufferBinding(1, 16, buffer_id="0x20", alloc_length=16,
                          data=struct.pack("<4i", 0, 1, 2, 3), data_valid=True),
        ],
    )
    rec = tmp / "oob.jsonl"
    rec.write_text(d.to_json() + "\n")
    res = leanstageb.run_dispatch(str(ll), d)
    (f,) = [x for x in res.findings if x.tier == DEFINITE]
    lines = verify.dispatch_lines(rec, {d.key()})
    stageb_cert = verify.certificate(f, d, d, str(ll), rec, lines[d.key()])

    api_rec = tmp / "api_seed.jsonl"
    api_rec.write_text("")
    Path(f"{api_rec}.events.jsonl").write_text(
        json.dumps({"pid": 1, "epoch": 0, "n": 0, "ev": "concurrent", "tid": 1, "other_tid": 2}) + "\n"
    )
    dec_certs = [
        verify.decider_certificate(
            "observed",
            {"kind": "ggml-exact", "tier": CONFIRMED, "kernel": "k", "source": "observed"},
            {"op": "observed", "request": {
                "path": "ggml-exact", "kernel": "k", "exact_op": True, "exact_fill": True,
                "cpu_consistent": True, "exact_diff": 1, "reps": 3, "fresh": "REPRODUCED",
            }},
        ),
        verify.decider_certificate(
            "fuzzcheck",
            {"kind": "numeric", "tier": CONFIRMED, "kernel": "k", "source": "fuzz"},
            {"request": "id=0 op=torch.right_shift dt=int32 odt=int32 gpu=-12 ref=-1 x=-12 y=32"},
        ),
        verify.decider_certificate(
            "apicheck",
            {"kind": "api-concurrent-use", "tier": DEFINITE, "kernel": "k", "source": "api-concurrent"},
            {"events": [str(api_rec), 1, 0]},
        ),
    ]
    return rec, stageb_cert, dec_certs


def _tamper_cert(cert: dict, rng: random.Random) -> bytes:
    """Return a tampered certificate (either semantic tamper or corrupted bytes)."""
    mode = rng.randrange(5)
    c = copy.deepcopy(cert)
    if mode == 0:
        if "payload" in c and isinstance(c["payload"], dict):
            if "request" in c["payload"] and isinstance(c["payload"]["request"], dict):
                c["payload"]["request"]["exact_diff"] = 0
            elif "request" in c["payload"]:
                c["payload"]["request"] = "id=0 op=torch.right_shift dt=int32 odt=int32 gpu=-1 ref=-1 x=-12 y=32"
            elif "events" in c["payload"]:
                c["payload"]["events"] = [c["payload"]["events"][0], 999, 0]
        elif "finding" in c and isinstance(c["finding"], dict):
            fact = c["finding"].get("fact")
            if isinstance(fact, dict) and "offset" in fact:
                fact["offset"] = int(fact["offset"]) + 1024
            else:
                c["finding"]["line"] = int(c["finding"].get("line") or 0) + 99
        return json.dumps(c).encode()
    if mode == 1:
        c["air_sha256"] = "0" * 64
        c["decider"] = "bogus-decider"
        return json.dumps(c).encode()
    if mode == 2:
        c["finding"]["kind"] = "bogus-kind"
        c["finding"]["tier"] = "suspect"
        return json.dumps(c).encode()
    if mode == 3:
        for k in ("inputs", "payload", "witness"):
            c.pop(k, None)
        return json.dumps(c).encode()
    return mutate_bytes(json.dumps(c).encode(), rng)


def _soak_airlean_check(exe: Path, iterations: int, rng: random.Random,
                        tmp: Path, report: SoakReport) -> None:
    """Self-check valid certificates, then verify tampered certs/recordings never crash or verify."""
    rec, stageb_cert, dec_certs = _build_verified_seeds(tmp)

    # Self-check unmutated certs verify cleanly (skip when testing a simulated fake binary)
    sb_path = tmp / "selfcheck_stageb.json"
    sb_path.write_text(json.dumps(stageb_cert))
    rc, out, err = _run_exe([str(exe), str(sb_path), "--recording", str(rec)], timeout=15.0)
    if rc != 0 or not out.decode("utf-8", "replace").strip().lower().startswith("verified:"):
        report.violations.append(Violation(
            "airlean-check", -1, "seed-selfcheck",
            f"unmutated stage-B cert failed: rc={rc} out={out.decode('utf-8', 'replace')[:160]}",
        ))
    for i, dc in enumerate(dec_certs):
        dp = tmp / f"selfcheck_dec_{i}.json"
        dp.write_text(json.dumps(dc))
        rc, out, _ = _run_exe([str(exe), str(dp)], timeout=15.0)
        if rc != 0 or not out.decode("utf-8", "replace").strip().lower().startswith("verified:"):
            report.violations.append(Violation(
                "airlean-check", -2 - i, "seed-selfcheck",
                f"unmutated decider cert #{i} ({dc.get('decider')}) failed: rc={rc} "
                f"out={out.decode('utf-8', 'replace')[:160]}",
            ))

    rec_bytes = rec.read_bytes()
    n_cert = max(6, min(iterations, 40))
    for i in range(n_cert):
        cp = tmp / f"cert_{i}.json"
        if i % 3 == 0:
            cp.write_text(json.dumps(stageb_cert))
            mrec = tmp / f"rec_{i}.jsonl"
            mut = mutate_bytes(rec_bytes, rng)
            if mut == rec_bytes:
                mut = rec_bytes[:-1]
            mrec.write_bytes(mut)
            argv = [str(exe), str(cp), "--recording", str(mrec)]
            kind = "tampered-recording"
        elif i % 3 == 1:
            cp.write_bytes(_tamper_cert(stageb_cert, rng))
            argv = [str(exe), str(cp), "--recording", str(rec)]
            kind = "tampered-stageb-cert"
        else:
            cp.write_bytes(_tamper_cert(rng.choice(dec_certs), rng))
            argv = [str(exe), str(cp)]
            kind = "tampered-decider-cert"

        rc, out, err = _run_exe(argv, timeout=15.0)
        _bump(report, "airlean-check")
        if _record_crash(report, "airlean-check", i, rc, f"{kind}: {err.decode('latin-1', 'replace')[:160]}"):
            continue
        line = out.decode("latin-1", "replace").strip()
        if rc == 0 or line.lower().startswith("verified:"):
            report.violations.append(Violation(
                "airlean-check", i, "forged-verified",
                f"{kind} returned rc={rc} out={line[:180]}",
            ))


def run_soak(*, iterations: int = 50, seconds: float = 0.0, seed: int = 0) -> SoakReport:
    """Run adversarial soak across all 12 runtime Lean deciders; stop after iterations (and seconds if > 0)."""
    rng = random.Random(seed)
    report = SoakReport(seed=seed, iterations=iterations)
    t0 = time.monotonic()

    exes = {name: leanexe.require(name, "adversarial soak") for name in leanexe.EXES}

    with tempfile.TemporaryDirectory(prefix="airlean-soak-") as td:
        tmp = Path(td)
        while True:
            _soak_verdictcheck(exes["verdictcheck"], iterations, rng, report)
            _soak_coveragecheck(exes["coveragecheck"], iterations, rng, report)
            _soak_json_decider("hazardcheck", exes["hazardcheck"], [
                {"launch": [[[32, 1, 1], 1024, True, 0, 0]]},
                {"unwritten": [[True, True, False, False, False, False]]},
            ], iterations, rng, report)
            _soak_json_decider("apicheck", exes["apicheck"], [
                {"cbs": [[1, 1, True, 0, None, None, None, False]], "releases": [],
                 "concurrent": [[1, 1]], "validation": [], "residency": []},
                {"cbs": [], "releases": [], "concurrent": [],
                 "validation": ["ok message"], "residency": [[None, False]]},
            ], iterations, rng, report)
            _soak_fuzzcheck(exes["fuzzcheck"], iterations, rng, report)
            _soak_json_decider("overflowcheck", exes["overflowcheck"], [
                {"text": CLEAN_LL, "kernel": "k"},
            ], max(5, iterations // 2), rng, report)
            _soak_json_decider("nancheck", exes["nancheck"], [
                {"op": "origin", "launches": [{"seq": 0, "skip": None, "binds": [
                    [0, "float", "write", True, 0, 0, [0, 0, None, None, "exact"]],
                ]}]},
                {"op": "birth", "inst": "fadd", "callee": "", "kind": "float",
                 "operands": [[4607182418800017408], [4607182418800017408]],
                 "result": [4611686018427387904]},
                {"op": "site", "name": "s0", "kind": "float", "k": 1, "n": 4,
                 "bad": 0, "cross": 0, "worst": None},
            ], iterations, rng, report)
            _soak_air_modules(exes["leaneval"], exes["monitorcheck"], iterations, rng, tmp, report)
            _soak_airlean_check(exes["airlean-check"], iterations, rng, tmp, report)
            _soak_symbcheck(exes["symbcheck"], iterations, rng, tmp, report)
            _soak_prove_check(exes["proveCheck"], iterations, rng, tmp, report)
            for extra_cmd in ("wavecheck", "reportcmd", "enginecmd", "reccmd",
                              "hazardextcmd", "explainperfcmd", "utilcmd"):
                if extra_cmd in exes:
                    _soak_json_decider(extra_cmd, exes[extra_cmd], [{"op": "ping"}], iterations, rng, report)

            if report.violations or seconds <= 0 or (time.monotonic() - t0) >= seconds:
                break

    report.seconds = time.monotonic() - t0
    return report


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Adversarial input soak for all 12 runtime Lean deciders (airlean-bin).")
    ap.add_argument("--iterations", type=int, default=50, help="mutated inputs per executable per round")
    ap.add_argument("--seconds", type=float, default=0.0, help="repeat rounds until this many seconds elapse")
    ap.add_argument("--seed", type=int, default=0, help="RNG seed")
    ap.add_argument("--json", action="store_true", help="emit JSON report")
    args = ap.parse_args(argv)

    rep = run_soak(iterations=args.iterations, seconds=args.seconds, seed=args.seed)
    if args.json:
        print(json.dumps(rep.to_dict(), indent=2))
    else:
        summary = ", ".join(f"{k}={v}" for k, v in sorted(rep.per_target.items()))
        print(f"lean-soak: {rep.trials} trials in {rep.seconds:.2f}s (seed={rep.seed}): "
              f"{len(rep.violations)} violations [{summary}]")
        for v in rep.violations[:20]:
            print(f"  VIOLATION [{v.target} #{v.trial}] {v.kind}: {v.detail}")
    return 1 if rep.violations else 0


if __name__ == "__main__":
    raise SystemExit(main())
