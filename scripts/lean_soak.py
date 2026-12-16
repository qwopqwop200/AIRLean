#!/usr/bin/env python3
"""Adversarial input soak for Lean executables (E9).

    .venv/bin/python scripts/lean_soak.py [--iterations N] [--seconds S] [--seed K] [--json]

Feeds deterministically mutated recordings, AIR modules, certificates, and JSON requests to the
compiled Lean executables and asserts two invariants on every trial:

1. No crash: no executable dies from a signal (exit code < 0) or hangs past its timeout.
2. No forged verdict:
   - `airlean-check` never returns `verified` on a tampered certificate or tampered recording.
   - `verdictcheck` never approves (`violation is None`) a DEFINITE/CONFIRMED finding with
     stripped evidence, nor produces a DEFINITE/CONFIRMED verdict from malformed JSON.
   - `coveragecheck` never reports `clean` when failures, crashes, or dropped dispatches are
     present, nor from malformed JSON.
   - `hazardcheck`, `apicheck`, `fuzzcheck`, `overflowcheck`, `nancheck`, `leaneval`, and
     `monitorcheck` never crash on malformed or mutated requests and never forge a new
     CONFIRMED/DEFINITE verdict from syntax-broken JSON or broken AIR.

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

from airlean import leanexe, leanstageb, monitorlean, runopts, verify  # noqa: E402
from airlean.dispatch import CONFIRMED, DEFINITE, BufferBinding, Dispatch  # noqa: E402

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
    # random printable/non-printable replacement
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


def mutate_ll(text: str, rng: random.Random) -> str:
    """Mutate an AIR LLVM IR module so syntax/types/metadata are stressed."""
    lines = text.splitlines()
    op = rng.randrange(6)
    if op == 0 and lines:  # truncate lines
        return "\n".join(lines[: rng.randrange(0, len(lines))]) + "\n"
    if op == 1 and lines:  # corrupt a random line
        i = rng.randrange(len(lines))
        lines[i] = rng.choice([
            "  %bad = bogusop i999999 %gid, 1",
            "  store i32 1, i32 addrspace(99)* %missing, align 0",
            "  %x = call i32 @air.unknown.intrinsic.i32(i32 %gid, i32 %gid, i32 %gid)",
            "  ret i64 0",
            lines[i][: max(1, len(lines[i]) // 2)],
            "!999 = !{!999}",
        ])
        return "\n".join(lines) + "\n"
    if op == 2 and lines:  # drop metadata or entry label
        return "\n".join(ln for ln in lines if not ln.startswith("!")) + "\n"
    if op == 3:  # byte mutation
        return mutate_bytes(text.encode(), rng).decode("latin-1")
    if op == 4 and lines:  # duplicate a block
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


def _run_lines(exe: Path, lines: list[str], *, max_restarts: int = 25,
               timeout: float = 15.0) -> tuple[list[tuple[int, str]], list[tuple[int, str]]]:
    """Send `lines` to a line-oriented executable, restarting after clean non-zero exits on
    malformed lines. Returns ([(idx, stdout_line), ...], [(idx, crash_or_timeout_msg), ...])."""
    answers: list[tuple[int, str]] = []
    crashes: list[tuple[int, str]] = []
    pos = 0
    restarts = 0
    while pos < len(lines) and restarts <= max_restarts:
        batch = lines[pos:]
        rc, out, err = _run_exe([str(exe)], stdin_bytes=("\n".join(batch) + "\n").encode("latin-1"), timeout=timeout)
        if rc is None:
            crashes.append((pos, f"timeout: {err.decode('latin-1', 'replace')[:160]}"))
            break
        if rc < 0:
            crashes.append((pos, f"signal {-rc}: {err.decode('latin-1', 'replace')[:160]}"))
            break
        out_lines = out.decode("latin-1", "replace").splitlines()
        for offset, ans_line in enumerate(out_lines):
            if pos + offset < len(lines):
                answers.append((pos + offset, ans_line))
        if rc == 0 and len(out_lines) >= len(batch):
            break
        # Non-zero exit on malformed line at pos + len(out_lines): advance past the rejected line.
        pos += len(out_lines) + 1
        restarts += 1
    return answers, crashes


def _bump(report: SoakReport, target: str) -> None:
    report.trials += 1
    report.per_target[target] = report.per_target.get(target, 0) + 1


# --------------------------------------------------------------------------- per-executable soak checks

def _soak_verdictcheck(exe: Path, iterations: int, rng: random.Random, report: SoakReport) -> None:
    """Feed malformed requests and stripped forged findings to verdictcheck."""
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
        seed = json.dumps(rng.choice([
            {"op": "launch", "kind": "threadgroups", "grid": [4, 1, 1], "tpt": [32, 1, 1], "kernel": "k"},
            {"op": "mismatch", "path": "exact", "kind": "half", "caps": [], "full": True, "mis": False, "elements": []},
            {"op": "observed", "kind": "gpu-validation", "inputs_exact": False, "raw": []},
        ]))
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
    """Mutated/error-bearing coverage payloads must never crash or report status == 'clean'."""
    dirty_seeds = [
        {"op": "summary", "crashed": True, "dispatches": 1, "stage_b_exact": 1, "findings": []},
        {"op": "summary", "dropped": 1, "dispatches": 1, "stage_b_exact": 1, "findings": []},
        {"op": "summary", "failures": ["stage-b error"], "dispatches": 1, "stage_b_exact": 1, "findings": []},
        {"op": "summary", "dispatches": 0, "stage_b_exact": 0, "findings": []},
    ]
    lines: list[str] = []
    for i in range(iterations):
        seed = json.dumps(rng.choice(dirty_seeds))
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
        if isinstance(ans, dict) and ans.get("status") == "clean":
            report.violations.append(Violation(
                "coveragecheck", idx, "false-clean",
                f"dirty/malformed input reported clean: req={req_line[:160]} ans={ans_line[:160]}",
            ))


def _soak_json_decider(name: str, exe: Path, clean_seeds: list[dict],
                       iterations: int, rng: random.Random, report: SoakReport) -> None:
    """Feed malformed/mutated JSON lines to a line-oriented Lean decider."""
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


def _soak_air_modules(leaneval: Path, monitorcheck: Path, iterations: int,
                      rng: random.Random, tmp: Path, report: SoakReport) -> None:
    """Feed mutated AIR .ll files and mutated launch cases to leaneval and monitorcheck."""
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
    n_air = max(6, min(iterations, 40))

    cases: list[str] = []
    for i in range(n_air):
        cdir = case_root / f"case_{i}"
        ll_path = case_root / f"mut_{i}.ll"
        ll_path.write_text(mutate_ll(CLEAN_LL, rng), encoding="latin-1")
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


def _build_verified_seed(tmp: Path) -> tuple[Path, Path, dict, dict]:
    """Create a genuine verified stage-B certificate + recording and a verified decider cert."""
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
    cert = verify.certificate(f, d, d, str(ll), rec, lines[d.key()])
    dec_cert = verify.decider_certificate(
        "observed",
        {"kind": "launch-limit", "tier": DEFINITE, "kernel": "k", "source": "launch", "rule": "grid-axis-wrap"},
        {"op": "launch", "kind": "threadgroups", "grid": [(1 << 26) + 3, 1, 1],
         "tpt": [64, 1, 1], "kernel": "k"},
    )
    return rec, ll, cert, dec_cert


def _tamper_cert(cert: dict, rng: random.Random) -> bytes:
    """Return a tampered certificate (either semantic tamper or corrupted bytes)."""
    mode = rng.randrange(5)
    c = copy.deepcopy(cert)
    if mode == 0:  # tamper finding fact / payload
        if "payload" in c and isinstance(c["payload"], dict):
            c["payload"]["grid"] = [4, 1, 1]
        elif "finding" in c and isinstance(c["finding"], dict):
            fact = c["finding"].get("fact")
            if isinstance(fact, dict) and "offset" in fact:
                fact["offset"] = int(fact["offset"]) + 1024
            else:
                c["finding"]["line"] = int(c["finding"].get("line") or 0) + 99
        return json.dumps(c).encode()
    if mode == 1:  # tamper air_sha256
        c["air_sha256"] = "0" * 64
        return json.dumps(c).encode()
    if mode == 2:  # tamper finding kind
        c["finding"]["kind"] = "bogus-kind"
        return json.dumps(c).encode()
    if mode == 3:  # strip schema / decider / inputs
        for k in ("inputs", "payload", "witness"):
            c.pop(k, None)
        return json.dumps(c).encode()
    # raw byte corruption
    return mutate_bytes(json.dumps(c).encode(), rng)


def _soak_airlean_check(exe: Path, iterations: int, rng: random.Random,
                        tmp: Path, report: SoakReport) -> None:
    """Tampered certificates and mutated recordings must never crash or return verified."""
    rec, _ll, stageb_cert, dec_cert = _build_verified_seed(tmp)
    rec_bytes = rec.read_bytes()
    n_cert = max(6, min(iterations, 40))

    for i in range(n_cert):
        cp = tmp / f"cert_{i}.json"
        if i % 3 == 0:
            # Valid stage-B cert paired with mutated recording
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
            cp.write_bytes(_tamper_cert(dec_cert, rng))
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
    """Run adversarial soak across Lean executables; stop after iterations (and seconds if > 0)."""
    rng = random.Random(seed)
    report = SoakReport(seed=seed, iterations=iterations)
    t0 = time.monotonic()

    exes = {
        name: leanexe.require(name, "adversarial soak")
        for name in (
            "verdictcheck", "coveragecheck", "hazardcheck", "apicheck",
            "fuzzcheck", "overflowcheck", "nancheck", "leaneval",
            "monitorcheck", "airlean-check",
        )
    }

    with tempfile.TemporaryDirectory(prefix="airlean-soak-") as td:
        tmp = Path(td)
        rounds = 0
        while True:
            rounds += 1
            _soak_verdictcheck(exes["verdictcheck"], iterations, rng, report)
            _soak_coveragecheck(exes["coveragecheck"], iterations, rng, report)
            _soak_json_decider("hazardcheck", exes["hazardcheck"], [
                {"launch": [[[32, 1, 1], 1024, True, 0, 0]]},
                {"unwritten": [[True, True, False, False, False, False]]},
            ], iterations, rng, report)
            _soak_json_decider("apicheck", exes["apicheck"], [
                {"op": "lifetime", "events": []},
                {"op": "concurrent", "events": []},
                {"op": "validation", "messages": []},
            ], iterations, rng, report)
            _soak_json_decider("fuzzcheck", exes["fuzzcheck"], [
                {"op": "torch.add", "dt": "float32", "gpu": [1.0], "cpu": [1.0]},
            ], iterations, rng, report)
            _soak_json_decider("overflowcheck", exes["overflowcheck"], [
                {"text": CLEAN_LL, "kernel": "k"},
            ], max(5, iterations // 2), rng, report)
            _soak_json_decider("nancheck", exes["nancheck"], [
                {"op": "origin", "findings": []},
            ], iterations, rng, report)
            _soak_air_modules(exes["leaneval"], exes["monitorcheck"], iterations, rng, tmp, report)
            _soak_airlean_check(exes["airlean-check"], iterations, rng, tmp, report)

            if report.violations or seconds <= 0 or (time.monotonic() - t0) >= seconds:
                break

    report.seconds = time.monotonic() - t0
    return report


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Adversarial input soak for Lean executables (E9).")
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
