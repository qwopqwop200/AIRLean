"""`--secret-buf` constant-time witness searcher validated by Lean ``ConstTimeCheck``.

Enforces zero false positives by design:

* Static secret-taint leads (without a concrete 2-run relational witness) are strictly ``SUSPECT``
  (theorem ``AIRLean.Taint.ConstTimeCheck.taintOnly_never_definite``).
* ``DEFINITE`` ``ct-branch-leak`` and ``ct-addr-leak`` findings are emitted ONLY when Lean's
  ``AIRLean.Taint.ConstTimeCheck`` verifies a concrete 2-run relational pair ``(s1, s2)`` agreeing
  on all public inputs (``TaintNI.LowEq``) and differing only on ``--secret-buf`` allocations that
  diverges on a branch outcome or memory address.
* ``ct-select-regression`` catches post-compiler AIR regressions where a branchless source
  ``select`` on secret data was lowered into a secret-dependent conditional branch, backed by a
  verified 2-run branch-leak witness.

Python searches for 2-run witness pairs; Lean decides the verdict.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections.abc import Callable, Mapping, Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from airlean.dispatch import DEFINITE, SUSPECT
from airlean.errors import ToolError
from airlean.paths import REPO

EXIT_CLEAN = 0
EXIT_LEAK_DEFINITE = 1
EXIT_SUSPECT = 3

_KIND_TO_LEAN = {
    "ct-branch-leak": "CtKind.ctBranchLeak",
    "ct-addr-leak": "CtKind.ctAddrLeak",
    "ct-select-regression": "CtKind.ctSelectRegression",
}

_SOURCE_SELECT_RE = re.compile(r"\bselect\s*\(")
_AIR_CONDBR_RE = re.compile(r"\bbr\s+i1\b")


@dataclass(frozen=True)
class SecretTaintLead:
    kernel: str
    kind: str  # "ct-branch-leak" | "ct-addr-leak" | "ct-select-regression"
    line: int = 0
    tainted_reg: int = 0


@dataclass(frozen=True)
class RunTrace:
    regs: tuple[tuple[int, int], ...] = ()
    mem: tuple[tuple[int, int, int], ...] = ()
    branch_trace: tuple[tuple[int, bool], ...] = ()
    addr_trace: tuple[tuple[int, int, int], ...] = ()


@dataclass(frozen=True)
class TwoRunPair:
    kernel: str
    secret_bufs: tuple[int, ...]
    run1: RunTrace
    run2: RunTrace


@dataclass(frozen=True)
class SelectRegressionCandidate:
    source_has_select: bool
    air_has_condbr_on_secret: bool
    pc: int
    pair: TwoRunPair


@dataclass
class CtFinding:
    kernel: str
    kind: str
    tier: str  # "suspect" | "definite"
    lean_verified: bool
    details: dict[str, Any] = field(default_factory=dict)


def search_two_run_witness(
    kernel: str,
    secret_bufs: Sequence[int],
    public_regs: Mapping[int, int],
    public_mem: Mapping[tuple[int, int], int],
    secret_mem_a: Mapping[tuple[int, int], int],
    secret_mem_b: Mapping[tuple[int, int], int],
    runner: Callable[[dict[int, int], dict[tuple[int, int], int]], tuple[list[tuple[int, bool]], list[tuple[int, int, int]]]],
) -> TwoRunPair:
    """Build a public-agreeing 2-run input pair differing ONLY on ``secret_bufs`` and execute ``runner``.

    Any entry in ``secret_mem_a`` / ``secret_mem_b`` whose allocation is NOT in ``secret_bufs`` is
    rejected so the constructed pair is guaranteed to differ only on declared secret buffers.
    """
    sec_set = set(secret_bufs)
    for alloc, _ in secret_mem_a:
        if alloc not in sec_set:
            raise ValueError(f"secret_mem_a writes non-secret allocation {alloc} (secret_bufs={sorted(sec_set)})")
    for alloc, _ in secret_mem_b:
        if alloc not in sec_set:
            raise ValueError(f"secret_mem_b writes non-secret allocation {alloc} (secret_bufs={sorted(sec_set)})")

    regs = dict(sorted(public_regs.items()))
    mem_a = dict(public_mem)
    mem_a.update(secret_mem_a)
    mem_b = dict(public_mem)
    mem_b.update(secret_mem_b)

    br1, ad1 = runner(dict(regs), dict(mem_a))
    br2, ad2 = runner(dict(regs), dict(mem_b))

    ordered_regs = tuple(sorted(regs.items()))
    ordered_mem_a = tuple((b, o, v) for (b, o), v in sorted(mem_a.items()))
    ordered_mem_b = tuple((b, o, v) for (b, o), v in sorted(mem_b.items()))
    return TwoRunPair(
        kernel=kernel,
        secret_bufs=tuple(secret_bufs),
        run1=RunTrace(regs=ordered_regs, mem=ordered_mem_a, branch_trace=tuple(br1), addr_trace=tuple(ad1)),
        run2=RunTrace(regs=ordered_regs, mem=ordered_mem_b, branch_trace=tuple(br2), addr_trace=tuple(ad2)),
    )


def detect_select_regression_pattern(source_text: str, air_text: str) -> tuple[bool, bool]:
    """Check whether source uses branchless ``select(...)`` while compiled AIR contains ``br i1``."""
    return bool(_SOURCE_SELECT_RE.search(source_text)), bool(_AIR_CONDBR_RE.search(air_text))


def _lean_bool(b: bool) -> str:
    return "true" if b else "false"


def _lean_str(s: str) -> str:
    return json.dumps(s)


def _lean_int(v: int) -> str:
    return f"({v} : Int)"


def _lean_regs(rs: Sequence[tuple[int, int]]) -> str:
    return "[" + ", ".join(f"({r}, {_lean_int(v)})" for r, v in rs) + "]"


def _lean_mem(ms: Sequence[tuple[int, int, int]]) -> str:
    return "[" + ", ".join(f"({b}, {_lean_int(o)}, {_lean_int(v)})" for b, o, v in ms) + "]"


def _lean_branch_trace(bt: Sequence[tuple[int, bool]]) -> str:
    return "[" + ", ".join(f"({pc}, {_lean_bool(t)})" for pc, t in bt) + "]"


def _lean_addr_trace(at: Sequence[tuple[int, int, int]]) -> str:
    return "[" + ", ".join(f"({pc}, {al}, {_lean_int(off)})" for pc, al, off in at) + "]"


def _lean_pair(pair: TwoRunPair) -> str:
    sbufs = ", ".join(str(b) for b in pair.secret_bufs)
    return (
        "{\n"
        f"  kernel := {_lean_str(pair.kernel)},\n"
        f"  secretBufs := [{sbufs}],\n"
        f"  regs1 := {_lean_regs(pair.run1.regs)},\n"
        f"  regs2 := {_lean_regs(pair.run2.regs)},\n"
        f"  mem1 := {_lean_mem(pair.run1.mem)},\n"
        f"  mem2 := {_lean_mem(pair.run2.mem)},\n"
        f"  obs1 := {{ branchTrace := {_lean_branch_trace(pair.run1.branch_trace)}, "
        f"addrTrace := {_lean_addr_trace(pair.run1.addr_trace)} }},\n"
        f"  obs2 := {{ branchTrace := {_lean_branch_trace(pair.run2.branch_trace)}, "
        f"addrTrace := {_lean_addr_trace(pair.run2.addr_trace)} }}\n"
        "}"
    )


def build_lean_ct_script(
    *,
    pair: TwoRunPair | None = None,
    static_lead: SecretTaintLead | None = None,
    select_reg: SelectRegressionCandidate | None = None,
) -> str:
    """Emit a Lean 4 script evaluated by ``AIRLean.Taint.ConstTimeCheck``."""
    lines = [
        "import AIRLean.Taint.ConstTimeCheck",
        "open AIRLean.Taint.ConstTimeCheck",
        "open Lean (Json)",
        "",
    ]
    if static_lead is not None:
        kind_expr = _KIND_TO_LEAN[static_lead.kind]
        lines += [
            f"def leadOpt : Option CtStaticLead := some {{ kernel := {_lean_str(static_lead.kernel)}, "
            f"line := {static_lead.line}, kind := {kind_expr}, taintedReg := {static_lead.tainted_reg} }}",
        ]
    else:
        lines.append("def leadOpt : Option CtStaticLead := none")

    if pair is not None:
        lines += [
            f"def witVal : CtTwoRunWitness := {_lean_pair(pair)}",
            "def witOpt : Option CtTwoRunWitness := some witVal",
        ]
    else:
        lines.append("def witOpt : Option CtTwoRunWitness := none")

    if select_reg is not None:
        lines += [
            f"def selWit : SelectRegressionWitness := {{\n"
            f"  sourceHasSelect := {_lean_bool(select_reg.source_has_select)},\n"
            f"  airHasCondBrOnSecret := {_lean_bool(select_reg.air_has_condbr_on_secret)},\n"
            f"  pc := {select_reg.pc},\n"
            f"  twoRun := {_lean_pair(select_reg.pair)}\n"
            "}",
            "def selRegOk : Bool := checkSelectRegressionB selWit",
        ]
    else:
        lines.append("def selRegOk : Bool := false")

    lines += [
        "def clsJson : Json :=",
        "  match classifyCtFinding leadOpt witOpt with",
        "  | none => Json.null",
        '  | some (tier, kind) => Json.mkObj [("tier", Json.str tier.toString), ("kind", Json.str kind.toString)]',
        "def witJson : Json := match witOpt with | none => Json.null | some w => w.toJson",
        "#eval IO.println (Json.mkObj [",
        '  ("classified", clsJson),',
        '  ("witness", witJson),',
        '  ("select_regression", Json.bool selRegOk)',
        "]).compress",
    ]
    return "\n".join(lines) + "\n"


def verify_const_time(
    *,
    pair: TwoRunPair | None = None,
    static_lead: SecretTaintLead | None = None,
    select_reg: SelectRegressionCandidate | None = None,
    lean_dir: Path | None = None,
    timeout_s: float = 60.0,
) -> list[CtFinding]:
    """Validate constant-time candidates/witnesses via Lean 4 ``ConstTimeCheck``.

    Zero-FP guarantee: static leads without a Lean-verified 2-run witness ALWAYS return ``SUSPECT``.
    """
    script = build_lean_ct_script(pair=pair, static_lead=static_lead, select_reg=select_reg)
    cwd = lean_dir or (REPO / "lean")
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            input=script,
            text=True,
            capture_output=True,
            cwd=str(cwd),
            timeout=timeout_s,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ToolError(f"Lean ConstTimeCheck failed to execute: {exc}") from exc
    if proc.returncode != 0:
        raise ToolError(
            f"Lean ConstTimeCheck exited {proc.returncode}: {proc.stderr.strip() or proc.stdout.strip()}"
        )
    payload: dict[str, Any] | None = None
    for line in reversed(proc.stdout.splitlines()):
        text = line.strip()
        if text.startswith("{") and text.endswith("}"):
            payload = json.loads(text)
            break
    if payload is None:
        raise ToolError(f"Lean ConstTimeCheck produced no JSON payload: {proc.stdout!r}")

    kernel = (
        (pair.kernel if pair is not None else None)
        or (static_lead.kernel if static_lead is not None else None)
        or (select_reg.pair.kernel if select_reg is not None else "")
    )
    findings: list[CtFinding] = []
    cls = payload.get("classified")
    if isinstance(cls, dict):
        tier = DEFINITE if cls["tier"] == "definite" else SUSPECT
        findings.append(
            CtFinding(
                kernel=kernel,
                kind=cls["kind"],
                tier=tier,
                lean_verified=True,
                details={"lean": payload},
            )
        )
    if payload.get("select_regression") is True and select_reg is not None:
        findings.append(
            CtFinding(
                kernel=select_reg.pair.kernel,
                kind="ct-select-regression",
                tier=DEFINITE,
                lean_verified=True,
                details={"pc": select_reg.pc, "lean": payload},
            )
        )
    return findings


def _trace_from_json(obj: dict[str, Any]) -> RunTrace:
    return RunTrace(
        regs=tuple((int(r), int(v)) for r, v in obj.get("regs", ())),
        mem=tuple((int(b), int(o), int(v)) for b, o, v in obj.get("mem", ())),
        branch_trace=tuple((int(pc), bool(t)) for pc, t in obj.get("branch_trace", ())),
        addr_trace=tuple((int(pc), int(a), int(o)) for pc, a, o in obj.get("addr_trace", ())),
    )


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="airlean const-time", description="Constant-time 2-run witness checker")
    p.add_argument("witness_json", type=Path, help="Path to JSON constant-time witness/lead specification")
    p.add_argument("--secret-buf", action="append", type=int, default=[], help="Secret buffer index (repeatable)")
    p.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output")
    return p


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(list(argv) if argv is not None else None)
    data = json.loads(args.witness_json.read_text(encoding="utf-8"))
    secret_bufs = tuple(args.secret_buf) if args.secret_buf else tuple(int(x) for x in data.get("secret_bufs", ()))
    lead = (
        SecretTaintLead(**data["static_lead"])
        if data.get("static_lead") is not None
        else None
    )
    pair = (
        TwoRunPair(
            kernel=data["kernel"],
            secret_bufs=secret_bufs,
            run1=_trace_from_json(data["run1"]),
            run2=_trace_from_json(data["run2"]),
        )
        if data.get("run1") is not None and data.get("run2") is not None
        else None
    )
    findings = verify_const_time(pair=pair, static_lead=lead)
    if args.as_json:
        print(json.dumps([asdict(f) for f in findings], indent=2))
    else:
        if not findings:
            print(f"{data.get('kernel', 'kernel')}: clean")
        for f in findings:
            print(f"{f.kernel}: {f.tier.upper()} {f.kind}")
    if any(f.tier == DEFINITE for f in findings):
        return EXIT_LEAK_DEFINITE
    if findings:
        return EXIT_SUSPECT
    return EXIT_CLEAN


if __name__ == "__main__":
    sys.exit(main())
