"""`--secret-buf` constant-time witness checker backed by `wavecheck const_time`."""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections.abc import Callable, Mapping, Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from airlean.dispatch import DEFINITE, SUSPECT
from airlean.lean import wavecheck

EXIT_CLEAN, EXIT_LEAK_DEFINITE, EXIT_SUSPECT = 0, 1, 3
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
    tier: str
    lean_verified: bool
    details: dict[str, Any] = field(default_factory=dict)


def search_two_run_witness(
    kernel: str, secret_bufs: Sequence[int], public_regs: Mapping[int, int],
    public_mem: Mapping[tuple[int, int], int], secret_mem_a: Mapping[tuple[int, int], int],
    secret_mem_b: Mapping[tuple[int, int], int],
    runner: Callable[[dict[int, int], dict[tuple[int, int], int]],
                     tuple[list[tuple[int, bool]], list[tuple[int, int, int]]]],
) -> TwoRunPair:
    sec_set = set(secret_bufs)
    for label, sm in (("secret_mem_a", secret_mem_a), ("secret_mem_b", secret_mem_b)):
        for alloc, _ in sm:
            if alloc not in sec_set:
                raise ValueError(f"{label} writes non-secret allocation {alloc} (secret_bufs={sorted(sec_set)})")
    regs = dict(sorted(public_regs.items()))
    mem_a, mem_b = {**public_mem, **secret_mem_a}, {**public_mem, **secret_mem_b}
    br1, ad1 = runner(dict(regs), dict(mem_a))
    br2, ad2 = runner(dict(regs), dict(mem_b))
    return TwoRunPair(
        kernel=kernel, secret_bufs=tuple(secret_bufs),
        run1=RunTrace(tuple(regs.items()), tuple((b, o, v) for (b, o), v in sorted(mem_a.items())),
                      tuple(br1), tuple(ad1)),
        run2=RunTrace(tuple(regs.items()), tuple((b, o, v) for (b, o), v in sorted(mem_b.items())),
                      tuple(br2), tuple(ad2)),
    )


def detect_select_regression_pattern(source_text: str, air_text: str) -> tuple[bool, bool]:
    return bool(_SOURCE_SELECT_RE.search(source_text)), bool(_AIR_CONDBR_RE.search(air_text))


def _pair_to_rpc(p: TwoRunPair) -> dict[str, Any]:
    return {
        "kernel": p.kernel, "secret_bufs": list(p.secret_bufs),
        "regs1": [list(x) for x in p.run1.regs], "regs2": [list(x) for x in p.run2.regs],
        "mem1": [list(x) for x in p.run1.mem], "mem2": [list(x) for x in p.run2.mem],
        "obs1": {"branch_trace": [list(x) for x in p.run1.branch_trace],
                 "addr_trace": [list(x) for x in p.run1.addr_trace]},
        "obs2": {"branch_trace": [list(x) for x in p.run2.branch_trace],
                 "addr_trace": [list(x) for x in p.run2.addr_trace]},
    }


def verify_const_time(
    *, pair: TwoRunPair | None = None, static_lead: SecretTaintLead | None = None,
    select_reg: SelectRegressionCandidate | None = None, **_kw: object,
) -> list[CtFinding]:
    """Validate constant-time candidates/witnesses via compiled Lean `wavecheck const_time`."""
    req: dict[str, Any] = {}
    if static_lead is not None:
        req["static_lead"] = {
            "kernel": static_lead.kernel, "line": static_lead.line,
            "kind": static_lead.kind.replace("-", "_"), "tainted_reg": static_lead.tainted_reg,
        }
    if pair is not None:
        req["witness"] = _pair_to_rpc(pair)
    if select_reg is not None:
        req["select_regression"] = {
            "source_has_select": select_reg.source_has_select,
            "air_has_cond_br_on_secret": select_reg.air_has_condbr_on_secret,
            "pc": select_reg.pc, "two_run": _pair_to_rpc(select_reg.pair),
        }
    ans = wavecheck.ask("const_time", **req)
    kernel = ((pair.kernel if pair else None) or (static_lead.kernel if static_lead else None)
              or (select_reg.pair.kernel if select_reg else ""))
    findings: list[CtFinding] = []
    if ans.get("kind") and ans.get("tier") in ("suspect", "definite"):
        tier = DEFINITE if ans["tier"] == "definite" else SUSPECT
        findings.append(CtFinding(kernel=kernel, kind=str(ans["kind"]), tier=tier,
                                  lean_verified=True, details={"lean": ans}))
    if (ans.get("select_regression_confirmed") is True and select_reg is not None
            and not any(f.kind == "ct-select-regression" for f in findings)):
        findings.append(CtFinding(kernel=select_reg.pair.kernel, kind="ct-select-regression",
                                  tier=DEFINITE, lean_verified=True, details={"pc": select_reg.pc, "lean": ans}))
    return findings


def scan_ll_static_leads(ll_path: Path, secret_bufs: Sequence[str] = ()) -> list[CtFinding]:
    """Extract static secret-dependent branch/address leads from `.ll` and gate via Lean (strictly SUSPECT)."""
    txt = ll_path.read_text(encoding="utf-8")
    m = re.search(r"define\s+[^@]*@([A-Za-z0-9_.$]+)\s*\(", txt)
    kernel = m.group(1) if m else ll_path.stem
    secrets = set(secret_bufs) or set(re.findall(r"%([A-Za-z0-9_.-]*secret[A-Za-z0-9_.-]*)", txt, re.I))
    tainted = set(secrets)
    for line_no, raw in enumerate(txt.splitlines(), start=1):
        s = raw.strip()
        dm = re.match(r"%([A-Za-z0-9_.-]+)\s*=\s*(.+)", s)
        if dm and any(f"%{t}" in dm.group(2) for t in tainted):
            tainted.add(dm.group(1))
        if _AIR_CONDBR_RE.search(s) and any(f"%{t}" in s for t in tainted):
            return verify_const_time(static_lead=SecretTaintLead(kernel, "ct-branch-leak", line_no, 0))
        if "getelementptr" in s and any(f"%{t}" in s for t in tainted) and any(f"%{sb}" not in s for sb in secrets):
            return verify_const_time(static_lead=SecretTaintLead(kernel, "ct-addr-leak", line_no, 0))
    return []


def _trace_from_json(o: dict[str, Any]) -> RunTrace:
    return RunTrace(
        regs=tuple((int(r), int(v)) for r, v in o.get("regs", ())),
        mem=tuple((int(b), int(o_), int(v)) for b, o_, v in o.get("mem", ())),
        branch_trace=tuple((int(pc), bool(t)) for pc, t in o.get("branch_trace", ())),
        addr_trace=tuple((int(pc), int(a), int(o_)) for pc, a, o_ in o.get("addr_trace", ())),
    )


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="airlean const-time", description="Constant-time witness checker")
    p.add_argument("input", type=Path, help="Path to AIR .ll or JSON constant-time witness")
    p.add_argument("--secret-buf", action="append", default=[], help="Secret buffer name or index (repeatable)")
    p.add_argument("--json", nargs="?", const="-", default=None)
    return p


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(list(argv) if argv is not None else None)
    if args.input.suffix == ".ll":
        kernel_label = args.input.stem
        findings = scan_ll_static_leads(args.input, args.secret_buf)
    else:
        data = json.loads(args.input.read_text(encoding="utf-8"))
        kernel_label = data.get("kernel", "kernel")
        sbufs = (tuple(int(x) for x in args.secret_buf) if args.secret_buf
                 else tuple(int(x) for x in data.get("secret_bufs", ())))
        lead = SecretTaintLead(**data["static_lead"]) if data.get("static_lead") is not None else None
        pair = (TwoRunPair(data["kernel"], sbufs, _trace_from_json(data["run1"]), _trace_from_json(data["run2"]))
                if data.get("run1") is not None and data.get("run2") is not None else None)
        findings = verify_const_time(pair=pair, static_lead=lead)
    if args.json:
        payload = json.dumps([asdict(f) for f in findings], indent=2) + "\n"
        if args.json == "-":
            print(payload, end="")
        else:
            Path(args.json).write_text(payload, encoding="utf-8")
    else:
        if not findings:
            print(f"{kernel_label}: clean")
        for f in findings:
            print(f"{f.kernel}: {f.tier.upper()} {f.kind}")
    return EXIT_LEAK_DEFINITE if any(f.tier == DEFINITE for f in findings) else (EXIT_SUSPECT if findings else EXIT_CLEAN)


if __name__ == "__main__":
    sys.exit(main())
