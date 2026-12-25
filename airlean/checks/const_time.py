"""`--secret-buf` constant-time witness shim backed by `wavecheck const_time`."""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections.abc import Callable, Mapping, Sequence
from dataclasses import asdict, field, make_dataclass
from pathlib import Path
from typing import Any

from airlean.dispatch import DEFINITE, SUSPECT
from airlean.lean import wavecheck

EXIT_CLEAN, EXIT_LEAK_DEFINITE, EXIT_SUSPECT = 0, 1, 3
_SOURCE_SELECT_RE, _AIR_CONDBR_RE = re.compile(r"\bselect\s*\("), re.compile(r"\bbr\s+i1\b")
_dc = lambda n, fs, frozen=True: make_dataclass(n, fs, frozen=frozen)

SecretTaintLead = _dc("SecretTaintLead", ["kernel", "kind", ("line", int, 0), ("tainted_reg", int, 0)])
RunTrace = _dc("RunTrace", [
    ("regs", Any, ()), ("mem", Any, ()), ("branch_trace", Any, ()), ("addr_trace", Any, ()),
])
TwoRunPair = _dc("TwoRunPair", ["kernel", "secret_bufs", "run1", "run2"])
SelectRegressionCandidate = _dc("SelectRegressionCandidate", [
    "source_has_select", "air_has_condbr_on_secret", "pc", "pair",
])
CtFinding = _dc("CtFinding", ["kernel", "kind", "tier", "lean_verified",
                              ("details", dict[str, Any], field(default_factory=dict))], frozen=False)

def search_two_run_witness(
    kernel: str, secret_bufs: Sequence[int], public_regs: Mapping[int, int],
    public_mem: Mapping[tuple[int, int], int], secret_mem_a: Mapping[tuple[int, int], int],
    secret_mem_b: Mapping[tuple[int, int], int], runner: Callable[..., Any],
) -> TwoRunPair:
    sec_set = set(secret_bufs)
    for label, sm in (("secret_mem_a", secret_mem_a), ("secret_mem_b", secret_mem_b)):
        if (bad := next((a for a, _ in sm if a not in sec_set), None)) is not None:
            raise ValueError(f"{label} writes non-secret allocation {bad} (secret_bufs={sorted(sec_set)})")
    regs, ma, mb = dict(sorted(public_regs.items())), {**public_mem, **secret_mem_a}, {**public_mem, **secret_mem_b}
    mk = lambda m, br, ad: RunTrace(tuple(regs.items()), tuple((b, o, v) for (b, o), v in sorted(m.items())),
                                    tuple(br), tuple(ad))
    return TwoRunPair(kernel, tuple(secret_bufs), mk(ma, *runner(dict(regs), dict(ma))),
                      mk(mb, *runner(dict(regs), dict(mb))))

def detect_select_regression_pattern(source_text: str, air_text: str) -> tuple[bool, bool]:
    return bool(_SOURCE_SELECT_RE.search(source_text)), bool(_AIR_CONDBR_RE.search(air_text))

def _pair_to_rpc(p: TwoRunPair) -> dict[str, Any]:
    obs = lambda r: {"branch_trace": [list(x) for x in r.branch_trace], "addr_trace": [list(x) for x in r.addr_trace]}
    return {
        "kernel": p.kernel, "secret_bufs": list(p.secret_bufs),
        "regs1": [list(x) for x in p.run1.regs], "regs2": [list(x) for x in p.run2.regs],
        "mem1": [list(x) for x in p.run1.mem], "mem2": [list(x) for x in p.run2.mem],
        "obs1": obs(p.run1), "obs2": obs(p.run2),
    }

def verify_const_time(
    *, pair: TwoRunPair | None = None, static_lead: SecretTaintLead | None = None,
    select_reg: SelectRegressionCandidate | None = None, **_kw: object,
) -> list[CtFinding]:
    req: dict[str, Any] = {}
    if static_lead is not None:
        req["static_lead"] = {"kernel": static_lead.kernel, "line": static_lead.line,
                              "kind": static_lead.kind.replace("-", "_"), "tainted_reg": static_lead.tainted_reg}
    if pair is not None:
        req["witness"] = _pair_to_rpc(pair)
    if select_reg is not None:
        req["select_regression"] = {"source_has_select": select_reg.source_has_select,
                                    "air_has_cond_br_on_secret": select_reg.air_has_condbr_on_secret,
                                    "pc": select_reg.pc, "two_run": _pair_to_rpc(select_reg.pair)}
    ans = wavecheck.ask("const_time", **req)
    kernel = (pair.kernel if pair else static_lead.kernel if static_lead
              else select_reg.pair.kernel if select_reg else "")
    findings = ([CtFinding(kernel, str(ans["kind"]), DEFINITE if ans["tier"] == "definite" else SUSPECT, True,
                           {"lean": ans})] if ans.get("kind") and ans.get("tier") in ("suspect", "definite") else [])
    if ans.get("select_regression_confirmed") is True and select_reg and not any(
        f.kind == "ct-select-regression" for f in findings
    ):
        findings.append(CtFinding(select_reg.pair.kernel, "ct-select-regression", DEFINITE, True,
                                  {"pc": select_reg.pc, "lean": ans}))
    return findings

def scan_ll_static_leads(ll_path: Path, secret_bufs: Sequence[str] = ()) -> list[CtFinding]:
    txt = ll_path.read_text(encoding="utf-8")
    m = re.search(r"define\s+[^@]*@([A-Za-z0-9_.$]+)\s*\(", txt)
    kernel = m.group(1) if m else ll_path.stem
    secrets = set(secret_bufs) or set(re.findall(r"%([A-Za-z0-9_.-]*secret[A-Za-z0-9_.-]*)", txt, re.I))
    tainted = set(secrets)
    for line_no, raw in enumerate(txt.splitlines(), start=1):
        s = raw.strip()
        if (dm := re.match(r"%([A-Za-z0-9_.-]+)\s*=\s*(.+)", s)) and any(f"%{t}" in dm.group(2) for t in tainted):
            tainted.add(dm.group(1))
        if _AIR_CONDBR_RE.search(s) and any(f"%{t}" in s for t in tainted):
            return verify_const_time(static_lead=SecretTaintLead(kernel, "ct-branch-leak", line_no))
        if "getelementptr" in s and any(f"%{t}" in s for t in tainted) and any(f"%{sb}" not in s for sb in secrets):
            return verify_const_time(static_lead=SecretTaintLead(kernel, "ct-addr-leak", line_no))
    return []

def _trace_from_json(o: dict[str, Any]) -> RunTrace:
    return RunTrace(tuple((int(r), int(v)) for r, v in o.get("regs", ())),
                    tuple((int(b), int(o_), int(v)) for b, o_, v in o.get("mem", ())),
                    tuple((int(pc), bool(t)) for pc, t in o.get("branch_trace", ())),
                    tuple((int(pc), int(a), int(o_)) for pc, a, o_ in o.get("addr_trace", ())))

def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="airlean const-time", description="Constant-time witness checker")
    p.add_argument("input", type=Path); p.add_argument("--secret-buf", action="append", default=[])
    p.add_argument("--json", nargs="?", const="-", default=None)
    return p

def main(argv: Sequence[str] | None = None) -> int:
    a = build_parser().parse_args(list(argv) if argv is not None else None)
    if a.input.suffix == ".ll":
        label, findings = a.input.stem, scan_ll_static_leads(a.input, a.secret_buf)
    else:
        d = json.loads(a.input.read_text(encoding="utf-8"))
        label, sbufs = d.get("kernel", "kernel"), tuple(int(x) for x in (a.secret_buf or d.get("secret_bufs", ())))
        lead = SecretTaintLead(**d["static_lead"]) if d.get("static_lead") is not None else None
        pair = (TwoRunPair(d["kernel"], sbufs, _trace_from_json(d["run1"]), _trace_from_json(d["run2"]))
                if d.get("run1") is not None and d.get("run2") is not None else None)
        findings = verify_const_time(pair=pair, static_lead=lead)
    if a.json:
        payload = json.dumps([asdict(f) for f in findings], indent=2) + "\n"
        print(payload, end="") if a.json == "-" else Path(a.json).write_text(payload, encoding="utf-8")
    elif not findings:
        print(f"{label}: clean")
    else:
        for f in findings:
            print(f"{f.kernel}: {f.tier.upper()} {f.kind}")
    return EXIT_LEAK_DEFINITE if any(f.tier == DEFINITE for f in findings) else (
        EXIT_SUSPECT if findings else EXIT_CLEAN)

if __name__ == "__main__":
    sys.exit(main())
