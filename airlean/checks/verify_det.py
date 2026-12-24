"""`airlean verify-det`: bit-exact & bounded-drift float-atomic determinism gate via `wavecheck`."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections.abc import Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from airlean.dispatch import DEFINITE, SUSPECT
from airlean.lean import wavecheck

EXIT_CERTIFIED, EXIT_REFUTED, EXIT_UNDECIDED = 0, 1, 3
VALID_INT_OPS = frozenset({"add", "and", "or", "xor", "umin", "umax", "smin", "smax"})


@dataclass(frozen=True)
class WriteSpec:
    alloc: int
    stride_tid: int
    span_bytes: int
    addr_space: int = 1
    base: int = 0
    is_write: bool = True
    epoch: int = 0


@dataclass(frozen=True)
class BarrierSpec:
    epoch: int
    mem_flags: int = 3


@dataclass(frozen=True)
class DySpec:
    mantissa: int
    exponent: int = 0

    def to_rpc(self) -> dict[str, int]:
        return {"m": self.mantissa, "e": self.exponent}


@dataclass(frozen=True)
class FloatTermSpec:
    lo: DySpec
    hi: DySpec
    abs_err: DySpec = field(default_factory=lambda: DySpec(0, 0))
    rel_err: DySpec = field(default_factory=lambda: DySpec(0, 0))


@dataclass(frozen=True)
class RmwSpec:
    kind: str
    op: str = "add"
    width: int = 32
    ret_used: bool = False
    u: DySpec = field(default_factory=lambda: DySpec(1, -24))
    eta: DySpec = field(default_factory=lambda: DySpec(1, -150))
    terms: tuple[FloatTermSpec, ...] = ()
    name: str = ""


@dataclass(frozen=True)
class DetGateInput:
    kernel: str
    grid_dim: int
    writes: tuple[WriteSpec, ...] = ()
    barriers: tuple[BarrierSpec, ...] = ()
    cross_tg_disjoint: bool = True
    benign_ww_all_agree: bool = True
    rmws: tuple[RmwSpec, ...] = ()
    mode: str = "strict_det"
    max_drift: DySpec = field(default_factory=lambda: DySpec(1, -10))


@dataclass(frozen=True)
class ReplayRun:
    run_index: int
    inputs_sha256: str
    outputs: dict[int, bytes]


@dataclass(frozen=True)
class NondetEvidence:
    buf_index: int
    run_a: int
    run_b: int
    run_a_hash: str
    run_b_hash: str
    diff_byte_offset: int
    byte_a: int
    byte_b: int
    inputs_identical: bool


@dataclass
class DetReport:
    kernel: str
    mode: str
    status: str
    tier: str | None
    lean_verified: bool
    replay_runs: int
    nondet_witness: NondetEvidence | None = None
    reasons: list[str] = field(default_factory=list)
    lean_output: dict[str, Any] | None = None


def compare_replay_runs(runs: Sequence[ReplayRun]) -> NondetEvidence | None:
    if len(runs) < 2:
        return None
    base = runs[0]
    for other in runs[1:]:
        same = base.inputs_sha256 == other.inputs_sha256
        for idx in sorted(set(base.outputs) | set(other.outputs)):
            a, b = base.outputs.get(idx, b""), other.outputs.get(idx, b"")
            if a == b:
                continue
            lim = min(len(a), len(b))
            off = next((i for i in range(lim) if a[i] != b[i]), lim)
            return NondetEvidence(
                idx, base.run_index, other.run_index, hashlib.sha256(a).hexdigest(), hashlib.sha256(b).hexdigest(),
                off, a[off] if off < len(a) else 0, b[off] if off < len(b) else 1, same,
            )
    return None


def _rmw_to_rpc(r: RmwSpec) -> dict[str, Any]:
    if r.kind == "int_red":
        return {"kind": "int_red", "op": r.op, "width": r.width, "ret_used": r.ret_used}
    if r.kind == "float_add":
        return {
            "kind": "float_add", "u": r.u.to_rpc(), "eta": r.eta.to_rpc(), "ret_used": r.ret_used,
            "terms": [{"lo": t.lo.to_rpc(), "hi": t.hi.to_rpc(),
                       "abs_err": t.abs_err.to_rpc(), "rel_err": t.rel_err.to_rpc()} for t in r.terms],
        }
    return {"kind": "non_commuting", "name": r.name or r.op}


def verify_determinism(spec: DetGateInput, *, replay_runs: Sequence[ReplayRun] = (), **_kw: object) -> DetReport:
    nondet = compare_replay_runs(replay_runs)
    reqs: list[dict[str, Any]] = [{
        "op": "determinism_cert", "kernel_name": spec.kernel,
        "mode": "strict" if spec.mode in ("strict", "strict_det") else "bounded_float",
        "max_drift": spec.max_drift.to_rpc(), "grid_dim": spec.grid_dim,
        "writes": [asdict(w) for w in spec.writes], "barriers": [asdict(b) for b in spec.barriers],
        "cross_tg_disjoint": spec.cross_tg_disjoint, "benign_ww_all_agree": spec.benign_ww_all_agree,
        "rmws": [_rmw_to_rpc(r) for r in spec.rmws],
    }]
    if nondet is not None:
        reqs.append({
            "op": "determinism_cert",
            "witness": {
                "run_a_hash": nondet.run_a_hash, "run_b_hash": nondet.run_b_hash,
                "diff_byte_offset": nondet.diff_byte_offset, "byte_a": nondet.byte_a,
                "byte_b": nondet.byte_b, "inputs_identical": nondet.inputs_identical,
            },
        })
    ans = wavecheck.ask_batch(reqs)
    gate_ans, wit_ans = ans[0], (ans[1] if len(ans) > 1 else None)
    payload = {"gate": gate_ans, "witness": wit_ans}
    if isinstance(wit_ans, dict) and wit_ans.get("refuted") is True:
        msg = f"Lean checkNondetWitnessB refuted determinism at byte {nondet.diff_byte_offset}" if nondet else "refuted"
        return DetReport(spec.kernel, spec.mode, "refuted", DEFINITE, True, len(replay_runs), nondet, [msg], payload)
    if gate_ans.get("ok") is True:
        return DetReport(spec.kernel, spec.mode, "certified", None, True, len(replay_runs), None, [], payload)
    reasons = [r for cond, r in (
        (spec.mode in ("strict", "strict_det") and any(r.kind == "float_add" for r in spec.rmws),
         "float atomic reduction rejected by strict_det mode"),
        (any(r.kind == "non_commuting" for r in spec.rmws), "non-commuting atomic operation present"),
    ) if cond] or ["Lean DeterminismCert did not certify DRF/RMW determinism"]
    return DetReport(spec.kernel, spec.mode, "suspect", SUSPECT, True, len(replay_runs), nondet, reasons, payload)


def spec_from_ll(ll_path: Path, *, mode: str = "strict") -> DetGateInput:
    txt = ll_path.read_text(encoding="utf-8")
    m = re.search(r"define\s+[^@]*@([A-Za-z0-9_.$]+)\s*\(", txt)
    rmws: list[RmwSpec] = []
    if re.search(r"atomicrmw\s+fadd|air\.atomic\.global\.add\.f", txt):
        rmws.append(RmwSpec(kind="float_add", terms=(FloatTermSpec(DySpec(-1, 0), DySpec(1, 0)),)))
    if re.search(r"atomicrmw\s+xchg|cmpxchg", txt):
        rmws.append(RmwSpec(kind="non_commuting", name="atomic_xchg"))
    rmws.extend(RmwSpec(kind="int_red", op=op) for op in re.findall(r"atomicrmw\s+(add|and|or|xor|umin|umax|smin|smax)\b", txt))
    return DetGateInput(
        m.group(1) if m else ll_path.stem, 64, (WriteSpec(0, 4, 4),), rmws=tuple(rmws),
        mode="strict_det" if mode in ("strict", "strict_det") else "bounded_float_det",
    )


def _spec_from_json(d: dict[str, Any]) -> DetGateInput:
    def _dy(obj: dict[str, Any] | None, default: DySpec) -> DySpec:
        return DySpec(int(obj["mantissa"]), int(obj.get("exponent", 0))) if obj else default

    rmws = tuple(
        RmwSpec(
            r["kind"], r.get("op", "add"), int(r.get("width", 32)), bool(r.get("ret_used", False)),
            _dy(r.get("u"), DySpec(1, -24)), _dy(r.get("eta"), DySpec(1, -150)),
            tuple(FloatTermSpec(_dy(t.get("lo"), DySpec(0)), _dy(t.get("hi"), DySpec(0)),
                                _dy(t.get("abs_err"), DySpec(0)), _dy(t.get("rel_err"), DySpec(0))) for t in r.get("terms", ())),
            r.get("name", ""),
        )
        for r in d.get("rmws", ())
    )
    return DetGateInput(
        d["kernel"], int(d["grid_dim"]), tuple(WriteSpec(**w) for w in d.get("writes", ())),
        tuple(BarrierSpec(**b) for b in d.get("barriers", ())), bool(d.get("cross_tg_disjoint", True)),
        bool(d.get("benign_ww_all_agree", True)), rmws, d.get("mode", "strict_det"), _dy(d.get("max_drift"), DySpec(1, -10)),
    )


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="airlean verify-det", description="Determinism verification gate")
    p.add_argument("input", type=Path)
    p.add_argument("--mode", choices=("strict", "bounded"), default="strict")
    p.add_argument("--json", nargs="?", const="-", default=None)
    return p


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(list(argv) if argv is not None else None)
    spec = spec_from_ll(args.input, mode=args.mode) if args.input.suffix == ".ll" else _spec_from_json(json.loads(args.input.read_text(encoding="utf-8")))
    rep = verify_determinism(spec)
    if args.json:
        payload = json.dumps(asdict(rep), indent=2) + "\n"
        print(payload, end="") if args.json == "-" else Path(args.json).write_text(payload, encoding="utf-8")
    else:
        print(f"{rep.kernel}: {rep.status} ({rep.mode})")
    return EXIT_CERTIFIED if rep.status == "certified" else (EXIT_REFUTED if rep.status == "refuted" else EXIT_UNDECIDED)


if __name__ == "__main__":
    sys.exit(main())
