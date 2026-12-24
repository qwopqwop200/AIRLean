"""`airlean verify-det`: bit-exact & bounded-drift float-atomic determinism gate.

Combines Stage A multi-replay byte comparison (3x replay on identical reconstructed inputs) with
Lean 4 verification in ``AIRLean.Prove.DeterminismCert``:

* ``strict_det`` mode requires bit-exact schedule independence: non-atomic DRF (universal or
  barrier-epoch), cross-threadgroup disjointness, benign write-write agreement, and ONLY the 8
  exact commuting integer atomic reductions (``AtomicCell.AtomicRedOp``) with unused return values.
  All floating-point atomics are rejected under ``strict_det``.
* ``bounded_float_det`` mode additionally allows float atomic additions whose unordered reduction
  envelope ``DyEst.permInvariantSum`` stays within ``max_drift``.
* Any concrete replay divergence on identical inputs produces a ``NondetWitness`` verified by Lean's
  ``checkNondetWitnessB`` (refuting determinism).

Python searches and replays; Lean decides (``AIRLean.Prove.DeterminismCert``).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
from collections.abc import Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from airlean.dispatch import DEFINITE, SUSPECT
from airlean.errors import ToolError
from airlean.paths import REPO

EXIT_CERTIFIED = 0
EXIT_REFUTED = 1
EXIT_UNDECIDED = 3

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


@dataclass(frozen=True)
class FloatTermSpec:
    lo: DySpec
    hi: DySpec
    abs_err: DySpec = field(default_factory=lambda: DySpec(0, 0))
    rel_err: DySpec = field(default_factory=lambda: DySpec(0, 0))


@dataclass(frozen=True)
class RmwSpec:
    kind: str  # "int_red" | "float_add" | "non_commuting"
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
    mode: str = "strict_det"  # "strict_det" | "bounded_float_det"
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
    status: str  # "certified" | "refuted" | "suspect" | "unknown"
    tier: str | None
    lean_verified: bool
    replay_runs: int
    nondet_witness: NondetEvidence | None = None
    reasons: list[str] = field(default_factory=list)
    lean_output: dict[str, Any] | None = None


def compare_replay_runs(runs: Sequence[ReplayRun]) -> NondetEvidence | None:
    """Compare Stage A replay outputs across runs on identical inputs.

    Returns the first concrete byte-level divergence ``NondetEvidence``, or ``None`` if all runs
    produced bit-identical outputs across every buffer.
    """
    if len(runs) < 2:
        return None
    base = runs[0]
    for other in runs[1:]:
        inputs_same = base.inputs_sha256 == other.inputs_sha256
        buf_indices = sorted(set(base.outputs.keys()) | set(other.outputs.keys()))
        for buf_idx in buf_indices:
            raw_a = base.outputs.get(buf_idx, b"")
            raw_b = other.outputs.get(buf_idx, b"")
            if raw_a == raw_b:
                continue
            hash_a = hashlib.sha256(raw_a).hexdigest()
            hash_b = hashlib.sha256(raw_b).hexdigest()
            limit = min(len(raw_a), len(raw_b))
            for off in range(limit):
                if raw_a[off] != raw_b[off]:
                    return NondetEvidence(
                        buf_index=buf_idx,
                        run_a=base.run_index,
                        run_b=other.run_index,
                        run_a_hash=hash_a,
                        run_b_hash=hash_b,
                        diff_byte_offset=off,
                        byte_a=raw_a[off],
                        byte_b=raw_b[off],
                        inputs_identical=inputs_same,
                    )
            return NondetEvidence(
                buf_index=buf_idx,
                run_a=base.run_index,
                run_b=other.run_index,
                run_a_hash=hash_a,
                run_b_hash=hash_b,
                diff_byte_offset=limit,
                byte_a=raw_a[limit] if limit < len(raw_a) else 0,
                byte_b=raw_b[limit] if limit < len(raw_b) else 1,
                inputs_identical=inputs_same,
            )
    return None


def _lean_str(s: str) -> str:
    return json.dumps(s)


def _lean_bool(b: bool) -> str:
    return "true" if b else "false"


def _lean_int(v: int) -> str:
    return f"({v} : Int)"


def _lean_dy(d: DySpec) -> str:
    return f"(⟨{_lean_int(d.mantissa)}, {_lean_int(d.exponent)}⟩ : AIRLean.Prove.Dy)"


def _lean_dy_est(t: FloatTermSpec) -> str:
    return (
        f"({{ lo := {_lean_dy(t.lo)}, hi := {_lean_dy(t.hi)}, "
        f"absErr := {_lean_dy(t.abs_err)}, relErr := {_lean_dy(t.rel_err)} }} : AIRLean.Prove.DyEst)"
    )


def _lean_write(w: WriteSpec) -> str:
    return (
        f"{{ alloc := {w.alloc}, addrSpace := {w.addr_space}, base := {w.base}, "
        f"strideTid := {w.stride_tid}, spanBytes := {w.span_bytes}, "
        f"isWrite := {_lean_bool(w.is_write)}, epoch := {w.epoch} }}"
    )


def _lean_barrier(b: BarrierSpec) -> str:
    return f"{{ epoch := {b.epoch}, memFlags := {b.mem_flags} }}"


def _lean_rmw(r: RmwSpec) -> str:
    if r.kind == "int_red":
        if r.op not in VALID_INT_OPS:
            raise ValueError(f"unsupported integer atomic op: {r.op!r}")
        return f"AtomicRmwSpec.intRed .{r.op} {r.width} {_lean_bool(r.ret_used)}"
    if r.kind == "float_add":
        terms = ", ".join(_lean_dy_est(t) for t in r.terms)
        return f"AtomicRmwSpec.floatAdd {_lean_dy(r.u)} {_lean_dy(r.eta)} [{terms}] {_lean_bool(r.ret_used)}"
    return f"AtomicRmwSpec.nonCommuting {_lean_str(r.name or r.op)}"


def build_lean_det_script(
    spec: DetGateInput,
    *,
    witness: NondetEvidence | None = None,
) -> str:
    """Emit a self-contained Lean 4 snippet evaluated via ``AIRLean.Prove.DeterminismCert``."""
    mode_expr = (
        "DetMode.strictDet"
        if spec.mode == "strict_det"
        else f"(DetMode.boundedFloatDet {_lean_dy(spec.max_drift)})"
    )
    writes_expr = ", ".join(_lean_write(w) for w in spec.writes)
    barriers_expr = ", ".join(_lean_barrier(b) for b in spec.barriers)
    rmws_expr = ", ".join(_lean_rmw(r) for r in spec.rmws)
    lines = [
        "import AIRLean.Prove.DeterminismCert",
        "open AIRLean.Prove.DeterminismCert",
        "open Lean (Json)",
        "",
        "def gateSpec : DetGateSpec := {",
        f"  kernelName := {_lean_str(spec.kernel)},",
        f"  mode := {mode_expr},",
        f"  gridDim := {spec.grid_dim},",
        f"  writes := [{writes_expr}],",
        f"  barriers := [{barriers_expr}],",
        f"  crossTgDisjoint := {_lean_bool(spec.cross_tg_disjoint)},",
        f"  benignWWAllAgree := {_lean_bool(spec.benign_ww_all_agree)},",
        f"  rmws := [{rmws_expr}]",
        "}",
    ]
    if witness is not None:
        lines += [
            "def witSpec : NondetWitness := {",
            f"  runAHash := {_lean_str(witness.run_a_hash)},",
            f"  runBHash := {_lean_str(witness.run_b_hash)},",
            f"  diffByteOffset := {witness.diff_byte_offset},",
            f"  byteA := {witness.byte_a},",
            f"  byteB := {witness.byte_b},",
            f"  inputsIdentical := {_lean_bool(witness.inputs_identical)}",
            "}",
            "#eval IO.println (Json.mkObj [",
            '  ("gate", gateSpec.toJson),',
            '  ("witness", witSpec.toJson)',
            "]).compress",
        ]
    else:
        lines += [
            "#eval IO.println (Json.mkObj [",
            '  ("gate", gateSpec.toJson),',
            '  ("witness", Json.null)',
            "]).compress",
        ]
    return "\n".join(lines) + "\n"


def _run_lean_json(script: str, *, lean_dir: Path | None = None, timeout_s: float = 60.0) -> dict[str, Any]:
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
        raise ToolError(f"Lean DeterminismCert check failed to execute: {exc}") from exc
    if proc.returncode != 0:
        raise ToolError(
            f"Lean DeterminismCert exited {proc.returncode}: {proc.stderr.strip() or proc.stdout.strip()}"
        )
    for line in reversed(proc.stdout.splitlines()):
        text = line.strip()
        if text.startswith("{") and text.endswith("}"):
            return json.loads(text)
    raise ToolError(f"Lean DeterminismCert produced no JSON payload: {proc.stdout!r}")


def verify_determinism(
    spec: DetGateInput,
    *,
    replay_runs: Sequence[ReplayRun] = (),
    lean_dir: Path | None = None,
) -> DetReport:
    """Run Stage A replay comparison + Lean ``DeterminismCert`` gate.

    Zero-FP rule: Python never certifies determinism or emits ``DEFINITE`` on its own; both
    certification and nondeterminism refutation are decided by ``AIRLean.Prove.DeterminismCert``.
    """
    nondet = compare_replay_runs(replay_runs)
    script = build_lean_det_script(spec, witness=nondet)
    payload = _run_lean_json(script, lean_dir=lean_dir)
    gate_json = payload["gate"]
    wit_json = payload.get("witness")

    if isinstance(wit_json, dict) and wit_json.get("refutes_det") is True:
        return DetReport(
            kernel=spec.kernel,
            mode=spec.mode,
            status="refuted",
            tier=DEFINITE,
            lean_verified=True,
            replay_runs=len(replay_runs),
            nondet_witness=nondet,
            reasons=[
                f"Lean checkNondetWitnessB refuted bit-exact determinism at byte "
                f"{nondet.diff_byte_offset} (0x{nondet.byte_a:02x} vs 0x{nondet.byte_b:02x})"
                if nondet is not None
                else "Lean checkNondetWitnessB refuted determinism"
            ],
            lean_output=payload,
        )

    if gate_json.get("det_certified") is True:
        return DetReport(
            kernel=spec.kernel,
            mode=spec.mode,
            status="certified",
            tier=None,
            lean_verified=True,
            replay_runs=len(replay_runs),
            nondet_witness=None,
            reasons=[],
            lean_output=payload,
        )

    reasons: list[str] = []
    if not spec.cross_tg_disjoint:
        reasons.append("inter-threadgroup footprints are not disjoint")
    if not spec.benign_ww_all_agree:
        reasons.append("concurrent write-write values are not provably equal")
    if spec.mode == "strict_det" and any(r.kind == "float_add" for r in spec.rmws):
        reasons.append("float atomic reduction rejected by strict_det mode")
    if any(r.kind == "non_commuting" for r in spec.rmws):
        reasons.append("non-commuting atomic operation present")
    if any(r.ret_used for r in spec.rmws):
        reasons.append("atomic RMW return value is observed (schedule-dependent)")
    if not reasons:
        reasons.append("Lean DeterminismCert did not certify DRF/RMW determinism")

    return DetReport(
        kernel=spec.kernel,
        mode=spec.mode,
        status="suspect",
        tier=SUSPECT,
        lean_verified=True,
        replay_runs=len(replay_runs),
        nondet_witness=nondet,
        reasons=reasons,
        lean_output=payload,
    )


def _spec_from_json(data: dict[str, Any]) -> DetGateInput:
    def _dy(obj: dict[str, Any] | None, default: DySpec) -> DySpec:
        if not obj:
            return default
        return DySpec(int(obj["mantissa"]), int(obj.get("exponent", 0)))

    writes = tuple(WriteSpec(**w) for w in data.get("writes", ()))
    barriers = tuple(BarrierSpec(**b) for b in data.get("barriers", ()))
    rmws: list[RmwSpec] = []
    for r in data.get("rmws", ()):
        terms = tuple(
            FloatTermSpec(
                lo=_dy(t.get("lo"), DySpec(0, 0)),
                hi=_dy(t.get("hi"), DySpec(0, 0)),
                abs_err=_dy(t.get("abs_err"), DySpec(0, 0)),
                rel_err=_dy(t.get("rel_err"), DySpec(0, 0)),
            )
            for t in r.get("terms", ())
        )
        rmws.append(
            RmwSpec(
                kind=r["kind"],
                op=r.get("op", "add"),
                width=int(r.get("width", 32)),
                ret_used=bool(r.get("ret_used", False)),
                u=_dy(r.get("u"), DySpec(1, -24)),
                eta=_dy(r.get("eta"), DySpec(1, -150)),
                terms=terms,
                name=r.get("name", ""),
            )
        )
    return DetGateInput(
        kernel=data["kernel"],
        grid_dim=int(data["grid_dim"]),
        writes=writes,
        barriers=barriers,
        cross_tg_disjoint=bool(data.get("cross_tg_disjoint", True)),
        benign_ww_all_agree=bool(data.get("benign_ww_all_agree", True)),
        rmws=tuple(rmws),
        mode=data.get("mode", "strict_det"),
        max_drift=_dy(data.get("max_drift"), DySpec(1, -10)),
    )


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="airlean verify-det", description="Determinism verification gate")
    p.add_argument("spec_json", type=Path, help="Path to JSON determinism gate specification")
    p.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output")
    return p


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(list(argv) if argv is not None else None)
    data = json.loads(args.spec_json.read_text(encoding="utf-8"))
    spec = _spec_from_json(data)
    report = verify_determinism(spec)
    if args.as_json:
        print(json.dumps(asdict(report), indent=2))
    else:
        print(f"{report.kernel}: {report.status} ({report.mode})")
    if report.status == "certified":
        return EXIT_CERTIFIED
    if report.status == "refuted":
        return EXIT_REFUTED
    return EXIT_UNDECIDED


if __name__ == "__main__":
    sys.exit(main())
