#!/usr/bin/env python3
"""LARK R1-R5 single-site AIR kernel mutation harness for AIRLean.

Generates deterministic single-site mutations of LLVM 14 AIR kernels across the five
LARK bug-injection classes and evaluates them through `airlean.lean.stageb` (Lean
Stage B finder) and optionally `airlean.checks.prove` (formal specification prover):

  R1  Arithmetic op flip        (`fadd <-> fsub`, `add <-> sub`, `fmul <-> fdiv`)
  R2  Index/offset off-by-one   (`getelementptr ... i32|i64 %idx` -> `add %idx, 1`
                                 or constant index `k -> k + 1`)
  R3  Barrier removal           (`call void @air.wg.barrier(...)` removed)
  R4  Boundary predicate flip   (`icmp ult <-> ule`, `slt <-> sle`, `ugt <-> uge`,
                                 `sgt <-> sge`)
  R5  Store-value corruption    (`store float %v` -> `store float 0.0`,
                                 `store i32 %v` -> `store i32 0`, etc.)

CLI usage:
    .venv/bin/python scripts/kernel_mutants.py path/to/kernel.ll [--classes R2,R3,R4] [--list]
    .venv/bin/python scripts/kernel_mutants.py --corpus-case mlx_softmax_clean [--json]
"""
from __future__ import annotations

import argparse
import gzip
import json
import re
import sys
import tempfile
from collections.abc import Sequence
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

MUTANT_CLASSES: tuple[str, ...] = ("R1", "R2", "R3", "R4", "R5")

_R1_FLIP: dict[str, str] = {
    "fadd": "fsub",
    "fsub": "fadd",
    "add": "sub",
    "sub": "add",
    "fmul": "fdiv",
    "fdiv": "fmul",
}

_R4_FLIP: dict[str, str] = {
    "ult": "ule",
    "ule": "ult",
    "slt": "sle",
    "sle": "slt",
    "ugt": "uge",
    "uge": "ugt",
    "sgt": "sge",
    "sge": "sgt",
}

_R5_FLOAT_TYPES = frozenset({"float", "half", "double"})
_R5_INT_TYPES = frozenset({"i1", "i8", "i16", "i32", "i64"})
_R5_ZERO_FLOAT_LITERALS = frozenset({"0.0", "-0.0", "0.000000e+00", "-0.000000e+00", "0x0000000000000000"})
_R5_ZERO_INT_LITERALS = frozenset({"0", "false"})

_DEFINE_START_RE = re.compile(r"^\s*define\b.*\{\s*(?:;.*)?$")
_DEFINE_END_RE = re.compile(r"^\s*\}\s*(?:;.*)?$")
_LABEL_RE = re.compile(r"^\s*[\w.$%-]+:\s*(?:;.*)?$")

_R1_RE = re.compile(r"^(\s*%[\w.$\"-]+\s*=\s*)(fadd|fsub|add|sub|fmul|fdiv)(\s+.*)$")
_R2_GEP_HEAD_RE = re.compile(r"^(\s*%[\w.$\"-]+\s*=\s*getelementptr\s+(?:inbounds\s+)?)([^,]+)(,.*)$")
_R2_TRAIL_MD_RE = re.compile(r"(\s*,\s*![\w.-]+.*)?$")
_R2_LAST_IDX_RE = re.compile(r"^(.*,\s*)(i(?:32|64))\s+(%[\w.$\"-]+|-?\d+)\s*$")
_R3_BARRIER_RE = re.compile(r"^\s*(?:(?:tail|musttail|notail)\s+)?call\s+void\s+@air\.wg\.barrier\s*\([^)]*\).*$")
_R4_ICMP_RE = re.compile(r"^(\s*%[\w.$\"-]+\s*=\s*icmp\s+)(ult|ule|slt|sle|ugt|uge|sgt|sge)(\s+.*)$")
_R5_STORE_RE = re.compile(
    r"^(\s*store\s+(?:volatile\s+)?)(float|half|double|i1|i8|i16|i32|i64)\s+([^,\s]+)(,.*)$"
)


@dataclass(frozen=True)
class KernelMutant:
    """Single-site mutated AIR kernel."""

    mutant_id: str
    kind: str
    line: int
    original: str
    mutated: str
    description: str
    air_text: str


@dataclass(frozen=True)
class MutantOutcome:
    """Evaluation outcome for a single `KernelMutant`."""

    mutant_id: str
    kind: str
    line: int
    description: str
    status: str
    killed: bool
    findings: tuple[dict[str, Any], ...] = ()
    prove_status: str | None = None
    unsupported: str | None = None


@dataclass(frozen=True)
class CampaignResult:
    """Aggregated result of a mutation campaign."""

    total: int
    killed: int
    survived: int
    unsupported: int
    by_class: dict[str, dict[str, int]]
    outcomes: tuple[MutantOutcome, ...]


def _normalize_classes(classes: Sequence[str] | None) -> tuple[str, ...]:
    if classes is None:
        return MUTANT_CLASSES
    norm = tuple(dict.fromkeys(str(c).strip().upper() for c in classes))
    unknown = [c for c in norm if c not in MUTANT_CLASSES]
    if unknown:
        raise ValueError(f"unknown mutant class(es): {unknown}; expected subset of {MUTANT_CLASSES}")
    return norm


def _fresh_ssa_name(base: str, air_text: str) -> str:
    cand = base
    n = 0
    while cand in air_text:
        n += 1
        cand = f"{base}_{n}"
    return cand


def _split_comment(line: str) -> tuple[str, str]:
    idx = line.find(";")
    if idx < 0:
        return line, ""
    return line[:idx], line[idx:]


def _try_r1(lines: list[str], idx: int) -> KernelMutant | None:
    raw = lines[idx]
    m = _R1_RE.match(raw)
    if not m:
        return None
    prefix, op, rest = m.groups()
    new_op = _R1_FLIP[op]
    new_line = f"{prefix}{new_op}{rest}"
    out_lines = list(lines)
    out_lines[idx] = new_line
    lineno = idx + 1
    return KernelMutant(
        mutant_id=f"R1:L{lineno}",
        kind="R1",
        line=lineno,
        original=raw.strip(),
        mutated=new_line.strip(),
        description=f"R1 flip `{op}` -> `{new_op}` at line {lineno}",
        air_text="\n".join(out_lines) + "\n",
    )


def _try_r2(lines: list[str], idx: int, full_text: str) -> KernelMutant | None:
    raw = lines[idx]
    code, comment = _split_comment(raw)
    head_m = _R2_GEP_HEAD_RE.match(code)
    if not head_m:
        return None
    base_ty = head_m.group(2).strip()
    # Skip struct GEPs where mutating the trailing field index would produce ill-typed IR.
    if base_ty.startswith(("%", "{")):
        return None

    md_m = _R2_TRAIL_MD_RE.search(code)
    trail_md = md_m.group(1) or "" if md_m else ""
    body = code[: len(code) - len(trail_md)] if trail_md else code

    idx_m = _R2_LAST_IDX_RE.match(body)
    if not idx_m:
        return None
    prefix, idx_ty, operand = idx_m.groups()
    lineno = idx + 1
    indent = raw[: len(raw) - len(raw.lstrip(" \t"))]

    out_lines = list(lines)
    if operand.startswith("%"):
        tmp = _fresh_ssa_name(f"%__r2_obo_{lineno}", full_text)
        add_line = f"{indent}{tmp} = add {idx_ty} {operand}, 1"
        gep_line = f"{prefix}{idx_ty} {tmp}{trail_md}{comment}"
        out_lines[idx : idx + 1] = [add_line, gep_line]
        mutated_repr = f"{add_line.strip()} ; {gep_line.strip()}"
        desc = f"R2 off-by-one GEP index `{operand}` -> `{operand} + 1` at line {lineno}"
    else:
        val = int(operand)
        new_val = val + 1
        gep_line = f"{prefix}{idx_ty} {new_val}{trail_md}{comment}"
        out_lines[idx] = gep_line
        mutated_repr = gep_line.strip()
        desc = f"R2 off-by-one GEP offset `{val}` -> `{new_val}` at line {lineno}"

    return KernelMutant(
        mutant_id=f"R2:L{lineno}",
        kind="R2",
        line=lineno,
        original=raw.strip(),
        mutated=mutated_repr,
        description=desc,
        air_text="\n".join(out_lines) + "\n",
    )


def _try_r3(lines: list[str], idx: int) -> KernelMutant | None:
    raw = lines[idx]
    if not _R3_BARRIER_RE.match(raw):
        return None
    out_lines = lines[:idx] + lines[idx + 1 :]
    lineno = idx + 1
    return KernelMutant(
        mutant_id=f"R3:L{lineno}",
        kind="R3",
        line=lineno,
        original=raw.strip(),
        mutated="",
        description=f"R3 remove threadgroup barrier at line {lineno}",
        air_text="\n".join(out_lines) + "\n",
    )


def _try_r4(lines: list[str], idx: int) -> KernelMutant | None:
    raw = lines[idx]
    m = _R4_ICMP_RE.match(raw)
    if not m:
        return None
    prefix, pred, rest = m.groups()
    new_pred = _R4_FLIP[pred]
    new_line = f"{prefix}{new_pred}{rest}"
    out_lines = list(lines)
    out_lines[idx] = new_line
    lineno = idx + 1
    return KernelMutant(
        mutant_id=f"R4:L{lineno}",
        kind="R4",
        line=lineno,
        original=raw.strip(),
        mutated=new_line.strip(),
        description=f"R4 flip `icmp {pred}` -> `icmp {new_pred}` at line {lineno}",
        air_text="\n".join(out_lines) + "\n",
    )


def _try_r5(lines: list[str], idx: int) -> KernelMutant | None:
    raw = lines[idx]
    m = _R5_STORE_RE.match(raw)
    if not m:
        return None
    prefix, ty, val, rest = m.groups()
    if ty in _R5_FLOAT_TYPES:
        if val in _R5_ZERO_FLOAT_LITERALS:
            return None
        zero = "0.0"
    elif ty in _R5_INT_TYPES:
        if val in _R5_ZERO_INT_LITERALS:
            return None
        zero = "0"
    else:
        return None
    new_line = f"{prefix}{ty} {zero}{rest}"
    out_lines = list(lines)
    out_lines[idx] = new_line
    lineno = idx + 1
    return KernelMutant(
        mutant_id=f"R5:L{lineno}",
        kind="R5",
        line=lineno,
        original=raw.strip(),
        mutated=new_line.strip(),
        description=f"R5 corrupt `store {ty} {val}` -> `store {ty} {zero}` at line {lineno}",
        air_text="\n".join(out_lines) + "\n",
    )


def generate_mutants(air_text: str, *, classes: Sequence[str] | None = None) -> list[KernelMutant]:
    """Generate deterministic single-site LARK R1-R5 AIR mutants inside function bodies."""
    want = set(_normalize_classes(classes))
    lines = air_text.splitlines()
    mutants: list[KernelMutant] = []
    in_fn = False

    for idx, line in enumerate(lines):
        if not in_fn:
            if _DEFINE_START_RE.match(line):
                in_fn = True
            continue
        if _DEFINE_END_RE.match(line):
            in_fn = False
            continue
        stripped = line.strip()
        if not stripped or stripped.startswith(";") or _LABEL_RE.match(line):
            continue

        if "R1" in want:
            mut = _try_r1(lines, idx)
            if mut is not None:
                mutants.append(mut)
        if "R2" in want:
            mut = _try_r2(lines, idx, air_text)
            if mut is not None:
                mutants.append(mut)
        if "R3" in want:
            mut = _try_r3(lines, idx)
            if mut is not None:
                mutants.append(mut)
        if "R4" in want:
            mut = _try_r4(lines, idx)
            if mut is not None:
                mutants.append(mut)
        if "R5" in want:
            mut = _try_r5(lines, idx)
            if mut is not None:
                mutants.append(mut)

    return mutants


def run_mutation_campaign(
    air_text: str,
    dispatch: Any | None = None,
    *,
    classes: Sequence[str] | None = None,
    spec_path: str | Path | None = None,
    use_stageb: bool = True,
    use_prove: bool = False,
    prove_timeout: int = 30,
    prove_samples: int = 8,
    max_mutants: int | None = None,
) -> CampaignResult:
    """Evaluate generated LARK R1-R5 mutants with `airlean.lean.stageb` and/or `airlean.checks.prove`."""
    from airlean.checks import prove as prove_mod
    from airlean.dispatch import CONFIRMED, DEFINITE
    from airlean.lean import stageb as leanstageb

    want = _normalize_classes(classes)
    mutants = generate_mutants(air_text, classes=want)
    if max_mutants is not None:
        mutants = mutants[: max(0, int(max_mutants))]

    by_class: dict[str, dict[str, int]] = {
        c: {"total": 0, "killed": 0, "survived": 0, "unsupported": 0} for c in want
    }
    outcomes: list[MutantOutcome] = []

    with tempfile.TemporaryDirectory(prefix="airlean-kmut-") as tmp:
        tmp_dir = Path(tmp)
        for i, mut in enumerate(mutants):
            ll_path = tmp_dir / f"m{i}_{mut.kind}_L{mut.line}.ll"
            ll_path.write_text(mut.air_text, encoding="utf-8")

            status = "survived"
            killed = False
            findings_ser: list[dict[str, Any]] = []
            prove_status: str | None = None
            unsupported: str | None = None

            if use_stageb and dispatch is not None:
                res = leanstageb.run_dispatch(str(ll_path), dispatch)
                if res.unsupported is not None:
                    unsupported = str(res.unsupported)
                findings_ser = [
                    {
                        "kind": f.kind,
                        "tier": f.tier,
                        "line": f.line,
                        "rule": f.details.get("rule"),
                        "message": f.message,
                    }
                    for f in res.findings
                ]
                if any(f.tier in (DEFINITE, CONFIRMED) for f in res.findings):
                    killed = True
                    status = "killed-stageb"

            if not killed and (use_prove or spec_path is not None) and spec_path is not None:
                doc = prove_mod.prove(
                    ll_path,
                    Path(spec_path),
                    timeout=prove_timeout,
                    samples=prove_samples,
                )
                prove_status = str(doc.get("status", "unknown"))
                if prove_status == "refuted":
                    killed = True
                    status = "killed-prove"

            if not killed and unsupported is not None:
                status = "unsupported"

            bucket = by_class[mut.kind]
            bucket["total"] += 1
            if killed:
                bucket["killed"] += 1
            elif status == "unsupported":
                bucket["unsupported"] += 1
            else:
                bucket["survived"] += 1

            outcomes.append(
                MutantOutcome(
                    mutant_id=mut.mutant_id,
                    kind=mut.kind,
                    line=mut.line,
                    description=mut.description,
                    status=status,
                    killed=killed,
                    findings=tuple(findings_ser),
                    prove_status=prove_status,
                    unsupported=unsupported,
                )
            )

    total = len(outcomes)
    killed_n = sum(1 for o in outcomes if o.killed)
    unsupported_n = sum(1 for o in outcomes if o.status == "unsupported")
    survived_n = total - killed_n - unsupported_n
    return CampaignResult(
        total=total,
        killed=killed_n,
        survived=survived_n,
        unsupported=unsupported_n,
        by_class=by_class,
        outcomes=tuple(outcomes),
    )


def _read_air_file(path: Path) -> str:
    raw = path.read_bytes()
    if path.suffix.lower() == ".gz":
        return gzip.decompress(raw).decode("utf-8")
    return raw.decode("utf-8")


def _load_corpus_case(case_id: str) -> tuple[str, Any]:
    import numpy as np

    from airlean.dispatch import BufferBinding, Dispatch

    corpus_dir = REPO_ROOT / "tests" / "data" / "ml_kernel_corpus"
    manifest = json.loads((corpus_dir / "manifest.json").read_text(encoding="utf-8"))
    case = next((c for c in manifest["cases"] if c["id"] == case_id), None)
    if case is None:
        raise SystemExit(f"unknown corpus case: {case_id}")

    dtypes = {
        "f32": np.float32,
        "f16": np.float16,
        "i32": np.int32,
        "u32": np.uint32,
        "i8": np.int8,
        "u8": np.uint8,
    }
    buffers = []
    for spec in case["buffers"]:
        dt = np.dtype(dtypes[spec["dtype"]])
        length = int(spec["length"])
        count = length // dt.itemsize
        fill = spec["fill"]
        if isinstance(fill, list):
            arr = np.asarray(fill, dtype=dt)
        elif fill == "arange":
            arr = np.arange(count, dtype=dt)
        elif fill == "ramp":
            arr = ((np.arange(count, dtype=np.float32) + 1.0) * 0.25).astype(dt)
        else:
            arr = np.full(count, fill, dtype=dt)
        buffers.append(BufferBinding(index=int(spec["index"]), length=length, data=arr.tobytes(), data_valid=True))

    tgmem = {str(k): int(v) for k, v in (case.get("tgmem") or {}).items()}
    dispatch = Dispatch(
        kernel=case["kernel"],
        dispatch_kind=case["dispatch_kind"],
        grid=tuple(int(x) for x in case["grid"]),
        threads_per_threadgroup=tuple(int(x) for x in case["threadgroup"]),
        threadgroup_memory=tgmem,
        buffers=buffers,
        origin=f"kernel-mutants:{case['id']}",
    )
    air_text = _read_air_file(corpus_dir / case["file"])
    return air_text, dispatch


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="LARK R1-R5 single-site AIR kernel mutation harness")
    parser.add_argument("air_path", nargs="?", help="Path to .ll or .ll.gz AIR file")
    parser.add_argument("--corpus-case", help="Run against a case ID from tests/data/ml_kernel_corpus/manifest.json")
    parser.add_argument("--classes", default=",".join(MUTANT_CLASSES), help="Comma-separated subset of R1,R2,R3,R4,R5")
    parser.add_argument("--spec", help="Optional .spec file to evaluate surviving mutants with `airlean prove`")
    parser.add_argument("--list", action="store_true", help="List generated mutants without running evaluators")
    parser.add_argument("--max-mutants", type=int, default=None, help="Maximum number of mutants to evaluate")
    parser.add_argument("--json", action="store_true", help="Emit machine-readable JSON summary")
    args = parser.parse_args(argv)

    classes = tuple(c.strip() for c in args.classes.split(",") if c.strip())
    dispatch = None
    if args.corpus_case:
        air_text, dispatch = _load_corpus_case(args.corpus_case)
    elif args.air_path:
        air_text = _read_air_file(Path(args.air_path))
    else:
        parser.error("provide either an air_path or --corpus-case")

    if args.list:
        mutants = generate_mutants(air_text, classes=classes)
        if args.max_mutants is not None:
            mutants = mutants[: max(0, args.max_mutants)]
        if args.json:
            print(json.dumps([asdict(m) for m in mutants], indent=2))
        else:
            for m in mutants:
                print(f"{m.mutant_id}: {m.description}")
        return 0

    res = run_mutation_campaign(
        air_text,
        dispatch=dispatch,
        classes=classes,
        spec_path=args.spec,
        use_stageb=dispatch is not None,
        use_prove=args.spec is not None,
        max_mutants=args.max_mutants,
    )
    if args.json:
        print(json.dumps(asdict(res), indent=2))
    else:
        print(f"Mutants: total={res.total} killed={res.killed} survived={res.survived} unsupported={res.unsupported}")
        for cls_name, stats in res.by_class.items():
            print(
                f"  {cls_name}: total={stats['total']} killed={stats['killed']} "
                f"survived={stats['survived']} unsupported={stats['unsupported']}"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
