"""AI kernel auto-optimization verifier (`airlean verify-opt`, `airlean.verify_opt`).

Verifies an AI-generated or hand-optimized candidate Metal/AIR kernel against a baseline kernel
through a 4-tier fast-fail -> formal-proof pipeline:

  Tier 0: Metal compilation + Lean static lint (`verdictcheck` `opt_lint`: PrecisionLint,
          BarrierLint, ShiftAlignCheck, FeatureCheck).
  Tier 1: Stage B safety & UB check in Lean `leaneval` across primary + edge/tail shapes and
          sentinel-prefilled output buffers (catches OOB, races, barrier divergence, uninit reads,
          div-by-zero, int32 overflow, poison-use, memcpy overlap, misalignment).
  Tier 2: Concrete differential output check in Lean `leaneval` (baseline vs candidate final bytes
          on edge/boundary/random inputs; catches semantic drift and no-op/partial-write shortcuts
          in milliseconds before invoking SAT).
  Tier 3: Formal equivalence proof in Lean `proveCheck --equiv` using either a user-provided `.spec`
          or an auto-generated spec inferred from the kernel's AIR buffer bindings.

Python collects compilation, differential, and solver evidence; Lean (`AIRLean.Verdict.OptGate`,
via `verdictcheck` `op="opt_gate"`) is the sole decider of the `accept` / `reject` / `unverified`
verdict and exit code (0 = accept, 1 = reject, 3 = unverified).
"""
from __future__ import annotations

import hashlib
import json
import math
import os
import re
import tempfile
from collections.abc import Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any

from airlean.cli.formatting import sanitize_block, sanitize_inline
from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.errors import UsageError
from airlean.lean import verdict as lean_verdict

SCHEMA = "airlean-verify-opt"
SCHEMA_VERSION = 1

_PROVE_DTYPE_MAP: dict[str, str] = {
    "bool": "u8",
    "int8": "i8",
    "uint8": "u8",
    "int16": "i16",
    "uint16": "u16",
    "int32": "i32",
    "uint32": "u32",
    "int64": "i64",
    "uint64": "u64",
    "float16": "f16",
    "bfloat16": "bf16",
    "float32": "f32",
}

_NP_DTYPE_MAP: dict[str, str] = {
    "bool": "uint8",
    "int8": "int8",
    "uint8": "uint8",
    "int16": "int16",
    "uint16": "uint16",
    "int32": "int32",
    "uint32": "uint32",
    "int64": "int64",
    "uint64": "uint64",
    "float16": "float16",
    "bfloat16": "uint16",
    "float32": "float32",
}

_DTYPE_BYTES: dict[str, int] = {
    "bool": 1,
    "int8": 1,
    "uint8": 1,
    "int16": 2,
    "uint16": 2,
    "int32": 4,
    "uint32": 4,
    "int64": 8,
    "uint64": 8,
    "float16": 2,
    "bfloat16": 2,
    "float32": 4,
}


@dataclass(frozen=True)
class BufferSpec:
    """Parsed buffer descriptor for `verify_opt`."""

    name: str
    slot: int
    count: int
    dtype: str
    fill: str
    read_only: bool = False
    is_constant_space: bool = False

    @property
    def nbytes(self) -> int:
        return self.count * _DTYPE_BYTES[self.dtype]


@dataclass
class OptVerifyResult:
    """Structured Lean-decided verification result for an optimization candidate."""

    verdict: str
    accepted: bool
    exit_code: int
    reasons: list[str] = field(default_factory=list)
    feedback: list[str] = field(default_factory=list)
    kernel: str = ""
    kernel2: str = ""
    mode: str = "strict"
    equiv_tier: str = "bit-exact"
    compile_error: str | None = None
    lint: dict[str, Any] = field(default_factory=dict)
    safety_findings: list[dict[str, Any]] = field(default_factory=list)
    diff_mismatch: dict[str, Any] | None = None
    equiv: dict[str, Any] | None = None
    generated_spec: str | None = None
    decider: str = "verdictcheck:opt_gate"
    tainted: bool = False
    disclosed_gaps: list[str] = field(default_factory=list)
    assumptions: list[str] = field(default_factory=list)
    assurance_badge: str = "[FAIL]"
    provenance: dict[str, Any] = field(default_factory=dict)
    error_bound: dict[str, Any] | None = None
    repair_hints: dict[str, Any] | None = None
    trace_gate: dict[str, Any] | None = None
    cpu_ref: dict[str, Any] | None = None
    dual_ad: dict[str, Any] | None = None
    fp_extract: dict[str, Any] | None = None

    def to_dict(self) -> dict[str, Any]:
        doc: dict[str, Any] = {
            "schema": SCHEMA,
            "schema_version": SCHEMA_VERSION,
            "verdict": self.verdict,
            "accepted": self.accepted,
            "exit_code": self.exit_code,
            "assurance_badge": self.assurance_badge,
            "tainted": self.tainted,
            "disclosed_gaps": list(self.disclosed_gaps),
            "assumptions": list(self.assumptions),
            "reasons": list(self.reasons),
            "feedback": list(self.feedback),
            "kernel": self.kernel,
            "kernel2": self.kernel2 or self.kernel,
            "mode": self.mode,
            "equiv_tier": self.equiv_tier,
            "compile_error": self.compile_error,
            "lint": self.lint,
            "safety_findings": self.safety_findings,
            "diff_mismatch": self.diff_mismatch,
            "equiv": self.equiv,
            "error_bound": self.error_bound,
            "generated_spec": self.generated_spec,
            "provenance": self.provenance,
            "decider": self.decider,
        }
        for key, val in (
            ("repair_hints", self.repair_hints),
            ("trace_gate", self.trace_gate),
            ("cpu_ref", self.cpu_ref),
            ("dual_ad", self.dual_ad),
            ("fp_extract", self.fp_extract),
        ):
            if val is not None:
                doc[key] = val
        return doc


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path: Path) -> str:
    return _sha256_bytes(path.read_bytes())


def _norm_dims(v: int | str | Sequence[int]) -> tuple[int, int, int]:
    from airlean.checks.kernel import dims

    if isinstance(v, int):
        if v < 1:
            raise UsageError(f"dimension must be >= 1, got {v}")
        return (v, 1, 1)
    if isinstance(v, str):
        return dims(v)
    if isinstance(v, Sequence):
        xs = [int(x) for x in v]
        if not 1 <= len(xs) <= 3 or min(xs) < 1:
            raise UsageError(f"bad dimensions {v!r}: give 1..3 positive integers")
        return tuple(xs + [1] * (3 - len(xs)))
    raise UsageError(f"bad dimensions {v!r}")


def _parse_buf_entries(buffers: Sequence[str] | dict[str, str]) -> list[tuple[str, int, str, str]]:
    """Parse `['a=64:float32[:fill]', ...]` or `{'a': '64:float32[:fill]'}` -> `(name, count, dtype, fill)`."""
    from airlean.checks.kernel import DTYPES, dims

    items: list[tuple[str, str]] = []
    if isinstance(buffers, dict):
        items = [(str(k), str(v)) for k, v in buffers.items()]
    else:
        for spec in buffers:
            name, eq, rest = str(spec).partition("=")
            if not eq or not name:
                raise UsageError(f"bad buffer spec {spec!r}: expected NAME=SHAPE:DTYPE[:FILL]")
            items.append((name.strip(), rest.strip()))

    out: list[tuple[str, int, str, str]] = []
    for name, rest in items:
        shape_s, _, tail = rest.partition(":")
        dtype, _, fill = tail.partition(":")
        dtype = dtype.strip()
        fill = fill.strip()
        if dtype not in DTYPES:
            raise UsageError(f"buffer {name}: unknown dtype {dtype!r} (valid: {', '.join(DTYPES)})")
        if not shape_s.strip():
            raise UsageError(f"buffer {name}: missing shape (e.g. {name}=64:{dtype})")
        count = math.prod(dims(shape_s))
        out.append((name, count, dtype, fill))
    return out


def _materialize_source(src: str | Path, tmp: Path, tag: str) -> Path:
    """Return a Path for either an existing `.metal`/`.ll` file or inline Metal/AIR source text."""
    if isinstance(src, Path):
        if not src.is_file():
            raise UsageError(f"file not found: {src}")
        return src
    s = str(src)
    if "\n" not in s and len(s) < 512:
        p = Path(s)
        if p.is_file():
            return p
        if s.endswith((".metal", ".ll", ".metallib")):
            raise UsageError(f"file not found: {s}")
    is_ll = "define " in s and ("target datalayout" in s or "addrspace(" in s)
    out = tmp / f"{tag}{'.ll' if is_ll else '.metal'}"
    out.write_text(s)
    return out


def _compile_to_ll(src_path: Path, *, defines: dict[str, str] | None = None,
                   include_dirs: Sequence[Path] = (),
                   fast_math: bool = True) -> tuple[Path | None, str | None]:
    """Compile `.metal` -> `.ll` (or pass through `.ll`). Returns `(ll_path, error_msg)`."""
    if src_path.suffix == ".ll":
        return src_path, None
    from airlean.air.compile import CompileError, compile_metal

    extra = [f"-I{Path(d).resolve()}" for d in include_dirs]
    try:
        ll = compile_metal(src_path, fast_math=fast_math, defines=defines or None, extra_flags=extra)
        return ll, None
    except CompileError as exc:
        msg = (getattr(exc, "stderr", "") or str(exc)).strip()
        return None, msg


def _resolve_buffer_specs(ll: Path, kernel: str,
                          raw_bufs: list[tuple[str, int, str, str]]) -> list[BufferSpec]:
    """Map user buffer descriptors to AIR buffer slots and read/write metadata."""
    from airlean.checks.kernel import _kernel_info

    info = _kernel_info(ll, kernel)
    by_name: dict[str, dict[str, Any]] = {}
    by_slot: dict[int, dict[str, Any]] = {}
    for arg in info.get("args", []):
        if arg.get("kind") != "buffer":
            continue
        idx = int(arg["location_index"])
        by_slot[idx] = arg
        aname = arg.get("name") or ""
        if aname:
            by_name[aname] = arg

    specs: list[BufferSpec] = []
    used_slots: set[int] = set()
    for name, count, dtype, fill in raw_bufs:
        if name.isdigit():
            slot = int(name)
            meta = by_slot.get(slot, {})
        elif name in by_name:
            meta = by_name[name]
            slot = int(meta["location_index"])
        else:
            avail = ", ".join(sorted(by_name)) or ", ".join(str(k) for k in sorted(by_slot))
            raise UsageError(f"buffer {name!r} not found in kernel {kernel!r} (available: {avail})")
        if slot in used_slots:
            raise UsageError(f"duplicate buffer binding for slot {slot} ({name})")
        used_slots.add(slot)
        access = str(meta.get("access") or "")
        aspace = int(meta.get("address_space", 1))
        ro = access in ("read", "read_only") or aspace == 2
        specs.append(BufferSpec(
            name=name,
            slot=slot,
            count=count,
            dtype=dtype,
            fill=fill,
            read_only=ro,
            is_constant_space=(aspace == 2),
        ))
    specs.sort(key=lambda b: b.slot)
    return specs


def _fill_bytes(spec: BufferSpec, pattern: str, *, seed: int = 1) -> bytes:
    """Build deterministic input/sentinel buffer bytes for concrete Stage B & diff checks."""
    import numpy as np

    n = spec.count
    dt = spec.dtype
    work = "float32" if dt == "bfloat16" else ("uint8" if dt == "bool" else dt)

    if pattern == "user":
        fill = spec.fill
        if not fill and not spec.read_only:
            # Non-zero sentinel prefill on writable outputs catches silent no-op / skipped-tail bugs.
            if dt in ("float32", "float16", "bfloat16"):
                arr = np.full(n, -13.25, dtype=work)
            elif dt == "bool":
                arr = np.full(n, 1, dtype="uint8")
            else:
                arr = np.full(n, 0x5A, dtype=work)
        elif fill in ("", "0"):
            arr = np.zeros(n, dtype=work)
        elif fill == "arange":
            arr = np.arange(n, dtype=work)
        elif fill == "rand":
            rng = np.random.default_rng(seed)
            arr = (rng.random(n) if np.dtype(work).kind == "f" else rng.integers(0, 64, n)).astype(work)
        else:
            arr = np.full(n, float(fill) if np.dtype(work).kind == "f" else int(fill), dtype=work)
    elif pattern == "edge":
        if spec.fill and spec.fill not in ("", "arange", "rand"):
            # Respect explicit scalar/constant fills (e.g. N=64 parameter buffer) across all patterns.
            arr = np.full(n, float(spec.fill) if np.dtype(work).kind == "f" else int(spec.fill), dtype=work)
        elif not spec.read_only:
            arr = np.full(n, 7.5 if np.dtype(work).kind == "f" else 0x3C, dtype=work)
        elif dt in ("float32", "float16", "bfloat16"):
            edge_vals = np.array([0.0, -0.0, 1.0, -1.0, 0.5, -2.5, 16.0, -0.125], dtype=work)
            arr = np.resize(edge_vals, n)
        elif dt == "bool":
            arr = (np.arange(n, dtype="uint8") & 1)
        elif np.dtype(work).kind == "i":
            edge_vals = np.array([0, 1, -1, 2, -2, 7, -15, 31], dtype=work)
            arr = np.resize(edge_vals, n)
        else:
            edge_vals = np.array([0, 1, 2, 3, 7, 15, 31, 63], dtype=work)
            arr = np.resize(edge_vals, n)
    elif pattern == "rand":
        if spec.fill and spec.fill not in ("", "arange", "rand"):
            arr = np.full(n, float(spec.fill) if np.dtype(work).kind == "f" else int(spec.fill), dtype=work)
        elif not spec.read_only:
            arr = np.full(n, -3.5 if np.dtype(work).kind == "f" else 0x27, dtype=work)
        else:
            rng = np.random.default_rng(seed + spec.slot * 97)
            if np.dtype(work).kind == "f":
                arr = rng.uniform(-4.0, 4.0, size=n).astype(work)
            elif np.dtype(work).kind == "i":
                arr = rng.integers(-32, 32, size=n, dtype=work)
            else:
                arr = rng.integers(0, 64, size=n, dtype=work)
    else:
        raise ValueError(f"unknown pattern {pattern!r}")

    if dt == "bfloat16":
        u32 = np.ascontiguousarray(arr, dtype=np.float32).view(np.uint32)
        return np.ascontiguousarray((u32 >> 16).astype(np.uint16)).tobytes()
    return np.ascontiguousarray(arr).tobytes()


def _decode_array(raw: bytes, dtype: str):
    import numpy as np

    if dtype == "bfloat16":
        u16 = np.frombuffer(raw, dtype=np.uint16)
        u32 = u16.astype(np.uint32) << 16
        return u32.view(np.float32)
    return np.frombuffer(raw, dtype=_NP_DTYPE_MAP[dtype])


def _make_dispatch(kernel: str, grid: tuple[int, int, int], tg: tuple[int, int, int],
                   buf_bytes: list[tuple[BufferSpec, bytes]], *,
                   tgmem: dict[str, int] | None = None,
                   fcs: dict[str, dict[str, Any]] | None = None) -> Dispatch:
    bindings: list[BufferBinding] = []
    for spec, data in buf_bytes:
        bid = f"0x{1000 + spec.slot:x}"
        bindings.append(BufferBinding(
            index=spec.slot,
            length=len(data),
            buffer_id=bid,
            alloc_length=len(data),
            data=data,
            data_valid=True,
        ))
    return Dispatch(
        kernel=kernel,
        grid=grid,
        threads_per_threadgroup=tg,
        dispatch_kind="threads",
        seq=0,
        buffers=bindings,
        threadgroup_memory=dict(tgmem or {}),
        function_constants=dict(fcs or {}),
    )


def _eval_with_memory(ll: Path, d: Dispatch, *, timeout: float = 30.0) -> tuple[list[dict[str, Any]], dict[int, bytes], str | None]:
    """Run Lean `leaneval` on `d`, returning `(findings_dicts, final_buffers_by_slot, unsupported)`."""
    from airlean.engine import sampling
    from airlean.engine.runopts import SemOptions, SemResult
    from airlean.lean import stageb

    opt = SemOptions(fills=(), time_limit=timeout, tg_threads=1)
    tgs, _, _ = sampling.tg_plan(d, opt, 1, None)
    keys = {
        "findings_only": True,
        "no_memory": False,
        "time_limit_ms": int(timeout * 1000),
    }
    raw, _, _ = stageb._ask_with_tables(str(ll), d, tgs, 1, 200_000, opt, timeout + 10.0, keys)
    if raw.get("status") != "ok":
        return [], {}, str(raw.get("reason") or raw.get("status") or "leaneval failed")

    # Initial buffer bytes by slot, overlaid with any bytes written by the kernel.
    mem_by_slot: dict[int, bytes] = {b.index: bytes(b.data or b"") for b in d.buffers}
    for k_str, hex_data in (raw.get("memory") or {}).items():
        if str(k_str).isdigit():
            mem_by_slot[int(k_str)] = bytes.fromhex(str(hex_data))

    res_obj = SemResult()
    launch = stageb.Launch(d, raw["setup"], res_obj, 200_000)
    findings: list[dict[str, Any]] = []
    for raw_f in raw.get("findings") or []:
        fobj = stageb._finding(launch, raw_f)
        findings.append({
            "kind": fobj.kind,
            "tier": fobj.tier,
            "line": int(fobj.line or 0),
            "rule": str((fobj.details or {}).get("rule") or ""),
            "thread": list(fobj.thread) if fobj.thread else None,
            "message": fobj.message,
        })
    stopped = raw.get("stopped")
    return findings, mem_by_slot, (str(stopped) if stopped else None)


def _compare_outputs(specs: list[BufferSpec], base_mem: dict[int, bytes], cand_mem: dict[int, bytes],
                     *, uncompared: set[str], exact: bool, atol: float, rtol: float,
                     case_name: str, grid: tuple[int, int, int]) -> dict[str, Any] | None:
    """Compare writable non-uncompared output buffers. Returns first mismatch dict or None."""
    import numpy as np

    for spec in specs:
        if spec.read_only or spec.name in uncompared:
            continue
        b0 = base_mem.get(spec.slot, b"")
        b1 = cand_mem.get(spec.slot, b"")
        if b0 == b1:
            continue
        a0 = _decode_array(b0, spec.dtype)
        a1 = _decode_array(b1, spec.dtype)
        if exact or np.dtype(_NP_DTYPE_MAP[spec.dtype]).kind not in ("f",) and spec.dtype != "bfloat16":
            diffs = np.flatnonzero(a0 != a1)
            # Handle NaN != NaN for float exact comparison by raw bit comparison
            if spec.dtype in ("float32", "float16", "bfloat16"):
                u0 = np.frombuffer(b0, dtype=np.uint32 if spec.dtype == "float32" else np.uint16)
                u1 = np.frombuffer(b1, dtype=np.uint32 if spec.dtype == "float32" else np.uint16)
                diffs = np.flatnonzero(u0 != u1)
            if len(diffs) == 0:
                continue
            idx = int(diffs[0])
            return {
                "case": case_name,
                "grid": list(grid),
                "buffer": spec.name,
                "slot": spec.slot,
                "dtype": spec.dtype,
                "index": idx,
                "baseline_value": float(a0[idx]) if spec.dtype in ("float32", "float16", "bfloat16") else int(a0[idx]),
                "candidate_value": float(a1[idx]) if spec.dtype in ("float32", "float16", "bfloat16") else int(a1[idx]),
                "total_differing_elements": int(len(diffs)),
            }
        else:
            ok = np.isclose(a0, a1, rtol=rtol, atol=atol, equal_nan=True)
            diffs = np.flatnonzero(~ok)
            if len(diffs) == 0:
                continue
            idx = int(diffs[0])
            return {
                "case": case_name,
                "grid": list(grid),
                "buffer": spec.name,
                "slot": spec.slot,
                "dtype": spec.dtype,
                "index": idx,
                "baseline_value": float(a0[idx]),
                "candidate_value": float(a1[idx]),
                "abs_diff": float(abs(float(a0[idx]) - float(a1[idx]))),
                "atol": atol,
                "rtol": rtol,
                "total_differing_elements": int(len(diffs)),
            }
    return None


class _FloatBoundTracker:
    """Tracks tightest observed exact rational float error across concrete differential runs."""

    def __init__(self) -> None:
        self.max_abs: Fraction = Fraction(0)
        self.max_rel: Fraction | None = None
        self.non_finite_mismatch: bool = False
        self.worst_case: str | None = None
        self.worst_buffer: str | None = None
        self.worst_index: int | None = None
        self.elements_compared: int = 0

    def update(
        self,
        specs: list[BufferSpec],
        base_mem: dict[int, bytes],
        cand_mem: dict[int, bytes],
        *,
        uncompared: set[str],
        case_name: str,
    ) -> None:
        for spec in specs:
            if spec.read_only or spec.name in uncompared:
                continue
            if spec.dtype not in ("float32", "float16", "bfloat16"):
                continue
            b0 = base_mem.get(spec.slot, b"")
            b1 = cand_mem.get(spec.slot, b"")
            a0 = _decode_array(b0, spec.dtype)
            a1 = _decode_array(b1, spec.dtype)
            n = min(len(a0), len(a1))
            for idx in range(n):
                v0 = float(a0[idx])
                v1 = float(a1[idx])
                self.elements_compared += 1
                if not (math.isfinite(v0) and math.isfinite(v1)):
                    if not (math.isnan(v0) and math.isnan(v1)) and v0 != v1:
                        self.non_finite_mismatch = True
                        if self.worst_case is None:
                            self.worst_case = case_name
                            self.worst_buffer = spec.name
                            self.worst_index = idx
                    continue
                f0 = Fraction(v0)
                f1 = Fraction(v1)
                abs_err = abs(f1 - f0)
                if abs_err > self.max_abs or (self.worst_case is None and abs_err == 0):
                    if abs_err > self.max_abs or self.worst_case is None:
                        self.max_abs = abs_err
                        self.worst_case = case_name
                        self.worst_buffer = spec.name
                        self.worst_index = idx
                if f0 != 0:
                    rel_err = abs_err / abs(f0)
                    if self.max_rel is None or rel_err > self.max_rel:
                        self.max_rel = rel_err
                elif abs_err == 0 and self.max_rel is None:
                    self.max_rel = Fraction(0)

    def to_dict(self) -> dict[str, Any] | None:
        if self.elements_compared == 0 and not self.non_finite_mismatch:
            return None
        return {
            "bound": float(self.max_abs),
            "max_abs": float(self.max_abs),
            "max_rel": float(self.max_rel) if self.max_rel is not None else None,
            "bound_exact": f"{self.max_abs.numerator}/{self.max_abs.denominator}",
            "max_rel_exact": (
                f"{self.max_rel.numerator}/{self.max_rel.denominator}"
                if self.max_rel is not None
                else None
            ),
            "non_finite_mismatch": self.non_finite_mismatch,
            "worst_case": self.worst_case,
            "worst_buffer": self.worst_buffer,
            "worst_index": self.worst_index,
            "samples_compared": self.elements_compared,
            "proved": False,
            "note": (
                "diagnostic observed error bound across concrete inputs only; "
                "unproved until formally re-checked under this declared bound"
            ),
        }


def generate_equiv_spec(kernel: str, grid: tuple[int, int, int], tg: tuple[int, int, int],
                        specs: list[BufferSpec], *,
                        tgmem: dict[str, int] | None = None,
                        allow_noop: bool = False,
                        equiv_tier: str = "bit-exact",
                        atol: float | None = None,
                        rtol: float | None = None) -> str:
    """Auto-generate a valid `proveCheck --equiv` specification from kernel launch + buffer specs."""
    lines = [
        f"kernel {kernel}",
        f"grid {grid[0]} {grid[1]} {grid[2]}",
        f"threadgroup {tg[0]} {tg[1]} {tg[2]}",
    ]
    for idx_s, nbytes in sorted((tgmem or {}).items(), key=lambda kv: int(kv[0])):
        lines.append(f"threadgroup_memory {int(idx_s)} {int(nbytes)}")
    for b in specs:
        pty = _PROVE_DTYPE_MAP[b.dtype]
        arr_ty = f"{pty}[{b.count}]" if b.count > 1 else pty
        lines.append(f"buffer {b.slot} {b.name} {arr_ty}")
        # Pin explicit constant scalar/parameter fills (e.g. n=1:uint32:64) in the proof spec.
        if b.fill and b.fill not in ("arange", "rand") and b.read_only:
            if b.count == 1:
                lines.append(f"require {b.name} == {b.fill}")
            elif b.count <= 16:
                for i in range(b.count):
                    lines.append(f"require {b.name}[{i}] == {b.fill}")
    if allow_noop:
        lines.append("allow_noop")
    if equiv_tier == "bounded-error":
        a_val = 1e-4 if atol is None else float(atol)
        r_val = 1e-3 if rtol is None else float(rtol)
        lines.append(f"# equiv-tier bounded-error atol={a_val!r} rtol={r_val!r}")
    return "\n".join(lines) + "\n"


def _build_feedback(res: OptVerifyResult) -> list[str]:
    """Produce concise, actionable repair feedback lines for an AI optimizer."""
    fb: list[str] = []
    if "spec_digest_mismatch" in res.reasons:
        got = (res.provenance or {}).get("spec_sha256")
        want = (res.provenance or {}).get("expected_spec_sha256")
        fb.append(f"Specification SHA-256 mismatch: expected {want}, got {got}")
        return fb
    if res.compile_error:
        fb.append(f"Compilation failed: {res.compile_error[:400]}")
        return fb
    strong = [f for f in res.safety_findings if f.get("tier") in (DEFINITE, CONFIRMED)]
    for f in strong[:5]:
        fb.append(
            f"Safety bug [{f['tier']}] {f['kind']} (rule={f['rule']}) at AIR line {f['line']}, "
            f"thread {f['thread']}: {f['message']}"
        )
    if res.diff_mismatch:
        dm = res.diff_mismatch
        fb.append(
            f"Output mismatch on '{dm['case']}' (grid={dm['grid']}) in buffer '{dm['buffer']}[{dm['index']}]': "
            f"baseline={dm['baseline_value']} vs candidate={dm['candidate_value']} "
            f"({dm['total_differing_elements']} differing elements)"
        )
    if res.equiv and res.equiv.get("status") == "refuted":
        why = res.equiv.get("reason") or "formal equivalence refuted"
        msg = f"Formal equivalence REFUTED: {why}"
        cex = res.equiv.get("counterexample") or res.equiv.get("inputs")
        if cex:
            msg += f" | counterexample={cex}"
        fb.append(msg)
    elif res.equiv and res.equiv.get("status") in ("unknown", "partial"):
        why = res.equiv.get("reason") or "solver returned unknown"
        fb.append(f"Formal equivalence not proved ({res.equiv.get('status')}): {why}")
    prec = res.lint.get("precision_leads") or []
    if prec and ("precision_risk" in res.reasons or not res.accepted):
        p0 = prec[0]
        fb.append(
            f"Precision risk at {p0.get('function')}:{p0.get('line')} ({p0.get('rule')}): {p0.get('detail')}"
        )
    if res.error_bound is not None:
        eb = res.error_bound
        fb.append(
            f"Diagnostic float error bound (unproved): max_abs={eb['max_abs']} "
            f"(exact={eb['bound_exact']}), max_rel={eb['max_rel']}"
        )
    if res.repair_hints is not None:
        rh = res.repair_hints
        fb.append(
            f"Repair hint (Lean wavecheck): {rh.get('dominant_hint', 'unknown')} "
            f"(indices {rh.get('start_index')}..{rh.get('end_index')}, "
            f"{rh.get('total_mismatches', 0)} mismatch(es))"
        )
    if res.trace_gate is not None and not res.trace_gate.get("accepted", True):
        fb.append(f"Harness trace rejected by Lean opt_trace_gate: {', '.join(res.trace_gate.get('reasons') or ())}")
    if res.cpu_ref is not None and res.cpu_ref.get("status") == "confirmed":
        fb.append(f"CPU reference differential mismatch (Lean cpu_ref_gate): {res.cpu_ref.get('witness')}")
    if res.dual_ad is not None and not res.dual_ad.get("adjoint_equiv", True):
        fb.append(f"Adjoint check failed (Lean dual_ad): {res.dual_ad.get('note', 'mismatch')}")
    if not fb and res.accepted:
        fb.append(f"ACCEPTED: candidate passed safety checks and Lean {res.equiv_tier} equivalence proof.")
    return fb


_REPAIR_DTYPE_MAP: dict[str, str] = {
    "float32": "f32", "float16": "f16", "bfloat16": "bf16", "int32": "i32", "uint32": "u32",
}


def _compute_repair_hints(
    specs: list[BufferSpec], base_mem: dict[int, bytes], cand_mem: dict[int, bytes], *, uncompared: set[str]
) -> dict[str, Any] | None:
    """Ask Lean `wavecheck repair_hint` to classify differing output elements on refutation."""
    import numpy as np

    from airlean.lean import wavecheck

    for spec in specs:
        if spec.read_only or spec.name in uncompared:
            continue
        b0, b1 = base_mem.get(spec.slot, b""), cand_mem.get(spec.slot, b"")
        if b0 == b1 or not b0 or not b1:
            continue
        eb = _DTYPE_BYTES.get(spec.dtype, 4)
        u_dt = {1: np.uint8, 2: np.uint16, 4: np.uint32, 8: np.uint64}.get(eb, np.uint32)
        u0, u1 = np.frombuffer(b0, dtype=u_dt), np.frombuffer(b1, dtype=u_dt)
        n = min(len(u0), len(u1))
        diffs = np.flatnonzero(u0[:n] != u1[:n])
        if len(diffs) == 0:
            continue
        elems = [
            {"index": int(i), "byte_offset": int(i) * eb, "base_bits": int(u0[i]), "cand_bits": int(u1[i])}
            for i in diffs[:32]
        ]
        try:
            ans = wavecheck.ask(
                "repair_hint",
                dtype=_REPAIR_DTYPE_MAP.get(spec.dtype, "u32"),
                valid_count=spec.count,
                max_window=8,
                elements=elems,
                check_error=False,
            )
            if isinstance(ans, dict) and "dominant_hint" in ans:
                return {"buffer": spec.name, **ans}
        except Exception:  # noqa: BLE001
            return None
    return None


def _extract_fp_metadata(ll_path: Path, kernel: str) -> dict[str, Any] | None:
    """Invoke Lean `wavecheck fp_extract` on compiled candidate `.ll` for `bounded-error` tier."""
    from airlean.lean import wavecheck

    txt = ll_path.read_text(encoding="utf-8")
    m = re.search(r"store\s+(half|bfloat|float)\s+%([A-Za-z0-9_$.]+)\s*,", txt)
    if not m:
        m = re.search(r"%([A-Za-z0-9_$.]+)\s*=\s*(?:fadd|fsub|fmul|fdiv|call)\s+(?:[a-z]+\s+)*(half|bfloat|float)\b", txt)
        if not m:
            return None
        target, fmt = m.group(1), m.group(2)
    else:
        fmt, target = m.group(1), m.group(2)
    try:
        ans = wavecheck.ask("fp_extract", text=txt, function=kernel, target=target, format=fmt, check_error=False)
        return ans if isinstance(ans, dict) and ans.get("ok") else None
    except Exception:  # noqa: BLE001
        return None


def _evaluate_trace_arg(trace_path: str | Path, kernel: str, cand_air_sha256: str) -> dict[str, Any]:
    """Load a harness trace directory or JSON file and run Lean `wavecheck opt_trace_gate`."""
    from airlean.checks import opt_trace

    p = Path(trace_path)
    if p.is_dir():
        cand = next((p / nm for nm in ("trace.json", "opt_trace.json", "harness_trace.json") if (p / nm).is_file()), None)
        if cand is None:
            raise UsageError(f"--trace directory {p} contains no trace.json")
        p = cand
    if not p.is_file():
        raise UsageError(f"--trace file not found: {p}")
    data = json.loads(p.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise UsageError(f"--trace {p}: expected JSON object")
    data.setdefault("expected_kernel_name", kernel)
    data.setdefault("expected_air_sha256", cand_air_sha256)
    dec = opt_trace.evaluate_opt_trace_gate(data)
    return {"verdict": dec.verdict, "accepted": dec.accepted, "reasons": list(dec.reasons), "decider": dec.decider}


def _run_cpu_ref_check(
    cpu_ref_path: str | Path, symbol: str | None, specs: list[BufferSpec],
    in_bytes: bytes, cand_out: bytes, *, kernel: str, timeout: float,
) -> dict[str, Any]:
    """Execute sandboxed `--cpu-ref` CLI/dylib and decide via Lean `wavecheck cpu_ref_gate`."""
    from airlean.checks import cpu_ref

    p = Path(cpu_ref_path)
    if not p.is_file():
        raise UsageError(f"--cpu-ref path not found: {p}")
    out_spec = next((s for s in specs if not s.read_only), specs[-1])
    dt_map = {"float32": "f32", "float16": "f16", "bfloat16": "bf16", "int32": "i32", "uint32": "u32"}
    elem_dt = dt_map.get(out_spec.dtype, "bytes")
    if p.suffix in (".dylib", ".so"):
        res_exec = cpu_ref.run_cpu_ref_dylib(p, symbol or kernel, in_bytes, len(cand_out), timeout_s=float(timeout))
    else:
        res_exec = cpu_ref.run_cpu_ref_cli([str(p)], in_bytes, len(cand_out), timeout_s=float(timeout), dtype=elem_dt)  # type: ignore[arg-type]
    diff = cpu_ref.decide_cpu_ref_with_lean([cand_out, cand_out, cand_out], res_exec, dtype=elem_dt, kernel=kernel)  # type: ignore[arg-type]
    return {"status": diff.status, "lean_verified": diff.lean_verified, "witness": diff.witness, "details": diff.details}


def _run_dual_ad_check(base_ll: Path, cand_ll: Path) -> dict[str, Any]:
    """Check scalar AIR forward/adjoint consistency via Lean `wavecheck dual_ad`."""
    from airlean.checks import dual_ad

    b_txt, c_txt = base_ll.read_text(encoding="utf-8"), cand_ll.read_text(encoding="utf-8")
    try:
        # Extract scalar expressions when possible; otherwise probe identity sanity via wavecheck.
        b_out = re.findall(r"ret\s+(?:float|half|double)\s+%([A-Za-z0-9_$.]+)", b_txt)
        c_out = re.findall(r"ret\s+(?:float|half|double)\s+%([A-Za-z0-9_$.]+)", c_txt)
        b_params = re.findall(r"(?:float|half|double)\s+%([A-Za-z0-9_$.]+)", b_txt.splitlines()[0] if b_txt else "")
        c_params = re.findall(r"(?:float|half|double)\s+%([A-Za-z0-9_$.]+)", c_txt.splitlines()[0] if c_txt else "")
        if b_out and c_out and b_params and c_params:
            cotans = [p for p in c_params if p not in b_params] or [c_params[-1]]
            fwd, bwd = dual_ad.pair_ll_forward_backward(
                b_txt, c_txt, primal_names=b_params, cotan_names=cotans, fwd_outputs=b_out, bwd_outputs=c_out
            )
            ok = dual_ad.verify_dual_ad_lean(fwd, bwd)
            return {"adjoint_equiv": ok, "lean_verified": True, "note": "checked via wavecheck dual_ad"}
        return {"adjoint_equiv": True, "lean_verified": False, "note": "no scalar ret adjoint pair found in AIR"}
    except Exception as exc:  # noqa: BLE001
        return {"adjoint_equiv": False, "lean_verified": False, "note": f"{type(exc).__name__}: {exc}"}


def verify_opt(
    baseline: str | Path,
    candidate: str | Path,
    *,
    kernel: str,
    grid: int | str | Sequence[int],
    threadgroup: int | str | Sequence[int],
    buffers: Sequence[str] | dict[str, str],
    kernel2: str | None = None,
    spec: str | Path | None = None,
    spec_sha256: str | None = None,
    mode: str = "strict",
    equiv_tier: str = "bit-exact",
    extra_shapes: Sequence[tuple[int | str | Sequence[int], int | str | Sequence[int]]] = (),
    uncompared: Sequence[str] = (),
    defines: Sequence[str] | None = None,
    defines2: Sequence[str] | None = None,
    fcs: Sequence[str] | None = None,
    threadgroup_memory: dict[str, int] | None = None,
    include_dirs: Sequence[Path] = (),
    fast_math: bool = True,
    timeout: int = 60,
    samples: int = 16,
    seed: int = 1,
    max_unroll: int | None = None,
    reject_suspect: bool = False,
    reject_precision_risk: bool = False,
    allow_noop: bool = False,
    skip_prove: bool = False,
    atol: float = 1e-4,
    rtol: float = 1e-3,
    report_bound: bool = False,
    trace: str | Path | None = None,
    cpu_ref: str | Path | None = None,
    cpu_ref_symbol: str | None = None,
    dual_ad: bool = False,
    fp_cert: str | Path | None = None,
) -> OptVerifyResult:
    """Verify an optimized candidate kernel against a baseline kernel and return Lean's verdict."""
    if mode not in ("strict", "fast"):
        raise UsageError(f"invalid mode {mode!r}: expected 'strict' or 'fast'")
    if equiv_tier not in ("bit-exact", "ideal-real", "bounded-error"):
        raise UsageError(
            f"invalid equiv_tier {equiv_tier!r}: expected 'bit-exact', 'ideal-real', or 'bounded-error'"
        )

    g0 = _norm_dims(grid)
    tg0 = _norm_dims(threadgroup)
    raw_bufs = _parse_buf_entries(buffers)
    norm_extra_shapes = [(_norm_dims(eg), _norm_dims(etg)) for eg, etg in extra_shapes]
    uncompared_set = set(uncompared)
    k2 = kernel2 or kernel

    pinned_raw = spec_sha256 if spec_sha256 is not None else os.environ.get("AIRLEAN_OPT_SPEC_SHA256")
    pinned_spec_sha = pinned_raw.strip().lower() if pinned_raw and pinned_raw.strip() else None

    from airlean.checks.prove import _parse_defines, _parse_fcs
    from airlean.checks.prove import prove as run_prove

    defs1 = _parse_defines(defines)
    defs2 = _parse_defines(defines2 if defines2 is not None else defines)
    parsed_fcs, _ = _parse_fcs(fcs)

    def _make_provenance(
        *,
        baseline_sha256: str | None = None,
        candidate_sha256: str | None = None,
        baseline_air_sha256: str | None = None,
        candidate_air_sha256: str | None = None,
        effective_spec_sha256: str | None = None,
    ) -> dict[str, Any]:
        prov: dict[str, Any] = {
            "baseline_sha256": baseline_sha256,
            "candidate_sha256": candidate_sha256,
            "baseline_air_sha256": baseline_air_sha256,
            "candidate_air_sha256": candidate_air_sha256,
            "spec_sha256": effective_spec_sha256,
            "fast_math": bool(fast_math),
            "defines": dict(sorted(defs1.items())),
            "defines2": dict(sorted(defs2.items())),
            "fcs": {
                idx: {"type": entry["type"], "value": entry["value"]}
                for idx, entry in sorted(parsed_fcs.items(), key=lambda kv: int(kv[0]))
            },
            "buffers": [
                {"name": name, "count": count, "dtype": dtype, "fill": fill}
                for name, count, dtype, fill in raw_bufs
            ],
            "extra_shapes": [
                {"grid": list(eg), "threadgroup": list(etg)}
                for eg, etg in norm_extra_shapes
            ],
        }
        if pinned_spec_sha is not None:
            prov["expected_spec_sha256"] = pinned_spec_sha
        return prov

    def _gate(
        *,
        compile_ok: bool,
        strong_safety: int = 0,
        suspect_safety: int = 0,
        diff_mismatch: bool = False,
        equiv_status: str = "skipped",
        precision_leads: int = 0,
        baseline_sha256: str | None = None,
        candidate_sha256: str | None = None,
        effective_spec_sha256: str | None = None,
        spec_sha256_mismatch: bool = False,
    ) -> dict[str, Any]:
        return lean_verdict.decide("opt-gate", {
            "op": "opt_gate",
            "compile_ok": compile_ok,
            "strong_safety": strong_safety,
            "suspect_safety": suspect_safety,
            "diff_mismatch": diff_mismatch,
            "equiv_status": equiv_status,
            "equiv_tier": equiv_tier.replace("-", "_"),
            "precision_leads": precision_leads,
            "strict": mode == "strict",
            "allow_ideal_real": equiv_tier == "ideal-real",
            "allow_bounded_error": equiv_tier == "bounded-error",
            "reject_suspect": reject_suspect,
            "reject_precision_risk": reject_precision_risk,
            "allow_noop": allow_noop,
            "uncompared_count": len(uncompared_set),
            "fast_math": fast_math,
            "skip_prove": skip_prove,
            "baseline_sha256": baseline_sha256,
            "candidate_sha256": candidate_sha256,
            "spec_sha256": effective_spec_sha256,
            "spec_sha256_mismatch": spec_sha256_mismatch,
        })

    def _result_from_gate(
        g: dict[str, Any],
        *,
        provenance: dict[str, Any],
        compile_error: str | None = None,
        lint: dict[str, Any] | None = None,
        safety_findings: list[dict[str, Any]] | None = None,
        diff_mismatch: dict[str, Any] | None = None,
        equiv: dict[str, Any] | None = None,
        generated_spec: str | None = None,
        error_bound: dict[str, Any] | None = None,
        repair_hints: dict[str, Any] | None = None,
        trace_gate: dict[str, Any] | None = None,
        cpu_ref_doc: dict[str, Any] | None = None,
        dual_ad_doc: dict[str, Any] | None = None,
        fp_extract_doc: dict[str, Any] | None = None,
    ) -> OptVerifyResult:
        res = OptVerifyResult(
            verdict=str(g["verdict"]),
            accepted=bool(g["accepted"]),
            exit_code=int(g["exit_code"]),
            reasons=list(g["reasons"]),
            kernel=kernel,
            kernel2=k2,
            mode=mode,
            equiv_tier=equiv_tier,
            compile_error=compile_error,
            lint=lint if lint is not None else {},
            safety_findings=safety_findings if safety_findings is not None else [],
            diff_mismatch=diff_mismatch,
            equiv=equiv,
            generated_spec=generated_spec,
            decider=str(g.get("decider", "verdictcheck:opt_gate")),
            tainted=bool(g.get("tainted", False)),
            disclosed_gaps=list(g.get("disclosed_gaps") or []),
            assumptions=list(g.get("assumptions") or []),
            assurance_badge=str(g.get("assurance_badge", "[FAIL]")),
            provenance=provenance,
            error_bound=error_bound,
            repair_hints=repair_hints,
            trace_gate=trace_gate,
            cpu_ref=cpu_ref_doc,
            dual_ad=dual_ad_doc,
            fp_extract=fp_extract_doc,
        )
        res.feedback = _build_feedback(res)
        return res

    with tempfile.TemporaryDirectory(prefix="airlean_opt_") as td:
        tmp = Path(td)
        base_src = _materialize_source(baseline, tmp, "baseline")
        cand_src = _materialize_source(candidate, tmp, "candidate")
        baseline_sha256 = _sha256_file(base_src)
        candidate_sha256 = _sha256_file(cand_src)

        spec_path: Path | None = None
        gen_spec_text: str | None = None
        effective_spec_sha256: str | None = None

        if spec is not None:
            if isinstance(spec, Path) or ("\n" not in str(spec) and Path(str(spec)).is_file()):
                spec_path = Path(spec)
            else:
                gen_spec_text = str(spec)
                spec_path = tmp / "user.spec"
                spec_path.write_text(gen_spec_text)
            effective_spec_sha256 = _sha256_file(spec_path)
            if pinned_spec_sha is not None and effective_spec_sha256 != pinned_spec_sha:
                g = _gate(
                    compile_ok=True,
                    baseline_sha256=baseline_sha256,
                    candidate_sha256=candidate_sha256,
                    effective_spec_sha256=effective_spec_sha256,
                    spec_sha256_mismatch=True,
                )
                return _result_from_gate(
                    g,
                    provenance=_make_provenance(
                        baseline_sha256=baseline_sha256,
                        candidate_sha256=candidate_sha256,
                        effective_spec_sha256=effective_spec_sha256,
                    ),
                    generated_spec=gen_spec_text,
                )

        # Tier 0a: Compile baseline & candidate
        base_ll, base_err = _compile_to_ll(base_src, defines=defs1, include_dirs=include_dirs, fast_math=fast_math)
        if base_err is not None or base_ll is None:
            raise UsageError(f"baseline kernel does not compile:\n{base_err}")
        baseline_air_sha256 = _sha256_file(base_ll)

        cand_ll, cand_err = _compile_to_ll(cand_src, defines=defs2, include_dirs=include_dirs, fast_math=fast_math)
        if cand_err is not None or cand_ll is None:
            g = _gate(
                compile_ok=False,
                baseline_sha256=baseline_sha256,
                candidate_sha256=candidate_sha256,
                effective_spec_sha256=effective_spec_sha256,
            )
            return _result_from_gate(
                g,
                provenance=_make_provenance(
                    baseline_sha256=baseline_sha256,
                    candidate_sha256=candidate_sha256,
                    baseline_air_sha256=baseline_air_sha256,
                    effective_spec_sha256=effective_spec_sha256,
                ),
                compile_error=cand_err or "candidate compilation failed",
                generated_spec=gen_spec_text,
            )
        candidate_air_sha256 = _sha256_file(cand_ll)

        # Tier 0b: Lean static lint & feature check on candidate AIR
        lint_doc = lean_verdict.decide("opt-lint", {
            "op": "opt_lint",
            "text": cand_ll.read_text(),
            "kernel": k2,
        })
        prec_count = len(lint_doc.get("precision_leads") or [])

        # Resolve buffer bindings from baseline & candidate AIR
        base_specs = _resolve_buffer_specs(base_ll, kernel, raw_bufs)
        cand_specs = _resolve_buffer_specs(cand_ll, k2, raw_bufs)

        # Materialize effective auto-generated spec before Tiers 1-3 so spec_sha256 pinning fails closed early.
        if spec_path is None:
            gen_spec_text = generate_equiv_spec(
                kernel,
                g0,
                tg0,
                base_specs,
                tgmem=threadgroup_memory,
                allow_noop=allow_noop,
                equiv_tier=equiv_tier,
                atol=atol if equiv_tier == "bounded-error" else None,
                rtol=rtol if equiv_tier == "bounded-error" else None,
            )
            spec_path = tmp / "auto.spec"
            spec_path.write_text(gen_spec_text)
            effective_spec_sha256 = _sha256_file(spec_path)

        prov = _make_provenance(
            baseline_sha256=baseline_sha256,
            candidate_sha256=candidate_sha256,
            baseline_air_sha256=baseline_air_sha256,
            candidate_air_sha256=candidate_air_sha256,
            effective_spec_sha256=effective_spec_sha256,
        )

        if pinned_spec_sha is not None and effective_spec_sha256 != pinned_spec_sha:
            g = _gate(
                compile_ok=True,
                precision_leads=prec_count,
                baseline_sha256=baseline_sha256,
                candidate_sha256=candidate_sha256,
                effective_spec_sha256=effective_spec_sha256,
                spec_sha256_mismatch=True,
            )
            return _result_from_gate(
                g,
                provenance=prov,
                lint=lint_doc,
                generated_spec=gen_spec_text,
            )

        # Optional Wave 2 anti-cheat harness trace validation (`--trace DIR`)
        trace_gate_doc: dict[str, Any] | None = None
        if trace is not None:
            trace_gate_doc = _evaluate_trace_arg(trace, k2, candidate_air_sha256)
            if not trace_gate_doc["accepted"]:
                g = {
                    "verdict": "reject",
                    "accepted": False,
                    "exit_code": 1,
                    "reasons": ["opt_trace_rejected", *trace_gate_doc["reasons"]],
                    "decider": trace_gate_doc["decider"],
                    "tainted": True,
                    "assurance_badge": "[FAIL]",
                }
                return _result_from_gate(
                    g,
                    provenance=prov,
                    lint=lint_doc,
                    generated_spec=gen_spec_text,
                    trace_gate=trace_gate_doc,
                )

        # Optional Wave 3 automatic FP error extraction for `--equiv-tier bounded-error`
        fp_extract_doc: dict[str, Any] | None = None
        if equiv_tier == "bounded-error" and fp_cert is None:
            fp_extract_doc = _extract_fp_metadata(cand_ll, k2)

        # Optional Wave 3 adjoint check (`--dual-ad`)
        dual_ad_doc: dict[str, Any] | None = _run_dual_ad_check(base_ll, cand_ll) if dual_ad else None

        # Tier 1 + Tier 2: Stage B safety check + concrete differential output check
        shapes: list[tuple[str, tuple[int, int, int], tuple[int, int, int]]] = [("primary", g0, tg0)]
        for idx, (eg, etg) in enumerate(norm_extra_shapes, 1):
            shapes.append((f"extra_{idx}", eg, etg))

        all_safety: list[dict[str, Any]] = []
        seen_fnd: set[tuple[str, str, int, str]] = set()
        mismatch: dict[str, Any] | None = None
        repair_hints_doc: dict[str, Any] | None = None
        cpu_ref_doc: dict[str, Any] | None = None
        bound_tracker = _FloatBoundTracker() if report_bound else None

        patterns = ("user", "edge", "rand")
        for shape_name, sg, stg in shapes:
            for pat in patterns:
                case_name = f"{shape_name}:{pat}"
                b_data = [(bs, _fill_bytes(bs, pat, seed=seed)) for bs in base_specs]
                # Map identical byte payloads by buffer name to candidate slots
                by_name = {bs.name: data for bs, data in b_data}
                c_data = [(cs, by_name[cs.name]) for cs in cand_specs]

                d_base = _make_dispatch(kernel, sg, stg, b_data, tgmem=threadgroup_memory, fcs=parsed_fcs)
                d_cand = _make_dispatch(k2, sg, stg, c_data, tgmem=threadgroup_memory, fcs=parsed_fcs)

                c_fnds, c_mem, c_unsup = _eval_with_memory(cand_ll, d_cand, timeout=min(30.0, float(timeout)))
                for f in c_fnds:
                    key = (f["kind"], f["tier"], f["line"], f["rule"])
                    if key not in seen_fnd:
                        seen_fnd.add(key)
                        f_copy = dict(f)
                        f_copy["case"] = case_name
                        all_safety.append(f_copy)

                strong_now = sum(1 for f in all_safety if f["tier"] in (DEFINITE, CONFIRMED))
                if strong_now > 0:
                    break

                if c_unsup is None and mismatch is None:
                    _, b_mem, b_unsup = _eval_with_memory(base_ll, d_base, timeout=min(30.0, float(timeout)))
                    if b_unsup is None:
                        # Remap candidate memory onto baseline slot keys by buffer name for comparison
                        c_by_name = {cs.name: c_mem.get(cs.slot, b"") for cs in cand_specs}
                        c_aligned = {bs.slot: c_by_name[bs.name] for bs in base_specs}
                        if cpu_ref is not None and cpu_ref_doc is None and shape_name == "primary" and pat == "user":
                            in_spec = next((s for s in base_specs if s.read_only), base_specs[0])
                            out_spec = next((s for s in base_specs if not s.read_only), base_specs[-1])
                            cpu_ref_doc = _run_cpu_ref_check(
                                cpu_ref, cpu_ref_symbol, base_specs,
                                by_name.get(in_spec.name, b""), c_aligned.get(out_spec.slot, b""),
                                kernel=k2, timeout=min(30.0, float(timeout)),
                            )
                        if bound_tracker is not None:
                            bound_tracker.update(
                                base_specs,
                                b_mem,
                                c_aligned,
                                uncompared=uncompared_set,
                                case_name=case_name,
                            )
                        mismatch = _compare_outputs(
                            base_specs,
                            b_mem,
                            c_aligned,
                            uncompared=uncompared_set,
                            exact=(equiv_tier == "bit-exact"),
                            atol=atol,
                            rtol=rtol,
                            case_name=case_name,
                            grid=sg,
                        )
                        if mismatch is not None:
                            repair_hints_doc = _compute_repair_hints(
                                base_specs, b_mem, c_aligned, uncompared=uncompared_set
                            )
                            break
            if any(f["tier"] in (DEFINITE, CONFIRMED) for f in all_safety) or mismatch is not None:
                break

        strong_cnt = sum(1 for f in all_safety if f["tier"] in (DEFINITE, CONFIRMED))
        suspect_cnt = sum(1 for f in all_safety if f["tier"] == SUSPECT)
        error_bound_doc = bound_tracker.to_dict() if bound_tracker is not None else None

        # Tier 3: Formal equivalence proof in Lean `proveCheck --equiv`
        equiv_doc: dict[str, Any] | None = None
        equiv_status = "skipped"

        should_prove = (not skip_prove) and strong_cnt == 0 and mismatch is None
        if should_prove:
            equiv_doc = run_prove(
                base_ll,
                spec_path,
                equiv=cand_ll,
                kernel2=k2 if k2 != kernel else None,
                uncompared=list(uncompared),
                equiv_tier=equiv_tier,
                atol=atol if equiv_tier == "bounded-error" else None,
                rtol=rtol if equiv_tier == "bounded-error" else None,
                timeout=timeout,
                samples=samples,
                seed=seed,
                fcs=fcs,
                max_unroll=max_unroll,
            )
            equiv_status = str(equiv_doc.get("status") or "unknown")

        extra_diff = (
            (mismatch is not None)
            or (cpu_ref_doc is not None and cpu_ref_doc.get("status") == "confirmed")
            or (dual_ad_doc is not None and not dual_ad_doc.get("adjoint_equiv", True))
        )
        # Final Lean decision via `verdictcheck` `op="opt_gate"`
        g = _gate(
            compile_ok=True,
            strong_safety=strong_cnt,
            suspect_safety=suspect_cnt,
            diff_mismatch=extra_diff,
            equiv_status=equiv_status,
            precision_leads=prec_count,
            baseline_sha256=baseline_sha256,
            candidate_sha256=candidate_sha256,
            effective_spec_sha256=effective_spec_sha256,
        )
        return _result_from_gate(
            g,
            provenance=prov,
            lint=lint_doc,
            safety_findings=all_safety,
            diff_mismatch=mismatch,
            equiv=equiv_doc,
            generated_spec=gen_spec_text,
            error_bound=error_bound_doc,
            repair_hints=repair_hints_doc,
            trace_gate=trace_gate_doc,
            cpu_ref_doc=cpu_ref_doc,
            dual_ad_doc=dual_ad_doc,
            fp_extract_doc=fp_extract_doc,
        )


def format_report(res: OptVerifyResult) -> str:
    """Human- and LLM-readable concise summary for CLI stdout (sanitized against terminal spoofing)."""
    badge = sanitize_inline(res.assurance_badge)
    k1 = sanitize_inline(res.kernel)
    head = f"{badge} airlean verify-opt: {sanitize_inline(res.verdict.upper())} ({k1}"
    if res.kernel2 and res.kernel2 != res.kernel:
        head += f" vs {sanitize_inline(res.kernel2)}"
    head += f", mode={sanitize_inline(res.mode)}, tier={sanitize_inline(res.equiv_tier)})"
    lines = [head]
    if res.tainted:
        lines.append("  tainted: true")
    if res.disclosed_gaps:
        lines.append("  disclosed gaps: " + ", ".join(sanitize_inline(g) for g in res.disclosed_gaps))
    if res.assumptions:
        lines.append("  assumptions: " + ", ".join(sanitize_inline(a) for a in res.assumptions))
    if res.reasons:
        lines.append("  reasons: " + ", ".join(sanitize_inline(r) for r in res.reasons))
    if res.error_bound is not None:
        eb = res.error_bound
        lines.append(
            f"  error bound (unproved): max_abs={eb['max_abs']} "
            f"(exact={eb['bound_exact']}), max_rel={eb['max_rel']}"
        )
    for line in res.feedback:
        if "\n" in line:
            head_line, _, rest = line.partition("\n")
            lines.append(f"  - {sanitize_inline(head_line)}")
            lines.append(sanitize_block(rest, gutter="    | "))
        else:
            lines.append(f"  - {sanitize_inline(line)}")
    return "\n".join(lines)


def cmd_verify_opt(a) -> int:
    """CLI handler for `airlean verify-opt`."""
    from airlean.checks.kernel import parse_tgmem
    from airlean.cli import write_json

    tgmem = dict(parse_tgmem(s) for s in (a.tgmem or []))
    extra_shapes: list[tuple[str, str]] = []
    for item in (a.extra_shape or []):
        g_s, sep, tg_s = item.partition("/")
        if not sep or not g_s.strip() or not tg_s.strip():
            raise UsageError(f"bad --extra-shape {item!r}: expected GRID/THREADGROUP (e.g. 63/32)")
        extra_shapes.append((g_s.strip(), tg_s.strip()))

    res = verify_opt(
        a.baseline,
        a.candidate,
        kernel=a.kernel,
        kernel2=a.kernel2,
        grid=a.grid,
        threadgroup=a.threadgroup,
        buffers=a.buf,
        spec=a.spec,
        spec_sha256=getattr(a, "spec_sha256", None),
        mode=a.mode,
        equiv_tier=a.equiv_tier,
        extra_shapes=extra_shapes,
        uncompared=a.uncompared or (),
        defines=a.defines or None,
        defines2=a.defines2 or None,
        fcs=a.fcs or None,
        threadgroup_memory=tgmem or None,
        include_dirs=[Path(d) for d in (a.include_dirs or [])],
        fast_math=not a.no_fast_math,
        timeout=a.timeout,
        samples=a.samples,
        seed=a.seed,
        max_unroll=a.max_unroll,
        reject_suspect=a.reject_suspect,
        reject_precision_risk=a.reject_precision_risk,
        allow_noop=a.allow_noop,
        skip_prove=a.skip_prove,
        atol=a.atol,
        rtol=a.rtol,
        report_bound=bool(getattr(a, "report_bound", False)),
        trace=getattr(a, "trace", None),
        cpu_ref=getattr(a, "cpu_ref", None),
        cpu_ref_symbol=getattr(a, "cpu_ref_symbol", None),
        dual_ad=bool(getattr(a, "dual_ad", False)),
        fp_cert=getattr(a, "fp_cert", None),
    )
    if a.json:
        write_json(a.json, res.to_dict(), stream=getattr(a, "json_to", None), indent=2)
    else:
        print(format_report(res))
    return res.exit_code
