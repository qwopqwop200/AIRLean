"""Bounded GGUF / safetensors model file mutation campaign.

Synthesizes small valid and mutated GGUF v3 and `.safetensors` files with edge-case tensor
shapes, dtypes, quantization types, and metadata values, runs them through a target loader
under the AIRLean recorder, and analyses ONLY real recorded Metal launches.

Strict boundary against invalid-argument fuzzing:
- When a loader rejects a mutated file without launching Metal compute work (`dispatches == 0`),
  the case is classified as `loader_rejected` with zero findings — never a kernel bug.
- Only launches that actually reach Metal (`dispatches > 0`) enter `airlean.analyze.run_pipeline`,
  where Lean deciders determine all findings.
"""
from __future__ import annotations

import json
import struct
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .. import analyze
from ..dispatch import Dispatch, Finding
from ..record import record

# GGUF v3 constants (https://github.com/ggerganov/ggml/blob/master/docs/gguf.md)
GGUF_MAGIC = b"GGUF"
GGUF_VERSION = 3
GGUF_ALIGNMENT = 32

GGUF_VAL_UINT32 = 4
GGUF_VAL_INT32 = 5
GGUF_VAL_FLOAT32 = 6
GGUF_VAL_STRING = 8

# GGML tensor type IDs
GGML_TYPE_F32 = 0
GGML_TYPE_F16 = 1
GGML_TYPE_Q4_0 = 2
GGML_TYPE_Q8_0 = 8
GGML_TYPE_BF16 = 30

# Safetensors dtype -> element byte width
SAFETENSORS_DTYPE_BYTES: dict[str, int] = {
    "BOOL": 1,
    "U8": 1,
    "I8": 1,
    "I16": 2,
    "U16": 2,
    "F16": 2,
    "BF16": 2,
    "I32": 4,
    "U32": 4,
    "F32": 4,
    "I64": 8,
    "U64": 8,
    "F64": 8,
}


@dataclass(frozen=True)
class GgufTensor:
    """One tensor entry inside a synthetic GGUF v3 file."""

    name: str
    dims: tuple[int, ...]
    ggml_type: int
    data: bytes


@dataclass(frozen=True)
class ModelMutationCase:
    """One bounded synthetic model file for a mutation campaign."""

    name: str
    fmt: str  # "safetensors" | "gguf"
    payload: bytes
    reason: str
    malformed: bool = False


@dataclass
class MutationOutcome:
    """Result of running one mutated model file through a recorded loader."""

    case: ModelMutationCase
    model_path: Path
    recording: Path
    outcome: str  # "analysed" | "loader_rejected"
    dispatches: int
    findings: list[Finding] = field(default_factory=list)


# --------------------------------------------------------------------------- builders

def build_safetensors(
    tensors: dict[str, tuple[str, tuple[int, ...], bytes]],
    *,
    metadata: dict[str, str] | None = None,
) -> bytes:
    """Build a valid `.safetensors` binary from `{name: (dtype, shape, raw_bytes)}`."""
    header: dict[str, Any] = {}
    if metadata:
        header["__metadata__"] = {str(k): str(v) for k, v in metadata.items()}
    chunks: list[bytes] = []
    offset = 0
    for name, (dtype, shape, raw) in tensors.items():
        end = offset + len(raw)
        header[name] = {
            "dtype": dtype,
            "shape": list(shape),
            "data_offsets": [offset, end],
        }
        chunks.append(raw)
        offset = end
    hdr_bytes = json.dumps(header, separators=(",", ":")).encode("utf-8")
    return struct.pack("<Q", len(hdr_bytes)) + hdr_bytes + b"".join(chunks)


def _gguf_str(s: str) -> bytes:
    b = s.encode("utf-8")
    return struct.pack("<Q", len(b)) + b


def _gguf_kv(key: str, val: Any) -> bytes:
    if isinstance(val, str):
        return _gguf_str(key) + struct.pack("<I", GGUF_VAL_STRING) + _gguf_str(val)
    if isinstance(val, float):
        return _gguf_str(key) + struct.pack("<If", GGUF_VAL_FLOAT32, val)
    if isinstance(val, int):
        if val >= 0:
            return _gguf_str(key) + struct.pack("<II", GGUF_VAL_UINT32, val)
        return _gguf_str(key) + struct.pack("<Ii", GGUF_VAL_INT32, val)
    raise TypeError(f"unsupported GGUF kv value type: {type(val).__name__}")


def _align(n: int, align: int = GGUF_ALIGNMENT) -> int:
    rem = n % align
    return n if rem == 0 else n + (align - rem)


def build_gguf(
    tensors: Sequence[GgufTensor],
    *,
    kv: dict[str, Any] | None = None,
    alignment: int = GGUF_ALIGNMENT,
) -> bytes:
    """Build a valid minimal GGUF v3 binary."""
    kv_items = dict(kv or {})
    out = bytearray()
    out += GGUF_MAGIC
    out += struct.pack("<IQQ", GGUF_VERSION, len(tensors), len(kv_items))
    for k, v in kv_items.items():
        out += _gguf_kv(k, v)

    offsets: list[int] = []
    cur = 0
    for t in tensors:
        offsets.append(cur)
        cur = _align(cur + len(t.data), alignment)

    for t, off in zip(tensors, offsets):
        out += _gguf_str(t.name)
        out += struct.pack("<I", len(t.dims))
        for d in t.dims:
            out += struct.pack("<Q", d)
        out += struct.pack("<IQ", t.ggml_type, off)

    pad = _align(len(out), alignment) - len(out)
    out += b"\x00" * pad

    data_start = len(out)
    for t, off in zip(tensors, offsets):
        target = data_start + off
        if len(out) < target:
            out += b"\x00" * (target - len(out))
        out += t.data
    return bytes(out)


# --------------------------------------------------------------------------- mutators

def _numel(shape: tuple[int, ...]) -> int:
    n = 1
    for d in shape:
        n *= d
    return n


# Deterministic numeric & quantization edge bit patterns (subnormals, -0.0, +/-Inf, qNaN, maxFin)
# so mutated safetensors/GGUF files exercise floating-point and dequantization corner cases.
_F16_EDGE_WORDS = (
    0x0000, 0x8000, 0x0001, 0x8001, 0x03FF, 0x0400, 0x3C00, 0xBC00,
    0x7BFF, 0xFBFF, 0x7C00, 0xFC00, 0x7E00, 0x3555,
)
_BF16_EDGE_WORDS = (
    0x0000, 0x8000, 0x0001, 0x8001, 0x007F, 0x0080, 0x3F80, 0xBF80,
    0x7F7F, 0xFF7F, 0x7F80, 0xFF80, 0x7FC0, 0x3EAB,
)
_F32_EDGE_WORDS = (
    0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007FFFFF, 0x00800000,
    0x3F800000, 0xBF800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000, 0x7FC00000,
)


def _edge_payload(dtype: str, nbytes: int) -> bytes:
    """Fill `nbytes` with deterministic numeric edge patterns for safetensors dtype."""
    if nbytes <= 0:
        return b""
    if dtype == "F16":
        unit = b"".join(struct.pack("<H", w) for w in _F16_EDGE_WORDS)
    elif dtype == "BF16":
        unit = b"".join(struct.pack("<H", w) for w in _BF16_EDGE_WORDS)
    elif dtype == "F32":
        unit = b"".join(struct.pack("<I", w) for w in _F32_EDGE_WORDS)
    else:
        return b"\x00" * nbytes
    return (unit * ((nbytes + len(unit) - 1) // len(unit)))[:nbytes]


def _gguf_edge_payload(gtype: int, nbytes: int) -> bytes:
    """Fill `nbytes` with deterministic float / quantized block edge patterns for GGUF."""
    if gtype == GGML_TYPE_F32:
        return _edge_payload("F32", nbytes)
    if gtype == GGML_TYPE_F16:
        return _edge_payload("F16", nbytes)
    if gtype == GGML_TYPE_BF16:
        return _edge_payload("BF16", nbytes)
    if gtype == GGML_TYPE_Q4_0:
        # 18-byte blocks: f16 scale (subnormal, -0.0, maxFin, Inf, NaN) + extreme nibbles (0x0F, 0xF0, 0x80, 0x7F)
        scales = (0x0001, 0x8000, 0x7BFF, 0x7C00, 0x7E00, 0x3C00)
        nibbles = bytes([0x0F, 0xF0, 0x80, 0x7F, 0x00, 0xFF, 0x88, 0x77] * 2)
        unit = b"".join(struct.pack("<H", sc) + nibbles for sc in scales)
        return (unit * ((nbytes + len(unit) - 1) // len(unit)))[:nbytes]
    if gtype == GGML_TYPE_Q8_0:
        # 34-byte blocks: f16 scale + extreme int8 values (-128, 127, -1, 0, 1)
        scales = (0x0001, 0x8000, 0x7BFF, 0x7C00, 0x7E00, 0x3C00)
        vals = bytes([0x80, 0x7F, 0xFF, 0x00, 0x01, 0x81, 0x7E, 0xFE] * 4)
        unit = b"".join(struct.pack("<H", sc) + vals for sc in scales)
        return (unit * ((nbytes + len(unit) - 1) // len(unit)))[:nbytes]
    return b"\x00" * nbytes


def mutate_safetensors_cases(
    *,
    base_shape: tuple[int, ...] = (4, 32),
    include_malformed: bool = True,
) -> list[ModelMutationCase]:
    """Generate bounded safetensors mutation cases targeting shape, dtype, and header edges."""
    cases: list[ModelMutationCase] = []
    edge_shapes: list[tuple[str, tuple[int, ...], str]] = [
        ("aligned_base", base_shape, "baseline aligned shape"),
        ("odd_tail_33", (base_shape[0], 33), "SIMD-width + 1 inner tail"),
        ("odd_tail_65", (base_shape[0], 65), "64-tile + 1 inner tail"),
        ("unit_row", (1, 17), "single-row prime inner dim"),
        ("prime_2d", (3, 31), "odd outer x SIMD-1 inner"),
    ]
    for cname, shp, reason in edge_shapes:
        for dtype in ("F32", "F16"):
            nbytes = _numel(shp) * SAFETENSORS_DTYPE_BYTES[dtype]
            payload = build_safetensors({"weight": (dtype, shp, _edge_payload(dtype, nbytes))})
            cases.append(ModelMutationCase(
                name=f"st_{cname}_{dtype.lower()}",
                fmt="safetensors",
                payload=payload,
                reason=f"{reason} ({dtype})",
                malformed=False,
            ))

    # Mixed-dtype multi-tensor file (weights F16 + bias F32)
    w_bytes = _numel((4, 33)) * 2
    b_bytes = 33 * 4
    cases.append(ModelMutationCase(
        name="st_mixed_f16_f32_tail",
        fmt="safetensors",
        payload=build_safetensors({
            "weight": ("F16", (4, 33), _edge_payload("F16", w_bytes)),
            "bias": ("F32", (33,), _edge_payload("F32", b_bytes)),
        }),
        reason="mixed F16 weight + F32 bias with non-aligned tail",
        malformed=False,
    ))

    if include_malformed:
        # Header claims data_offsets past EOF — loaders must reject cleanly (0 Metal dispatches).
        bad_hdr = json.dumps({
            "weight": {"dtype": "F32", "shape": [4, 32], "data_offsets": [0, 999999]},
        }).encode("utf-8")
        cases.append(ModelMutationCase(
            name="st_malformed_offset_oob",
            fmt="safetensors",
            payload=struct.pack("<Q", len(bad_hdr)) + bad_hdr + b"\x00" * 16,
            reason="malformed data_offsets beyond EOF (must be loader-rejected)",
            malformed=True,
        ))
        cases.append(ModelMutationCase(
            name="st_malformed_truncated_header",
            fmt="safetensors",
            payload=struct.pack("<Q", 4096) + b"{broken",
            reason="truncated safetensors header (must be loader-rejected)",
            malformed=True,
        ))
    return cases


def mutate_gguf_cases(
    *,
    include_malformed: bool = True,
) -> list[ModelMutationCase]:
    """Generate bounded GGUF v3 mutation cases targeting shapes, quant types, and metadata."""
    cases: list[ModelMutationCase] = []
    specs: list[tuple[str, tuple[int, ...], int, int, dict[str, Any], str]] = [
        ("f32_aligned", (32, 4), GGML_TYPE_F32, 32 * 4 * 4, {"general.architecture": "llama"}, "aligned F32"),
        ("f32_odd_33", (33, 3), GGML_TYPE_F32, 33 * 3 * 4, {"general.architecture": "llama"}, "odd 33-col F32"),
        ("f16_odd_65", (65, 2), GGML_TYPE_F16, 65 * 2 * 2, {"general.architecture": "llama"}, "odd 65-col F16"),
        # Q4_0 block = 32 weights -> 18 bytes (2-byte f16 scale + 16-byte nibbles)
        ("q4_0_2blocks", (64, 2), GGML_TYPE_Q4_0, 2 * 2 * 18, {"general.architecture": "llama"}, "Q4_0 two blocks"),
        # Q8_0 block = 32 weights -> 34 bytes (2-byte f16 scale + 32-byte int8)
        ("q8_0_2blocks", (64, 2), GGML_TYPE_Q8_0, 2 * 2 * 34, {"general.architecture": "llama"}, "Q8_0 two blocks"),
        ("bf16_odd_33", (33, 2), GGML_TYPE_BF16, 33 * 2 * 2, {"general.architecture": "llama"}, "odd 33-col BF16"),
    ]
    for cname, dims, gtype, nbytes, kv, reason in specs:
        payload = build_gguf(
            [GgufTensor("blk.0.attn_q.weight", dims, gtype, _gguf_edge_payload(gtype, nbytes))],
            kv=kv,
        )
        cases.append(ModelMutationCase(
            name=f"gguf_{cname}",
            fmt="gguf",
            payload=payload,
            reason=reason,
            malformed=False,
        ))

    if include_malformed:
        cases.append(ModelMutationCase(
            name="gguf_malformed_bad_magic",
            fmt="gguf",
            payload=b"NOPE" + struct.pack("<IQQ", GGUF_VERSION, 0, 0),
            reason="invalid GGUF magic (must be loader-rejected)",
            malformed=True,
        ))
        cases.append(ModelMutationCase(
            name="gguf_malformed_bad_version",
            fmt="gguf",
            payload=GGUF_MAGIC + struct.pack("<IQQ", 999, 0, 0),
            reason="unsupported GGUF version (must be loader-rejected)",
            malformed=True,
        ))
    return cases


# --------------------------------------------------------------------------- campaign runner

def run_mutation_campaign(
    cmd_for_model: Callable[[Path, ModelMutationCase], Sequence[str]],
    cases: Sequence[ModelMutationCase],
    out_dir: Path,
    *,
    options: analyze.Options | None = None,
    timeout: float = 60.0,
) -> list[MutationOutcome]:
    """Write each mutated model file, record the target loader, and analyse valid Metal launches only."""
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    opts = options or analyze.Options()
    outcomes: list[MutationOutcome] = []

    for idx, case in enumerate(cases):
        ext = ".gguf" if case.fmt == "gguf" else ".safetensors"
        model_path = out_dir / f"{idx:03d}_{case.name}{ext}"
        model_path.write_bytes(case.payload)
        rec_path = out_dir / f"{idx:03d}_{case.name}.jsonl"
        cmd = list(cmd_for_model(model_path, case))
        dispatches: list[Dispatch] = record(cmd, rec_path, check=False, partial=True, timeout=timeout)
        if not dispatches:
            outcomes.append(MutationOutcome(
                case=case,
                model_path=model_path,
                recording=rec_path,
                outcome="loader_rejected",
                dispatches=0,
                findings=[],
            ))
            continue
        rep = analyze.run_pipeline(dispatches, rec_path, opts)
        outcomes.append(MutationOutcome(
            case=case,
            model_path=model_path,
            recording=rec_path,
            outcome="analysed",
            dispatches=len(dispatches),
            findings=list(rep.findings),
        ))
    return outcomes
