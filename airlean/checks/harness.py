"""Auto launch-spec & `[[function_constant]]` specialization matrix synthesizer.

Synthesizes validated `LAUNCH.json` specifications (`airlean.checks.kernel.validate_launch_spec`)
and bounded Cartesian `[[function_constant]]` specialization matrices for standalone `.metal`
or `.metallib` kernels using only Python stdlib and shipped `airlean` modules.
"""
from __future__ import annotations

import base64
import itertools
import math
import re
import struct
from collections.abc import Sequence
from pathlib import Path
from typing import Any

from airlean.errors import UsageError

# Canonical mapping from AIR/MSL type strings to LAUNCH.json `--buf` dtypes and byte sizes.
_TYPE_TO_DTYPE: dict[str, tuple[str, int]] = {
    "bool": ("bool", 1),
    "i1": ("bool", 1),
    "char": ("int8", 1),
    "signed char": ("int8", 1),
    "int8": ("int8", 1),
    "int8_t": ("int8", 1),
    "i8": ("int8", 1),
    "uchar": ("uint8", 1),
    "unsigned char": ("uint8", 1),
    "uint8": ("uint8", 1),
    "uint8_t": ("uint8", 1),
    "u8": ("uint8", 1),
    "short": ("int16", 2),
    "int16": ("int16", 2),
    "int16_t": ("int16", 2),
    "i16": ("int16", 2),
    "ushort": ("uint16", 2),
    "unsigned short": ("uint16", 2),
    "uint16": ("uint16", 2),
    "uint16_t": ("uint16", 2),
    "u16": ("uint16", 2),
    "half": ("float16", 2),
    "float16": ("float16", 2),
    "f16": ("float16", 2),
    "bfloat": ("bfloat16", 2),
    "bfloat16": ("bfloat16", 2),
    "bf16": ("bfloat16", 2),
    "int": ("int32", 4),
    "int32": ("int32", 4),
    "int32_t": ("int32", 4),
    "i32": ("int32", 4),
    "uint": ("uint32", 4),
    "unsigned int": ("uint32", 4),
    "uint32": ("uint32", 4),
    "uint32_t": ("uint32", 4),
    "u32": ("uint32", 4),
    "float": ("float32", 4),
    "float32": ("float32", 4),
    "f32": ("float32", 4),
    "long": ("int64", 8),
    "int64": ("int64", 8),
    "int64_t": ("int64", 8),
    "i64": ("int64", 8),
    "ulong": ("uint64", 8),
    "unsigned long": ("uint64", 8),
    "uint64": ("uint64", 8),
    "uint64_t": ("uint64", 8),
    "u64": ("uint64", 8),
}

# Function constant encodings matching `airlean.checks.kernel._FC_TYPES` and MTLDataType names.
_FC_SPEC_MAP: dict[str, tuple[str, str, tuple[Any, ...]]] = {
    "bool": ("bool", "<?", (False, True)),
    "i1": ("bool", "<?", (False, True)),
    "char": ("char", "<b", (-1, 0, 1)),
    "int8": ("char", "<b", (-1, 0, 1)),
    "i8": ("char", "<b", (-1, 0, 1)),
    "uchar": ("uchar", "<B", (0, 1)),
    "uint8": ("uchar", "<B", (0, 1)),
    "u8": ("uchar", "<B", (0, 1)),
    "short": ("short", "<h", (-1, 0, 1)),
    "int16": ("short", "<h", (-1, 0, 1)),
    "i16": ("short", "<h", (-1, 0, 1)),
    "ushort": ("ushort", "<H", (0, 1)),
    "uint16": ("ushort", "<H", (0, 1)),
    "u16": ("ushort", "<H", (0, 1)),
    "int": ("int", "<i", (0, 1, 16)),
    "int32": ("int", "<i", (0, 1, 16)),
    "i32": ("int", "<i", (0, 1, 16)),
    "uint": ("uint", "<I", (0, 1, 16)),
    "uint32": ("uint", "<I", (0, 1, 16)),
    "u32": ("uint", "<I", (0, 1, 16)),
    "long": ("long", "<q", (0, 1)),
    "int64": ("long", "<q", (0, 1)),
    "i64": ("long", "<q", (0, 1)),
    "ulong": ("ulong", "<Q", (0, 1)),
    "uint64": ("ulong", "<Q", (0, 1)),
    "u64": ("ulong", "<Q", (0, 1)),
    "half": ("half", "<e", (0.0, 1.0)),
    "float16": ("half", "<e", (0.0, 1.0)),
    "f16": ("half", "<e", (0.0, 1.0)),
    "bfloat": ("bfloat", "bf16", (0.0, 1.0)),
    "bfloat16": ("bfloat", "bf16", (0.0, 1.0)),
    "bf16": ("bfloat", "bf16", (0.0, 1.0)),
    "float": ("float", "<f", (0.0, 1.0)),
    "float32": ("float", "<f", (0.0, 1.0)),
    "f32": ("float", "<f", (0.0, 1.0)),
}

_QUALIFIERS_RE = re.compile(r"\b(?:const|volatile|device|constant|threadgroup|thread|metal::)\b")
_VEC_SUFFIX_RE = re.compile(r"^(?:packed_)?(bool|char|uchar|short|ushort|int|uint|long|ulong|half|bfloat|float)([234])$")


def _normalize_type_token(raw: str | None) -> str:
    if not raw:
        return ""
    s = _QUALIFIERS_RE.sub("", raw.lower())
    s = s.replace("*", "").replace("&", "").strip()
    s = re.sub(r"\s+", " ", s)
    return s


def infer_buffer_dtype(arg: dict[str, Any]) -> tuple[str, int, int]:
    """Infer `(dtype, scalar_bytes, vector_lanes)` from an `airinfo.kernel` argument dict."""
    raw = _normalize_type_token(arg.get("type_name"))
    vec_match = _VEC_SUFFIX_RE.match(raw)
    if vec_match:
        base, lanes_s = vec_match.group(1), vec_match.group(2)
        dtype, bsz = _TYPE_TO_DTYPE.get(base, ("float32", 4))
        lanes = int(lanes_s)
        # MSL non-packed 3-component vectors occupy 4 lanes in memory.
        mem_lanes = 4 if (lanes == 3 and not raw.startswith("packed_")) else lanes
        return dtype, bsz, mem_lanes

    if raw in _TYPE_TO_DTYPE:
        dtype, bsz = _TYPE_TO_DTYPE[raw]
        return dtype, bsz, 1

    elem = _normalize_type_token(arg.get("elem"))
    if elem in _TYPE_TO_DTYPE:
        dtype, bsz = _TYPE_TO_DTYPE[elem]
        return dtype, bsz, 1

    # Conservative fallback: byte-granular uint8 buffer for opaque/struct buffers.
    return "uint8", 1, 1


def _encode_fc_value(fc_type: str, value: Any) -> dict[str, Any]:
    tok = _normalize_type_token(fc_type)
    if tok not in _FC_SPEC_MAP:
        raise UsageError(f"unsupported function_constant type {fc_type!r}")
    mtl_type, fmt, _ = _FC_SPEC_MAP[tok]
    if mtl_type == "bool":
        bval = bool(value)
        raw = struct.pack("<?", bval)
        return {"type": mtl_type, "value": bval, "raw": base64.b64encode(raw).decode("ascii")}
    if fmt == "bf16":
        fval = float(value)
        bits = struct.unpack("<I", struct.pack("<f", fval))[0] >> 16
        raw = struct.pack("<H", bits)
        return {"type": mtl_type, "value": fval, "raw": base64.b64encode(raw).decode("ascii")}
    if mtl_type in ("half", "float"):
        fval = float(value)
        raw = struct.pack(fmt, fval)
        return {"type": mtl_type, "value": fval, "raw": base64.b64encode(raw).decode("ascii")}
    ival = int(value)
    raw = struct.pack(fmt, ival)
    return {"type": mtl_type, "value": ival, "raw": base64.b64encode(raw).decode("ascii")}


def build_fc_matrix(
    function_constants: Sequence[dict[str, Any]],
    *,
    custom_values: dict[int, Sequence[Any]] | None = None,
    max_combinations: int = 64,
) -> list[dict[str, dict[str, Any]]]:
    """Build a bounded Cartesian specialization matrix for `[[function_constant(idx)]]`.

    Each entry in `function_constants` has the shape produced by `airinfo.kernel`:
    `{"index": int, "type": str, "name": str | None, "global": str | None}`.
    Returns a list of `LAUNCH.json`-compatible `function_constants` dicts
    (`{str(index): {"type": ..., "value": ..., "raw": ...}}`).
    """
    if max_combinations < 1:
        raise UsageError(f"max_combinations must be >= 1, got {max_combinations}")

    ordered: list[tuple[int, str, list[Any]]] = []
    seen_indices: set[int] = set()
    overrides = custom_values or {}

    for fc in sorted(function_constants, key=lambda x: int(x.get("index", 0))):
        idx_raw = fc.get("index")
        if idx_raw is None or isinstance(idx_raw, bool) or not isinstance(idx_raw, int) or idx_raw < 0:
            continue
        if idx_raw in seen_indices:
            continue
        seen_indices.add(idx_raw)

        fc_type = str(fc.get("type") or "bool")
        tok = _normalize_type_token(fc_type)
        if tok not in _FC_SPEC_MAP:
            tok = "int32" if "int" in tok else ("float32" if "float" in tok else "bool")
        _, _, defaults = _FC_SPEC_MAP[tok]
        vals = list(overrides[idx_raw]) if idx_raw in overrides else list(defaults)
        if not vals:
            raise UsageError(f"empty value domain for function_constant({idx_raw})")
        ordered.append((idx_raw, tok, vals))

    if not ordered:
        return [{}]

    domains = [[(idx, tok, v) for v in vals] for idx, tok, vals in ordered]
    matrix: list[dict[str, dict[str, Any]]] = []
    for combo in itertools.islice(itertools.product(*domains), max_combinations):
        entry: dict[str, dict[str, Any]] = {}
        for idx, tok, val in combo:
            entry[str(idx)] = _encode_fc_value(tok, val)
        matrix.append(entry)
    return matrix


def _resolve_kernel_info(source_path: Path, kernel: str, *, fast_math: bool, std: str | None) -> dict[str, Any]:
    from airlean.air.compile import compile_metal, ll_from_metallib
    from airlean.lean import airinfo

    if source_path.suffix == ".metallib":
        ll_path = ll_from_metallib(source_path, kernel)
    elif source_path.suffix == ".ll":
        ll_path = source_path
    else:
        ll_path = compile_metal(source_path, fast_math=fast_math, std=std)
    return airinfo.kernel(ll_path, kernel)


def synthesize_auto_spec(
    source_path: str | Path,
    kernel: str,
    *,
    kernel_info: dict[str, Any] | None = None,
    grid: tuple[int, int, int] = (64, 1, 1),
    threadgroup: tuple[int, int, int] = (32, 1, 1),
    dispatch_kind: str = "threads",
    default_elems: int = 256,
    fill: str = "arange",
    fast_math: bool = True,
    std: str | None = None,
    function_constants: dict[str, dict[str, Any]] | None = None,
    validate: bool = True,
) -> dict[str, Any]:
    """Synthesize a standalone `LAUNCH.json` launch specification for `kernel`.

    Uses `kernel_info` (from `airlean.lean.airinfo.kernel` or caller-supplied metadata) to bind
    every active buffer, threadgroup memory slot, texture, and function constant.
    """
    src = Path(source_path)
    info = (
        kernel_info
        if kernel_info is not None
        else _resolve_kernel_info(src, kernel, fast_math=fast_math, std=std)
    )

    total_threads = math.prod(grid) if dispatch_kind == "threads" else math.prod(grid) * math.prod(threadgroup)
    base_elems = max(int(default_elems), int(total_threads))

    buffers: list[dict[str, Any]] = []
    tg_memory: dict[str, int] = {}
    textures: list[dict[str, Any]] = []
    seen_buf_idx: set[int] = set()

    for arg in info.get("args") or []:
        if arg.get("unused"):
            continue
        kind = arg.get("kind")
        if kind == "builtin":
            continue
        loc = arg.get("location_index")
        if loc is None or isinstance(loc, bool) or not isinstance(loc, int) or loc < 0:
            continue

        if kind == "buffer":
            if loc in seen_buf_idx:
                continue
            seen_buf_idx.add(loc)
            dtype, bsz, lanes = infer_buffer_dtype(arg)
            is_const = arg.get("address_space") == 2
            access = str(arg.get("access") or "").lower()
            name = str(arg.get("name") or f"buf{loc}")
            if is_const:
                # Constant parameter buffer: provide generous 256-byte zero/value buffer.
                n_elems = max(64, (256 + bsz - 1) // bsz)
                buf_fill = "0" if dtype == "uint8" else "1"
            else:
                n_elems = base_elems * lanes
                buf_fill = "0" if access in ("write", "write_only") else fill

            entry: dict[str, Any] = {
                "name": name,
                "index": loc,
                "shape": [n_elems],
                "dtype": dtype,
                "fill": buf_fill,
            }
            if is_const:
                entry["constant"] = True
            buffers.append(entry)
        elif kind == "threadgroup":
            _, bsz, lanes = infer_buffer_dtype(arg)
            tg_bytes = max(256, math.prod(threadgroup) * bsz * lanes)
            tg_memory[str(loc)] = tg_bytes
        elif kind == "texture":
            textures.append(
                {
                    "index": loc,
                    "type": 2,          # 2d
                    "pixel_format": 125,  # rgba32float
                    "width": 16,
                    "height": 16,
                    "depth": 1,
                }
            )

    spec: dict[str, Any] = {
        "file": str(src),
        "kernel": kernel,
        "grid": list(grid),
        "threadgroup": list(threadgroup),
        "dispatch_kind": dispatch_kind,
        "fast_math": bool(fast_math),
        "buffers": buffers,
    }
    if std:
        spec["std"] = std
    if tg_memory:
        spec["threadgroup_memory"] = tg_memory
    if textures:
        spec["textures"] = textures

    if function_constants is not None:
        if function_constants:
            spec["function_constants"] = dict(function_constants)
    else:
        fcs = info.get("function_constants") or []
        if fcs:
            first = build_fc_matrix(fcs, max_combinations=1)[0]
            if first:
                spec["function_constants"] = first

    if validate:
        from airlean.checks.kernel import validate_launch_spec

        validate_launch_spec(spec)
    return spec


def synthesize_spec_matrix(
    source_path: str | Path,
    kernel: str,
    *,
    kernel_info: dict[str, Any] | None = None,
    custom_fc_values: dict[int, Sequence[Any]] | None = None,
    max_combinations: int = 64,
    **spec_kwargs: Any,
) -> list[dict[str, Any]]:
    """Synthesize one validated `LAUNCH.json` spec per `[[function_constant]]` matrix entry."""
    src = Path(source_path)
    fast_math = bool(spec_kwargs.get("fast_math", True))
    std = spec_kwargs.get("std")
    info = (
        kernel_info
        if kernel_info is not None
        else _resolve_kernel_info(src, kernel, fast_math=fast_math, std=std)
    )
    matrix = build_fc_matrix(
        info.get("function_constants") or [],
        custom_values=custom_fc_values,
        max_combinations=max_combinations,
    )
    return [
        synthesize_auto_spec(
            src,
            kernel,
            kernel_info=info,
            function_constants=fc_assign,
            **spec_kwargs,
        )
        for fc_assign in matrix
    ]
