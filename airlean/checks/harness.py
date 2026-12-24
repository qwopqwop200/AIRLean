"""Auto launch-spec & [[function_constant]] specialization matrix synthesizer."""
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

_TYPE_TO_DTYPE: dict[str, tuple[str, int]] = {
    **{k: ("bool", 1) for k in ("bool", "i1")},
    **{k: ("int8", 1) for k in ("char", "signed char", "int8", "int8_t", "i8")},
    **{k: ("uint8", 1) for k in ("uchar", "unsigned char", "uint8", "uint8_t", "u8")},
    **{k: ("int16", 2) for k in ("short", "int16", "int16_t", "i16")},
    **{k: ("uint16", 2) for k in ("ushort", "unsigned short", "uint16", "uint16_t", "u16")},
    **{k: ("float16", 2) for k in ("half", "float16", "f16")},
    **{k: ("bfloat16", 2) for k in ("bfloat", "bfloat16", "bf16")},
    **{k: ("int32", 4) for k in ("int", "int32", "int32_t", "i32")},
    **{k: ("uint32", 4) for k in ("uint", "unsigned int", "uint32", "uint32_t", "u32")},
    **{k: ("float32", 4) for k in ("float", "float32", "f32")},
    **{k: ("int64", 8) for k in ("long", "int64", "int64_t", "i64")},
    **{k: ("uint64", 8) for k in ("ulong", "unsigned long", "uint64", "uint64_t", "u64")},
}

_FC_SPEC_MAP: dict[str, tuple[str, str, tuple[Any, ...]]] = {
    **{k: ("bool", "<?", (False, True)) for k in ("bool", "i1")},
    **{k: ("char", "<b", (-1, 0, 1)) for k in ("char", "int8", "i8")},
    **{k: ("uchar", "<B", (0, 1)) for k in ("uchar", "uint8", "u8")},
    **{k: ("short", "<h", (-1, 0, 1)) for k in ("short", "int16", "i16")},
    **{k: ("ushort", "<H", (0, 1)) for k in ("ushort", "uint16", "u16")},
    **{k: ("int", "<i", (0, 1, 16)) for k in ("int", "int32", "i32")},
    **{k: ("uint", "<I", (0, 1, 16)) for k in ("uint", "uint32", "u32")},
    **{k: ("long", "<q", (0, 1)) for k in ("long", "int64", "i64")},
    **{k: ("ulong", "<Q", (0, 1)) for k in ("ulong", "uint64", "u64")},
    **{k: ("half", "<e", (0.0, 1.0)) for k in ("half", "float16", "f16")},
    **{k: ("bfloat", "bf16", (0.0, 1.0)) for k in ("bfloat", "bfloat16", "bf16")},
    **{k: ("float", "<f", (0.0, 1.0)) for k in ("float", "float32", "f32")},
}

_QUALIFIERS_RE = re.compile(r"\b(?:const|volatile|device|constant|threadgroup|thread|metal::)\b")
_VEC_SUFFIX_RE = re.compile(r"^(?:packed_)?(bool|char|uchar|short|ushort|int|uint|long|ulong|half|bfloat|float)([234])$")


def _normalize_type_token(raw: str | None) -> str:
    if not raw:
        return ""
    return re.sub(r"\s+", " ", _QUALIFIERS_RE.sub("", raw.lower()).replace("*", "").replace("&", "").strip())


def infer_buffer_dtype(arg: dict[str, Any]) -> tuple[str, int, int]:
    raw = _normalize_type_token(arg.get("type_name"))
    if (vm := _VEC_SUFFIX_RE.match(raw)):
        dtype, bsz = _TYPE_TO_DTYPE.get(vm.group(1), ("float32", 4))
        lanes = int(vm.group(2))
        return dtype, bsz, (4 if lanes == 3 and not raw.startswith("packed_") else lanes)
    if raw in _TYPE_TO_DTYPE:
        return *_TYPE_TO_DTYPE[raw], 1
    elem = _normalize_type_token(arg.get("elem"))
    if elem in _TYPE_TO_DTYPE:
        return *_TYPE_TO_DTYPE[elem], 1
    return "uint8", 1, 1


def _encode_fc_value(fc_type: str, value: Any) -> dict[str, Any]:
    tok = _normalize_type_token(fc_type)
    if tok not in _FC_SPEC_MAP:
        raise UsageError(f"unsupported function_constant type {fc_type!r}")
    mtl_type, fmt, _ = _FC_SPEC_MAP[tok]
    if mtl_type == "bool":
        val: Any = bool(value)
        raw = struct.pack("<?", val)
    elif fmt == "bf16":
        val = float(value)
        raw = struct.pack("<H", struct.unpack("<I", struct.pack("<f", val))[0] >> 16)
    elif mtl_type in ("half", "float"):
        val = float(value)
        raw = struct.pack(fmt, val)
    else:
        val = int(value)
        raw = struct.pack(fmt, val)
    return {"type": mtl_type, "value": val, "raw": base64.b64encode(raw).decode("ascii")}


def build_fc_matrix(
    function_constants: Sequence[dict[str, Any]],
    *,
    custom_values: dict[int, Sequence[Any]] | None = None,
    max_combinations: int = 64,
) -> list[dict[str, dict[str, Any]]]:
    if max_combinations < 1:
        raise UsageError(f"max_combinations must be >= 1, got {max_combinations}")
    ordered: list[tuple[int, str, list[Any]]] = []
    seen: set[int] = set()
    overrides = custom_values or {}
    for fc in sorted(function_constants, key=lambda x: int(x.get("index", 0))):
        idx = fc.get("index")
        if idx is None or isinstance(idx, bool) or not isinstance(idx, int) or idx < 0 or idx in seen:
            continue
        seen.add(idx)
        tok = _normalize_type_token(str(fc.get("type") or "bool"))
        if tok not in _FC_SPEC_MAP:
            tok = "int32" if "int" in tok else ("float32" if "float" in tok else "bool")
        vals = list(overrides[idx]) if idx in overrides else list(_FC_SPEC_MAP[tok][2])
        if not vals:
            raise UsageError(f"empty value domain for function_constant({idx})")
        ordered.append((idx, tok, vals))
    if not ordered:
        return [{}]
    domains = [[(idx, tok, v) for v in vals] for idx, tok, vals in ordered]
    return [
        {str(idx): _encode_fc_value(tok, val) for idx, tok, val in combo}
        for combo in itertools.islice(itertools.product(*domains), max_combinations)
    ]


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
    src = Path(source_path)
    info = kernel_info if kernel_info is not None else _resolve_kernel_info(src, kernel, fast_math=fast_math, std=std)
    total_threads = math.prod(grid) if dispatch_kind == "threads" else math.prod(grid) * math.prod(threadgroup)
    base_elems = max(int(default_elems), int(total_threads))

    buffers: list[dict[str, Any]] = []
    tg_memory: dict[str, int] = {}
    textures: list[dict[str, Any]] = []
    seen_buf: set[int] = set()
    for arg in info.get("args") or []:
        if arg.get("unused") or arg.get("kind") == "builtin":
            continue
        loc = arg.get("location_index")
        if loc is None or isinstance(loc, bool) or not isinstance(loc, int) or loc < 0:
            continue
        kind = arg.get("kind")
        if kind == "buffer" and loc not in seen_buf:
            seen_buf.add(loc)
            dtype, bsz, lanes = infer_buffer_dtype(arg)
            is_const = arg.get("address_space") == 2
            access = str(arg.get("access") or "").lower()
            n_elems = max(64, (256 + bsz - 1) // bsz) if is_const else base_elems * lanes
            buf_fill = ("0" if dtype == "uint8" else "1") if is_const else ("0" if access in ("write", "write_only") else fill)
            entry: dict[str, Any] = {
                "name": str(arg.get("name") or f"buf{loc}"),
                "index": loc, "shape": [n_elems], "dtype": dtype, "fill": buf_fill,
            }
            if is_const:
                entry["constant"] = True
            buffers.append(entry)
        elif kind == "threadgroup":
            _, bsz, lanes = infer_buffer_dtype(arg)
            tg_memory[str(loc)] = max(256, math.prod(threadgroup) * bsz * lanes)
        elif kind == "texture":
            textures.append({"index": loc, "type": 2, "pixel_format": 125, "width": 16, "height": 16, "depth": 1})

    spec: dict[str, Any] = {
        "file": str(src), "kernel": kernel, "grid": list(grid), "threadgroup": list(threadgroup),
        "dispatch_kind": dispatch_kind, "fast_math": bool(fast_math), "buffers": buffers,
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
    elif (fcs := info.get("function_constants") or []):
        if (first := build_fc_matrix(fcs, max_combinations=1)[0]):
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
    src = Path(source_path)
    info = (
        kernel_info
        if kernel_info is not None
        else _resolve_kernel_info(src, kernel, fast_math=bool(spec_kwargs.get("fast_math", True)), std=spec_kwargs.get("std"))
    )
    matrix = build_fc_matrix(
        info.get("function_constants") or [], custom_values=custom_fc_values, max_combinations=max_combinations
    )
    return [
        synthesize_auto_spec(src, kernel, kernel_info=info, function_constants=fc_assign, **spec_kwargs)
        for fc_assign in matrix
    ]
