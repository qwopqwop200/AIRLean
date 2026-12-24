"""Check one Metal kernel without writing a program.

`airlean kernel FILE.metal --kernel NAME --grid X,Y,Z --threadgroup X,Y,Z --buf name=4096:float32`
builds one launch from the source and the buffers, then runs it through the same stages as a
recorded launch (stage A on the GPU, stage B in the interpreter, every threadgroup). The
grid counts threads (dispatchThreads), as in mx.fast.metal_kernel and torch.mps.compile_shader.

The framework helpers check one call of a kernel made with MLX or PyTorch: they run that call
in a new process under `airlean check` and return its findings document.

    k = airlean.checks.kernel.metal_kernel(name="diff", input_names=["inp"], ...)   # mx.fast.metal_kernel
    k(inputs=[x], grid=..., ...)              # runs as usual
    doc = k.check(inputs=[x], grid=..., ...)  # this call, checked: doc["exit_code"], doc["findings"]

    lib = airlean.checks.kernel.compile_shader(source)   # torch.mps.compile_shader
    lib.diff(y, x)
    doc = lib.check("diff", y, x)
"""
from __future__ import annotations

import base64
import copy
import difflib
import hashlib
import json
import math
import os
import re
import shlex
import struct
import subprocess
import sys
import tempfile
import threading
from collections.abc import Callable, Sequence
from pathlib import Path

from airlean.dispatch import BufferBinding, Dispatch, Finding
from airlean.errors import FAIL_ON, ToolError, UsageError

# numpy dtype of each --buf dtype; bfloat16 is kept as the top half of a float32
DTYPES = ("float32", "float16", "bfloat16", "int8", "uint8", "int16", "uint16", "int32", "uint32",
          "int64", "uint64", "bool")
FILLS = "a number, arange or rand"

# MTLDataType strings and struct encodings for --fc INDEX=TYPE:VALUE
_FC_TYPES = {
    "bool": ("bool", "?"),
    "int8": ("char", "<b"),
    "uint8": ("uchar", "<B"),
    "int16": ("short", "<h"),
    "uint16": ("ushort", "<H"),
    "int32": ("int", "<i"),
    "uint32": ("uint", "<I"),
    "int64": ("long", "<q"),
    "uint64": ("ulong", "<Q"),
    "float16": ("half", "<e"),
    "float32": ("float", "<f"),
    "bfloat16": ("bfloat", "bf16"),
}

# MTLTextureType names supported by Lean's Check/Texture.lean
_TEX_TYPES = {
    "1d": 0,
    "1d_array": 1,
    "2d": 2,
    "2d_array": 3,
    "3d": 7,
    "buffer_1d": 9,
}


def _build_pixel_formats() -> dict[str, int]:
    """The 36 MTLPixelFormat names modelled by lean/AIRLean/Check/Texture.lean."""
    out: dict[str, int] = {}
    for ch, b8, b16, b32 in (("r", 0, 20, 53), ("rg", 20, 60, 103), ("rgba", 60, 110, 123)):
        out[f"{ch}8unorm"] = 10 + b8
        out[f"{ch}8snorm"] = 12 + b8
        out[f"{ch}8uint"] = 13 + b8
        out[f"{ch}8sint"] = 14 + b8
        out[f"{ch}16unorm"] = b16
        out[f"{ch}16snorm"] = b16 + 2
        out[f"{ch}16uint"] = b16 + 3
        out[f"{ch}16sint"] = b16 + 4
        out[f"{ch}16float"] = b16 + 5
        out[f"{ch}32uint"] = b32
        out[f"{ch}32sint"] = b32 + 1
        out[f"{ch}32float"] = b32 + 2
    return out


PIXEL_FORMATS = _build_pixel_formats()
_LOCAL_INCLUDE_RE = re.compile(r'^\s*#\s*include\s*"([^"]+)"', re.M)
_ANGLE_INCLUDE_RE = re.compile(r'^\s*#\s*include\s*<([^>]+)>', re.M)


def dims(s: str) -> tuple:
    """'4096', '64,64' or '64x64x1' -> a 3-tuple of positive ints (missing ones are 1)."""
    try:
        v = [int(x) for x in re.split(r"[,x]", s.strip())]
    except ValueError:
        raise UsageError(f"bad size {s!r}: give up to three positive integers, e.g. 64,64") from None
    if not 1 <= len(v) <= 3 or min(v) < 1:
        raise UsageError(f"bad size {s!r}: give up to three positive integers, e.g. 64,64")
    return tuple(v + [1] * (3 - len(v)))


def buffer_bytes(spec: str) -> tuple[str, bytes]:
    """--buf NAME=SHAPE:DTYPE[:FILL] or NAME=FILE.npy -> (NAME, the buffer's bytes). FILL is a
    number (every element), arange (0, 1, 2, ...) or rand (seeded, in [0, 1) for floats and
    [0, 100) for integers); the default is 0."""
    import numpy as np
    name, eq, rest = spec.partition("=")
    if not eq or not name:
        raise UsageError(f"bad --buf {spec!r}: give NAME=SHAPE:DTYPE[:FILL] or NAME=FILE.npy")
    if rest.endswith(".npy"):
        try:
            return name, np.ascontiguousarray(np.load(rest, allow_pickle=False)).tobytes()
        except (OSError, ValueError) as e:
            raise UsageError(f"--buf {name}: cannot read {rest}: {e}") from None
    shape, _, rest = rest.partition(":")
    dtype, _, fill = rest.partition(":")
    if dtype not in DTYPES:
        raise UsageError(f"--buf {name}: unknown dtype {dtype!r} (dtypes: {', '.join(DTYPES)})")
    if not shape:
        raise UsageError(f"--buf {name}: no shape, e.g. {name}=4096:{dtype}")
    n = math.prod(dims(shape))
    work = "float32" if dtype == "bfloat16" else dtype
    if fill in ("", "0"):
        a = np.zeros(n, work)
    elif fill == "arange":
        a = np.arange(n).astype(work)
    elif fill == "rand":
        rng = np.random.default_rng(0)
        a = (rng.random(n) if np.dtype(work).kind == "f" else rng.integers(0, 100, n)).astype(work)
    else:
        try:
            a = np.full(n, float(fill) if np.dtype(work).kind == "f" else int(fill), work)
        except (ValueError, OverflowError):
            raise UsageError(f"--buf {name}: bad fill {fill!r} ({FILLS})") from None
    if dtype == "bfloat16":
        a = (a.view(np.uint32) >> 16).astype(np.uint16)
    return name, a.tobytes()


def parse_define(spec: str) -> tuple[str, str | None]:
    """Parse `-D NAME` or `-D NAME=VALUE` into (NAME, value-or-None)."""
    if not spec or not spec.strip():
        raise UsageError(f"bad -D/--define {spec!r}: give NAME or NAME=VALUE")
    name, eq, val = spec.partition("=")
    name = name.strip()
    if not re.fullmatch(r"[A-Za-z_]\w*", name):
        raise UsageError(f"bad -D/--define macro name {name!r}")
    return (name, val) if eq else (name, None)


def parse_fc(spec: str) -> tuple[str, dict]:
    """Parse `--fc INDEX=TYPE:VALUE` into (str(index), {type, value, raw})."""
    idx_s, eq, rest = spec.partition("=")
    if not eq or not idx_s.strip().isdigit():
        raise UsageError(f"bad --fc {spec!r}: give INDEX=TYPE:VALUE (e.g. 0=bool:true or 1=uint32:16)")
    dtype, col, val_s = rest.partition(":")
    dtype = dtype.strip().lower()
    if not col or dtype not in _FC_TYPES:
        raise UsageError(f"--fc {idx_s}: unknown type {dtype!r} (types: {', '.join(sorted(_FC_TYPES))})")
    mtl_type, fmt = _FC_TYPES[dtype]
    val_s = val_s.strip()
    try:
        if dtype == "bool":
            low = val_s.lower()
            if low in ("true", "1"):
                py_val, raw = True, struct.pack("?", True)
            elif low in ("false", "0"):
                py_val, raw = False, struct.pack("?", False)
            else:
                raise ValueError("expected true/false/1/0")
        elif dtype in ("float16", "float32", "bfloat16"):
            fv = float(val_s)
            if fmt == "bf16":
                raw = struct.pack("<H", struct.unpack("<I", struct.pack("<f", fv))[0] >> 16)
            else:
                raw = struct.pack(fmt, fv)
            if math.isnan(fv):
                py_val = "nan"
            elif math.isinf(fv):
                py_val = "inf" if fv > 0 else "-inf"
            else:
                py_val = fv
        else:
            iv = int(val_s, 0)
            py_val, raw = iv, struct.pack(fmt, iv)
    except (ValueError, struct.error, OverflowError) as e:
        raise UsageError(f"--fc {idx_s}: bad {dtype} value {val_s!r}: {e}") from None
    return str(int(idx_s)), {"type": mtl_type, "value": py_val, "raw": base64.b64encode(raw).decode()}


def parse_tgmem(spec: str) -> tuple[str, int]:
    """Parse `--tgmem INDEX=BYTES` into (str(index), positive_bytes)."""
    idx_s, eq, size_s = spec.partition("=")
    if not eq or not idx_s.strip().isdigit():
        raise UsageError(f"bad --tgmem {spec!r}: give INDEX=BYTES (e.g. 0=1024)")
    try:
        n = int(size_s.strip(), 0)
    except ValueError:
        raise UsageError(f"bad --tgmem {spec!r}: BYTES must be a positive integer") from None
    if n < 1:
        raise UsageError(f"bad --tgmem {spec!r}: BYTES must be positive")
    return str(int(idx_s)), n


def parse_tex(spec: str) -> dict:
    """Parse `--tex INDEX=WxH[xD][:FORMAT[:TYPE]]` into a recording texture descriptor dict."""
    idx_s, eq, rest = spec.partition("=")
    if not eq or not idx_s.strip().isdigit():
        raise UsageError(f"bad --tex {spec!r}: give INDEX=WxH[xD][:FORMAT[:TYPE]] (e.g. 0=64x64:rgba32float:2d)")
    parts = rest.split(":")
    if not 1 <= len(parts) <= 3:
        raise UsageError(f"bad --tex {spec!r}: give INDEX=WxH[xD][:FORMAT[:TYPE]]")
    w, h, d = dims(parts[0])
    fmt_s = parts[1].strip().lower() if len(parts) >= 2 and parts[1].strip() else "rgba32float"
    if fmt_s.isdigit():
        pixel_format = int(fmt_s)
    elif fmt_s in PIXEL_FORMATS:
        pixel_format = PIXEL_FORMATS[fmt_s]
    else:
        raise UsageError(f"--tex {idx_s}: unknown pixel format {fmt_s!r} (e.g. rgba32float, r32float, rgba8unorm)")
    type_s = parts[2].strip().lower() if len(parts) >= 3 and parts[2].strip() else ("3d" if d > 1 else "2d")
    if type_s.isdigit():
        tex_type = int(type_s)
    elif type_s in _TEX_TYPES:
        tex_type = _TEX_TYPES[type_s]
    else:
        raise UsageError(f"--tex {idx_s}: unknown texture type {type_s!r} (types: {', '.join(sorted(_TEX_TYPES))})")
    return {
        "index": int(idx_s),
        "type": tex_type,
        "pixel_format": pixel_format,
        "width": w,
        "height": h,
        "depth": d,
        "mipmap_levels": 1,
        "array_length": 1,
        "storage": 0,
        "usage": 0,
    }


def _collect_local_includes(path: Path, include_dirs: tuple[Path, ...]) -> list[tuple[str, bytes]]:
    """Collect transitively included local headers (`#include "..."` and `#include <...>`
    resolved via `include_dirs` / source parent) for cache invalidation."""
    seen: set[Path] = set()
    out: list[tuple[str, bytes]] = []
    src = path.resolve()
    search = [src.parent, *include_dirs]

    def walk(cur: Path) -> None:
        if cur in seen or not cur.is_file():
            return
        seen.add(cur)
        raw = cur.read_bytes()
        out.append((str(cur), raw))
        text = raw.decode("utf-8", errors="replace")
        for inc in _LOCAL_INCLUDE_RE.findall(text):
            for base in [cur.parent, *search]:
                cand = (base / inc).resolve()
                if cand.is_file():
                    walk(cand)
                    break
        for inc in _ANGLE_INCLUDE_RE.findall(text):
            for base in search:
                cand = (base / inc).resolve()
                if cand.is_file():
                    walk(cand)
                    break

    walk(src)
    return out


def compile_to_metallib(path: Path, *, include_dirs: tuple[Path, ...] = (),
                        defines: dict[str, str | None] | None = None,
                        std: str | None = None, fast_math: bool = True,
                        extra_flags: list[str] | tuple[str, ...] = ()) -> Path:
    """Compile a Metal source file (with -I/-D/local #include/compile flags) into a cached
    `.metallib` so both Stage A (GPU replay) and Stage B (AIR extraction) see the exact binary."""
    from airlean.air.compile import _repo_out, _run, _std_flag, toolchain_version
    src = path.resolve()
    flags = ["-x", "metal", "-c", "-gline-tables-only"]
    flags.append("-ffast-math" if fast_math else "-fno-fast-math")
    if std:
        flags.append(_std_flag(std))
    for d in [src.parent, *include_dirs]:
        flags.append(f"-I{d.resolve()}")
    for k, v in sorted((defines or {}).items()):
        flags.append(f"-D{k}" if v is None else f"-D{k}={v}")
    flags.extend(extra_flags)

    h = hashlib.sha256()
    h.update(toolchain_version().encode() + b"\0")
    h.update("\0".join(flags).encode() + b"\0")
    for p_str, raw in _collect_local_includes(src, include_dirs):
        h.update(p_str.encode() + b"\0" + raw + b"\0")
    key = h.hexdigest()[:24]

    cache = _repo_out() / "cache" / "kernel_metallib"
    cache.mkdir(parents=True, exist_ok=True)
    out = cache / f"{src.stem}_{key}.metallib"
    if out.exists() and out.stat().st_size > 0:
        return out
    tid = f"{os.getpid()}.{threading.get_ident()}"
    air_tmp = out.with_suffix(f".tmp{tid}.air")
    lib_tmp = out.with_suffix(f".tmp{tid}.metallib")
    try:
        _run("metal", [*flags, str(src), "-o", str(air_tmp)])
        _run("metallib", [str(air_tmp), "-o", str(lib_tmp)])
        os.replace(lib_tmp, out)
    finally:
        for tmp in (air_tmp, lib_tmp):
            tmp.unlink(missing_ok=True)
    return out


def _slots_from_info(info: dict, kernel: str) -> tuple[dict, dict, dict, list[int]]:
    bufs, tgs, texs, samps = {}, {}, {}, []
    for a in info["args"]:
        if a["unused"] or a["kind"] == "builtin":
            continue
        name = a["name"] or str(a["location_index"])
        idx = a["location_index"]
        kind = a["kind"]
        if kind == "buffer":
            bufs[name] = idx
        elif kind == "threadgroup":
            tgs[name] = idx
        elif kind == "texture":
            texs[name] = idx
        elif kind == "sampler":
            samps.append(idx)
        else:
            raise UsageError(f"argument {a['name']!r} of {kernel} is a {kind} argument; "
                             f"`airlean kernel` binds buffers, threadgroup memory, textures, and samplers")
    return bufs, tgs, texs, sorted(set(samps))


def _kernel_info(ll, kernel: str) -> dict:
    """Return Lean `airinfo.kernel(ll, kernel)`, raising UsageError when unavailable."""
    from airlean.errors import Unsupported
    from airlean.lean import airinfo
    try:
        return airinfo.kernel(ll, kernel)
    except Unsupported as e:
        raise UsageError(f"no kernel {kernel!r} in the source ({e})") from None


def kernel_slots(ll, kernel: str) -> tuple[dict, dict, dict, list[int]]:
    """Return `(buffers, tg_slots, tex_slots, sampler_slots)` of `kernel`'s used arguments in `ll`."""
    return _slots_from_info(_kernel_info(ll, kernel), kernel)


# --------------------------------------------------------------------------- LAUNCH.json schema, struct packing & AirInfo validation

# MSL scalar and vector layout table for `pack_struct_fields`:
# type -> (size_bytes, align_bytes, struct_fmt_or_special, lanes, kind)
# MSL 3-component vectors (`float3`, `uint3`, `int3`) have sizeof == alignof == 16 (4-byte trailing pad).
_STRUCT_FIELD_SPECS: dict[str, tuple[int, int, str, int, str]] = {
    "bool": (1, 1, "<?", 1, "bool"),
    "i8": (1, 1, "<b", 1, "int"),
    "u8": (1, 1, "<B", 1, "int"),
    "i16": (2, 2, "<h", 1, "int"),
    "u16": (2, 2, "<H", 1, "int"),
    "f16": (2, 2, "<e", 1, "float"),
    "bf16": (2, 2, "bf16", 1, "float"),
    "i32": (4, 4, "<i", 1, "int"),
    "u32": (4, 4, "<I", 1, "int"),
    "f32": (4, 4, "<f", 1, "float"),
    "i64": (8, 8, "<q", 1, "int"),
    "u64": (8, 8, "<Q", 1, "int"),
    "f64": (8, 8, "<d", 1, "float"),
    "float2": (8, 8, "<2f", 2, "float"),
    "float3": (16, 16, "<3f", 3, "float"),
    "float4": (16, 16, "<4f", 4, "float"),
    "uint2": (8, 8, "<2I", 2, "int"),
    "uint3": (16, 16, "<3I", 3, "int"),
    "uint4": (16, 16, "<4I", 4, "int"),
    "int2": (8, 8, "<2i", 2, "int"),
    "int3": (16, 16, "<3i", 3, "int"),
    "int4": (16, 16, "<4i", 4, "int"),
}

_STRUCT_FIELD_KEYS = frozenset({"name", "type", "value"})

_LAUNCH_SPEC_KEYS = frozenset({
    "$schema",
    "file",
    "source",
    "kernel",
    "grid",
    "threadgroup",
    "dispatch_kind",
    "buffers",
    "threadgroup_memory",
    "function_constants",
    "textures",
    "include",
    "define",
    "defines",
    "fast_math",
    "std",
    "math_mode",
    "fp32_math",
    "compile_flags",
})

_BUFFER_OBJ_KEYS = frozenset({
    "name",
    "index",
    "constant",
    "fields",
    "hex",
    "values",
    "dtype",
    "type",
    "shape",
    "fill",
    "file",
    "access",
    "type_name",
})

_BUFFER_PAYLOAD_KEYS = ("fields", "hex", "values", "shape", "file")

_ACCESS_CANON: dict[str, str] = {
    "read": "read_only",
    "read_only": "read_only",
    "readonly": "read_only",
    "write": "write_only",
    "write_only": "write_only",
    "writeonly": "write_only",
    "read_write": "read_write",
    "readwrite": "read_write",
}

_CANON_TYPE_NAMES: dict[str, str] = {
    "bool": "bool",
    "char": "i8", "signed char": "i8", "int8": "i8", "int8_t": "i8", "i8": "i8",
    "uchar": "u8", "unsigned char": "u8", "uint8": "u8", "uint8_t": "u8", "u8": "u8",
    "short": "i16", "int16": "i16", "int16_t": "i16", "i16": "i16",
    "ushort": "u16", "unsigned short": "u16", "uint16": "u16", "uint16_t": "u16", "u16": "u16",
    "half": "f16", "float16": "f16", "f16": "f16",
    "bfloat": "bf16", "bfloat16": "bf16", "bf16": "bf16",
    "int": "i32", "int32": "i32", "int32_t": "i32", "i32": "i32",
    "uint": "u32", "unsigned int": "u32", "uint32": "u32", "uint32_t": "u32", "u32": "u32",
    "float": "f32", "float32": "f32", "f32": "f32",
    "long": "i64", "int64": "i64", "int64_t": "i64", "i64": "i64",
    "ulong": "u64", "unsigned long": "u64", "uint64": "u64", "uint64_t": "u64", "u64": "u64",
    "double": "f64", "float64": "f64", "f64": "f64",
    "float2": "float2", "float3": "float3", "float4": "float4",
    "uint2": "uint2", "uint3": "uint3", "uint4": "uint4",
    "int2": "int2", "int3": "int3", "int4": "int4",
}

_SCALAR_PACK_MAP: dict[str, tuple[str, str]] = {
    "bool": ("<?", "bool"),
    "i8": ("<b", "int"), "int8": ("<b", "int"),
    "u8": ("<B", "int"), "uint8": ("<B", "int"),
    "i16": ("<h", "int"), "int16": ("<h", "int"),
    "u16": ("<H", "int"), "uint16": ("<H", "int"),
    "f16": ("<e", "float"), "float16": ("<e", "float"),
    "bf16": ("bf16", "float"), "bfloat16": ("bf16", "float"),
    "i32": ("<i", "int"), "int32": ("<i", "int"),
    "u32": ("<I", "int"), "uint32": ("<I", "int"),
    "f32": ("<f", "float"), "float32": ("<f", "float"),
    "i64": ("<q", "int"), "int64": ("<q", "int"),
    "u64": ("<Q", "int"), "uint64": ("<Q", "int"),
    "f64": ("<d", "float"), "float64": ("<d", "float"),
}


def _pack_bf16_scalar(v: float) -> bytes:
    return struct.pack("<H", struct.unpack("<I", struct.pack("<f", float(v)))[0] >> 16)


def pack_struct_fields(fields: Sequence[dict]) -> bytes:
    """Pack MSL-aligned struct fields for a `constant` parameter buffer into little-endian bytes.

    Supports scalar and vector types (`bool, i8, u8, i16, u16, f16, bf16, i32, u32, f32, i64,
    u64, f64, float2..4, uint2..4, int2..4`) with natural MSL member alignment, 16-byte size and
    alignment for 3-component vectors, and final struct tail alignment to `max_align`.
    """
    if not isinstance(fields, Sequence) or isinstance(fields, (str, bytes, bytearray)):
        raise UsageError(f"struct fields must be a list of field objects, got {type(fields).__name__}")
    out = bytearray()
    max_align = 1
    for idx, f in enumerate(fields):
        if not isinstance(f, dict):
            raise UsageError(f"fields[{idx}]: expected an object, got {type(f).__name__}")
        bad_keys = sorted(set(f) - _STRUCT_FIELD_KEYS)
        if bad_keys:
            raise UsageError(
                f"fields[{idx}]: unknown key(s) {', '.join(bad_keys)} "
                f"(valid: {', '.join(sorted(_STRUCT_FIELD_KEYS))})"
            )
        label = f"fields[{idx}] ({f['name']})" if isinstance(f.get("name"), str) and f.get("name") else f"fields[{idx}]"
        if "name" in f and (not isinstance(f["name"], str) or not f["name"]):
            raise UsageError(f"fields[{idx}]: 'name' must be a non-empty string")
        ftype = f.get("type")
        if not isinstance(ftype, str) or ftype not in _STRUCT_FIELD_SPECS:
            raise UsageError(
                f"{label}: unknown field type {ftype!r} "
                f"(valid: {', '.join(_STRUCT_FIELD_SPECS)})"
            )
        if "value" not in f:
            raise UsageError(f"{label}: missing required 'value'")
        val = f["value"]
        size, align, fmt, lanes, kind = _STRUCT_FIELD_SPECS[ftype]
        pad = (align - (len(out) % align)) % align
        if pad:
            out.extend(b"\x00" * pad)
        if align > max_align:
            max_align = align
        try:
            if lanes == 1:
                if kind == "bool":
                    if not isinstance(val, bool):
                        raise UsageError(f"{label}: 'bool' field requires a boolean value, got {val!r}")
                    raw = struct.pack(fmt, val)
                elif kind == "int":
                    if isinstance(val, bool) or not isinstance(val, int):
                        raise UsageError(f"{label}: {ftype!r} field requires an integer value, got {val!r}")
                    raw = struct.pack(fmt, val)
                else:
                    if isinstance(val, bool) or not isinstance(val, (int, float)):
                        raise UsageError(f"{label}: {ftype!r} field requires a numeric value, got {val!r}")
                    raw = _pack_bf16_scalar(val) if fmt == "bf16" else struct.pack(fmt, float(val))
            else:
                if not isinstance(val, (list, tuple)) or len(val) != lanes:
                    raise UsageError(
                        f"{label}: {ftype!r} field requires a list of {lanes} numbers, got {val!r}"
                    )
                coerced = []
                for li, item in enumerate(val):
                    if kind == "int":
                        if isinstance(item, bool) or not isinstance(item, int):
                            raise UsageError(
                                f"{label}[{li}]: {ftype!r} lane requires an integer, got {item!r}"
                            )
                        coerced.append(item)
                    else:
                        if isinstance(item, bool) or not isinstance(item, (int, float)):
                            raise UsageError(
                                f"{label}[{li}]: {ftype!r} lane requires a number, got {item!r}"
                            )
                        coerced.append(float(item))
                raw = struct.pack(fmt, *coerced)
                if len(raw) < size:
                    raw += b"\x00" * (size - len(raw))
        except (struct.error, OverflowError, ValueError) as exc:
            raise UsageError(f"{label}: cannot pack {val!r} as {ftype}: {exc}") from None
        out.extend(raw)
    tail = (max_align - (len(out) % max_align)) % max_align
    if tail:
        out.extend(b"\x00" * tail)
    return bytes(out)


def _pack_values_list(values: Sequence, dtype: str, label: str) -> bytes:
    """Pack a JSON list of scalar values according to `dtype`."""
    spec = _SCALAR_PACK_MAP.get(dtype.lower())
    if spec is None:
        raise UsageError(f"{label}: unsupported dtype {dtype!r} for 'values'")
    fmt, kind = spec
    out = bytearray()
    for i, val in enumerate(values):
        try:
            if kind == "bool":
                if not isinstance(val, bool):
                    raise UsageError(f"{label}.values[{i}]: expected bool, got {val!r}")
                out.extend(struct.pack(fmt, val))
            elif kind == "int":
                if isinstance(val, bool) or not isinstance(val, int):
                    raise UsageError(f"{label}.values[{i}]: expected integer for {dtype}, got {val!r}")
                out.extend(struct.pack(fmt, val))
            else:
                if isinstance(val, bool) or not isinstance(val, (int, float)):
                    raise UsageError(f"{label}.values[{i}]: expected number for {dtype}, got {val!r}")
                out.extend(_pack_bf16_scalar(val) if fmt == "bf16" else struct.pack(fmt, float(val)))
        except (struct.error, OverflowError, ValueError) as exc:
            raise UsageError(f"{label}.values[{i}]: cannot pack {val!r} as {dtype}: {exc}") from None
    return bytes(out)


def _validate_buf_string(spec: str, label: str) -> None:
    """Validate a string buffer spec without allocating large numpy arrays."""
    name, eq, rest = spec.partition("=")
    if not eq or not name:
        raise UsageError(f"{label}: bad buffer spec {spec!r}: give NAME=SHAPE:DTYPE[:FILL] or NAME=FILE.npy")
    if rest.endswith(".npy"):
        return
    shape, _, tail = rest.partition(":")
    dtype, _, fill = tail.partition(":")
    if dtype not in DTYPES:
        raise UsageError(f"{label} ({name}): unknown dtype {dtype!r} (dtypes: {', '.join(DTYPES)})")
    if not shape:
        raise UsageError(f"{label} ({name}): no shape, e.g. {name}=4096:{dtype}")
    dims(shape)
    if fill not in ("", "0", "arange", "rand"):
        is_float = dtype in ("float32", "float16", "bfloat16")
        try:
            float(fill) if is_float else int(fill)
        except ValueError:
            raise UsageError(f"{label} ({name}): bad fill {fill!r} ({FILLS})") from None


def buffer_entry_bytes(entry: str | dict, *, base_dir: Path | None = None) -> tuple[str, bytes]:
    """Convert a `LAUNCH.json` buffer entry (string spec or object with `fields`/`hex`/`values`/
    `shape`/`file`) into `(name_or_index, bytes)`."""
    if isinstance(entry, str):
        return buffer_bytes(entry)
    if not isinstance(entry, dict):
        raise UsageError(f"buffer entry must be a string or object, got {type(entry).__name__}")
    key = entry["name"] if isinstance(entry.get("name"), str) and entry.get("name") else str(entry["index"])
    if "fields" in entry:
        return key, pack_struct_fields(entry["fields"])
    if "hex" in entry:
        try:
            return key, bytes.fromhex(entry["hex"])
        except ValueError as exc:
            raise UsageError(f"buffer {key!r}: invalid hex data: {exc}") from None
    if "file" in entry:
        fp = Path(entry["file"])
        if base_dir is not None and not fp.is_absolute():
            fp = base_dir / fp
        return buffer_bytes(f"{key}={fp}")
    if "values" in entry:
        dtype = entry.get("dtype") or entry.get("type")
        if not isinstance(dtype, str) or not dtype:
            raise UsageError(f"buffer {key!r}: 'values' requires 'dtype' or 'type'")
        return key, _pack_values_list(entry["values"], dtype, f"buffer {key!r}")
    if "shape" in entry:
        dtype = entry.get("dtype") or entry.get("type")
        if not isinstance(dtype, str) or dtype not in DTYPES:
            raise UsageError(f"buffer {key!r}: unknown or missing dtype {dtype!r} (dtypes: {', '.join(DTYPES)})")
        sh = entry["shape"]
        sh_str = sh if isinstance(sh, str) else "x".join(str(x) for x in _parse_dims_value(sh, f"buffer {key!r}.shape"))
        fill = entry.get("fill")
        spec_str = f"{key}={sh_str}:{dtype}" + (f":{fill}" if fill is not None else "")
        return buffer_bytes(spec_str)
    raise UsageError(
        f"buffer {key!r}: object entry must specify one of {', '.join(_BUFFER_PAYLOAD_KEYS)}"
    )


def _validate_defines_spec(raw, key_name: str) -> None:
    if isinstance(raw, list):
        for i, item in enumerate(raw):
            if not isinstance(item, str) or not item.strip():
                raise UsageError(f"{key_name}[{i}]: expected non-empty macro string")
            parse_define(item)
    elif isinstance(raw, dict):
        for k, v in raw.items():
            if not isinstance(k, str) or not re.fullmatch(r"[A-Za-z_]\w*", k):
                raise UsageError(f"{key_name}: invalid macro name {k!r}")
            if v is not None and not isinstance(v, (str, int, float, bool)):
                raise UsageError(f"{key_name}[{k!r}]: expected string, number, bool, or null")
    else:
        raise UsageError(f"{key_name}: expected a list of macro strings or an object mapping names to values")


def validate_launch_spec(spec: dict, *, require_required: bool = True) -> dict:
    """Strictly validate a `LAUNCH.json` launch specification against `docs/schema/kernel-spec-v1.json`.

    Raises `UsageError` with actionable messages on unknown keys, invalid types, non-positive
    dimensions, duplicate/negative buffer indices, or invalid struct `fields`.
    """
    if not isinstance(spec, dict):
        raise UsageError(f"launch spec must be a JSON object, got {type(spec).__name__}")

    unknown = sorted(set(spec) - _LAUNCH_SPEC_KEYS)
    if unknown:
        hints = []
        for k in unknown:
            near = difflib.get_close_matches(k, sorted(_LAUNCH_SPEC_KEYS), n=1)
            hints.append(f"{k!r} (did you mean {near[0]!r}?)" if near else repr(k))
        raise UsageError(
            f"unknown launch spec key(s): {', '.join(hints)}; "
            f"valid keys: {', '.join(sorted(_LAUNCH_SPEC_KEYS))}"
        )

    if require_required:
        missing_req = [k for k in ("kernel", "grid", "threadgroup") if k not in spec]
        if missing_req:
            raise UsageError(f"launch spec missing required key(s): {', '.join(missing_req)}")

    for sk in ("$schema", "file", "source", "kernel", "std"):
        if sk in spec:
            v = spec[sk]
            if not isinstance(v, str) or (sk != "$schema" and not v.strip()):
                raise UsageError(f"launch spec {sk!r} must be a non-empty string")

    if "grid" in spec:
        _parse_dims_value(spec["grid"], "grid")
    if "threadgroup" in spec:
        _parse_dims_value(spec["threadgroup"], "threadgroup")

    if "dispatch_kind" in spec and spec["dispatch_kind"] not in ("threads", "threadgroups"):
        raise UsageError(
            f"launch spec 'dispatch_kind' must be 'threads' or 'threadgroups', got {spec['dispatch_kind']!r}"
        )
    if "fast_math" in spec and not isinstance(spec["fast_math"], bool):
        raise UsageError(f"launch spec 'fast_math' must be a boolean, got {type(spec['fast_math']).__name__}")
    if "math_mode" in spec and spec["math_mode"] not in _MATH_MODE_INT:
        raise UsageError(
            f"launch spec 'math_mode' must be one of safe, relaxed, fast; got {spec['math_mode']!r}"
        )
    if "fp32_math" in spec and spec["fp32_math"] not in _FP32_MATH_INT:
        raise UsageError(
            f"launch spec 'fp32_math' must be 'fast' or 'precise'; got {spec['fp32_math']!r}"
        )

    for lk in ("include", "compile_flags"):
        if lk in spec:
            val = spec[lk]
            if not isinstance(val, list) or any(not isinstance(x, str) or not x for x in val):
                raise UsageError(f"launch spec {lk!r} must be a list of non-empty strings")

    if "define" in spec:
        _validate_defines_spec(spec["define"], "define")
    if "defines" in spec:
        _validate_defines_spec(spec["defines"], "defines")

    if "threadgroup_memory" in spec:
        tgm = spec["threadgroup_memory"]
        if isinstance(tgm, dict):
            for k, v in tgm.items():
                if not isinstance(k, str) or not k.isdigit():
                    raise UsageError(f"threadgroup_memory: slot key {k!r} must be a non-negative integer string")
                if isinstance(v, bool) or not isinstance(v, int) or v < 1:
                    raise UsageError(f"threadgroup_memory[{k!r}]: byte length must be a positive integer, got {v!r}")
        elif isinstance(tgm, list):
            for i, item in enumerate(tgm):
                if not isinstance(item, str):
                    raise UsageError(f"threadgroup_memory[{i}]: expected 'INDEX=BYTES' string")
                parse_tgmem(item)
        else:
            raise UsageError("launch spec 'threadgroup_memory' must be an object or list of 'INDEX=BYTES' strings")

    if "function_constants" in spec:
        fcs = spec["function_constants"]
        if isinstance(fcs, dict):
            for k, v in fcs.items():
                if not isinstance(k, str) or not k.isdigit():
                    raise UsageError(f"function_constants: index key {k!r} must be a non-negative integer string")
                if isinstance(v, str):
                    parse_fc(f"{k}={v}")
                elif isinstance(v, dict):
                    bad_fc = sorted(set(v) - {"type", "value", "raw"})
                    if bad_fc or not isinstance(v.get("type"), str) or not isinstance(v.get("raw"), str):
                        raise UsageError(
                            f"function_constants[{k!r}]: encoded object must have string 'type' and 'raw' "
                            f"(optional 'value')"
                        )
                else:
                    raise UsageError(
                        f"function_constants[{k!r}]: expected 'TYPE:VALUE' string or encoded object"
                    )
        elif isinstance(fcs, list):
            for i, item in enumerate(fcs):
                if not isinstance(item, str):
                    raise UsageError(f"function_constants[{i}]: expected 'INDEX=TYPE:VALUE' string")
                parse_fc(item)
        else:
            raise UsageError(
                "launch spec 'function_constants' must be an object or list of 'INDEX=TYPE:VALUE' strings"
            )

    if "textures" in spec:
        texs = spec["textures"]
        if not isinstance(texs, list):
            raise UsageError("launch spec 'textures' must be a list")
        for i, t in enumerate(texs):
            if isinstance(t, str):
                parse_tex(t)
            elif isinstance(t, dict):
                for rk in ("index", "type", "pixel_format", "width", "height"):
                    val = t.get(rk)
                    if isinstance(val, bool) or not isinstance(val, int):
                        raise UsageError(f"textures[{i}].{rk}: expected integer")
                    if rk in ("width", "height") and val < 1:
                        raise UsageError(f"textures[{i}].{rk}: must be positive")
                    if rk in ("index", "type", "pixel_format") and val < 0:
                        raise UsageError(f"textures[{i}].{rk}: must be non-negative")
            else:
                raise UsageError(f"textures[{i}]: expected string or object")

    if "buffers" in spec:
        bufs = spec["buffers"]
        if not isinstance(bufs, list):
            raise UsageError("launch spec 'buffers' must be a list")
        seen_indices: set[int] = set()
        for i, b in enumerate(bufs):
            label = f"buffers[{i}]"
            if isinstance(b, str):
                _validate_buf_string(b, label)
                bkey = b.partition("=")[0]
                if bkey.isdigit():
                    idx = int(bkey)
                    if idx in seen_indices:
                        raise UsageError(f"{label}: duplicate buffer index {idx}")
                    seen_indices.add(idx)
            elif isinstance(b, dict):
                bad_b = sorted(set(b) - _BUFFER_OBJ_KEYS)
                if bad_b:
                    raise UsageError(
                        f"{label}: unknown buffer key(s) {', '.join(bad_b)} "
                        f"(valid: {', '.join(sorted(_BUFFER_OBJ_KEYS))})"
                    )
                if "name" not in b and "index" not in b:
                    raise UsageError(f"{label}: buffer object must set 'name' or 'index'")
                if "name" in b and (not isinstance(b["name"], str) or not b["name"].strip()):
                    raise UsageError(f"{label}.name: must be a non-empty string")
                if "index" in b:
                    bi = b["index"]
                    if isinstance(bi, bool) or not isinstance(bi, int) or bi < 0:
                        raise UsageError(f"{label}.index: must be a non-negative integer, got {bi!r}")
                    if bi in seen_indices:
                        raise UsageError(f"{label}: duplicate buffer index {bi}")
                    seen_indices.add(bi)
                if "constant" in b and not isinstance(b["constant"], bool):
                    raise UsageError(f"{label}.constant: must be a boolean")
                if "access" in b and b["access"] not in ("read_only", "write_only", "read_write"):
                    raise UsageError(
                        f"{label}.access: must be one of read_only, write_only, read_write; got {b['access']!r}"
                    )
                if "type_name" in b and (not isinstance(b["type_name"], str) or not b["type_name"].strip()):
                    raise UsageError(f"{label}.type_name: must be a non-empty string")
                payloads = [k for k in _BUFFER_PAYLOAD_KEYS if k in b]
                if len(payloads) == 0:
                    raise UsageError(
                        f"{label}: buffer object must specify one of {', '.join(_BUFFER_PAYLOAD_KEYS)}"
                    )
                if len(payloads) > 1:
                    raise UsageError(
                        f"{label}: buffer object specifies conflicting payload keys: {', '.join(payloads)}"
                    )
                if "fields" in b:
                    if not isinstance(b["fields"], list) or len(b["fields"]) == 0:
                        raise UsageError(f"{label}.fields: must be a non-empty list of struct field objects")
                    pack_struct_fields(b["fields"])
                elif "hex" in b:
                    hx = b["hex"]
                    if not isinstance(hx, str) or len(hx) % 2 != 0:
                        raise UsageError(f"{label}.hex: must be an even-length hexadecimal string")
                    try:
                        bytes.fromhex(hx)
                    except ValueError as exc:
                        raise UsageError(f"{label}.hex: invalid hexadecimal data: {exc}") from None
                elif "values" in b:
                    if not isinstance(b["values"], list):
                        raise UsageError(f"{label}.values: must be a list")
                    dt = b.get("dtype") or b.get("type")
                    if not isinstance(dt, str) or dt.lower() not in _SCALAR_PACK_MAP:
                        raise UsageError(f"{label}: 'values' requires a valid scalar 'dtype' or 'type'")
                    _pack_values_list(b["values"], dt, label)
                elif "shape" in b:
                    _parse_dims_value(b["shape"], f"{label}.shape")
                    dt = b.get("dtype") or b.get("type")
                    if not isinstance(dt, str) or dt not in DTYPES:
                        raise UsageError(f"{label}: 'shape' requires 'dtype' in {', '.join(DTYPES)}")
                    if "fill" in b and (isinstance(b["fill"], bool) or not isinstance(b["fill"], (str, int, float))):
                        raise UsageError(f"{label}.fill: must be a string or number")
                elif "file" in b:
                    if not isinstance(b["file"], str) or not b["file"].strip():
                        raise UsageError(f"{label}.file: must be a non-empty string")
            else:
                raise UsageError(f"{label}: expected a string or object, got {type(b).__name__}")

    return spec


def _normalize_access(raw: str | None) -> str | None:
    if not isinstance(raw, str) or not raw.strip():
        return None
    return _ACCESS_CANON.get(raw.strip().lower(), raw.strip().lower())


def _normalize_type_name(raw: str) -> str:
    s = raw.strip()
    s = s.replace("*", " ").replace("&", " ")
    toks = [t for t in s.split() if t.lower() not in ("const", "volatile", "device", "constant",
                                                      "threadgroup", "struct", "class")]
    cleaned = " ".join(toks)
    if cleaned.lower().startswith("metal::"):
        cleaned = cleaned[7:]
    return _CANON_TYPE_NAMES.get(cleaned.lower(), cleaned)


def validate_spec_against_airinfo(spec: dict, air_info: dict) -> list[str]:
    """Validate `LAUNCH.json` spec entries against Lean `AirInfo` metadata (`function_constants`,
    buffer `access`, and buffer `type_name`).

    Returns a list of actionable warning strings (empty when all declared metadata matches).
    """
    warnings: list[str] = []
    if not isinstance(spec, dict) or not isinstance(air_info, dict):
        return warnings

    # 1. Function constants: check every required (non-optional) FC declared in AIR is provided.
    provided_fcs: dict[str, str | None] = {}
    spec_fcs = spec.get("function_constants")
    if isinstance(spec_fcs, dict):
        for k, v in spec_fcs.items():
            ks = str(int(k)) if str(k).isdigit() else str(k)
            if isinstance(v, dict):
                provided_fcs[ks] = str(v.get("type")) if v.get("type") else None
            elif isinstance(v, str):
                dt, sep, _ = v.partition(":")
                provided_fcs[ks] = dt.strip() if sep else None
            else:
                provided_fcs[ks] = None
    elif isinstance(spec_fcs, list):
        for item in spec_fcs:
            if isinstance(item, str) and "=" in item:
                idx_s, _, rest = item.partition("=")
                if idx_s.strip().isdigit():
                    dt, sep, _ = rest.partition(":")
                    provided_fcs[str(int(idx_s.strip()))] = dt.strip() if sep else None

    for fc in air_info.get("function_constants") or ():
        if not isinstance(fc, dict) or fc.get("optional"):
            continue
        idx = fc.get("index")
        if idx is None:
            continue
        idx_s = str(int(idx))
        fc_name = fc.get("name") or fc.get("global")
        fc_type = fc.get("type")
        if idx_s not in provided_fcs:
            name_part = f" ({fc_name})" if fc_name else ""
            type_part = f" of type {fc_type}" if fc_type else ""
            warnings.append(f"missing required function_constant index {idx_s}{name_part}{type_part}")
        elif fc_type and provided_fcs[idx_s]:
            want_t = _normalize_type_name(str(fc_type))
            got_t = _normalize_type_name(str(provided_fcs[idx_s]))
            if want_t != got_t:
                name_part = f" ({fc_name})" if fc_name else ""
                warnings.append(
                    f"function_constant index {idx_s}{name_part}: type mismatch "
                    f"(spec provides {provided_fcs[idx_s]!r}, AIR declares {fc_type!r})"
                )

    # 2. Buffer args: validate access (`read_only` / `write_only` / `read_write`) and `type_name`.
    by_name: dict[str, dict] = {}
    by_slot: dict[int, dict] = {}
    for a in air_info.get("args") or ():
        if not isinstance(a, dict) or a.get("unused") or a.get("kind") != "buffer":
            continue
        if a.get("name"):
            by_name[str(a["name"])] = a
        if a.get("location_index") is not None:
            by_slot[int(a["location_index"])] = a

    known_canon_types = set(_CANON_TYPE_NAMES.values())
    for b in spec.get("buffers") or ():
        air_arg: dict | None = None
        label = ""
        spec_access: str | None = None
        spec_type_explicit: str | None = None
        spec_dtype: str | None = None
        is_constant = False

        if isinstance(b, str) and "=" in b:
            key, _, rest = b.partition("=")
            label = key
            air_arg = by_slot.get(int(key)) if key.isdigit() else by_name.get(key)
            if not rest.endswith(".npy"):
                _, _, tail = rest.partition(":")
                dt, _, _ = tail.partition(":")
                if dt:
                    spec_dtype = dt
        elif isinstance(b, dict):
            bname = b.get("name")
            bidx = b.get("index")
            label = str(bname) if bname else str(bidx)
            if bidx is not None and bname and bname in by_name:
                if by_name[bname].get("location_index") != int(bidx):
                    warnings.append(
                        f"buffer {bname!r}: spec index {bidx} disagrees with AIR [[buffer("
                        f"{by_name[bname].get('location_index')})]]"
                    )
            air_arg = by_slot.get(int(bidx)) if bidx is not None else (by_name.get(str(bname)) if bname else None)
            spec_access = _normalize_access(b.get("access"))
            if isinstance(b.get("type_name"), str) and b["type_name"].strip():
                spec_type_explicit = b["type_name"].strip()
            elif "fields" not in b:
                dt = b.get("dtype") or b.get("type")
                if isinstance(dt, str) and dt.strip():
                    spec_dtype = dt.strip()
            is_constant = bool(b.get("constant"))

        if air_arg is None:
            continue
        slot = air_arg.get("location_index")
        air_access = _normalize_access(air_arg.get("access"))
        if spec_access and air_access and spec_access != air_access:
            warnings.append(
                f"buffer {label!r} (slot {slot}): access mismatch "
                f"(spec declares {spec_access!r}, AIR declares {air_access!r})"
            )
        if is_constant and air_access == "write_only":
            warnings.append(
                f"buffer {label!r} (slot {slot}): constant buffer cannot bind to write_only AIR parameter"
            )

        air_type_raw = str(air_arg.get("type_name") or "").strip()
        if air_type_raw:
            air_norm = _normalize_type_name(air_type_raw)
            if spec_type_explicit is not None:
                spec_norm = _normalize_type_name(spec_type_explicit)
                if spec_norm != air_norm:
                    warnings.append(
                        f"buffer {label!r} (slot {slot}): type_name mismatch "
                        f"(spec declares {spec_type_explicit!r}, AIR declares {air_type_raw!r})"
                    )
            elif spec_dtype is not None:
                spec_norm = _normalize_type_name(spec_dtype)
                if spec_norm in known_canon_types and air_norm in known_canon_types and spec_norm != air_norm:
                    warnings.append(
                        f"buffer {label!r} (slot {slot}): type_name mismatch "
                        f"(spec dtype {spec_dtype!r}, AIR declares {air_type_raw!r})"
                    )

    return warnings


def load_spec(path: str | Path) -> dict:
    """Load and validate a JSON launch-spec file for `airlean kernel --spec`. Relative paths
    inside the spec resolve relative to the spec file's parent directory."""
    p = Path(path)
    try:
        data = json.loads(p.read_text())
    except (OSError, ValueError) as e:
        raise UsageError(f"cannot read launch spec {path}: {e}") from None
    if not isinstance(data, dict):
        raise UsageError(f"launch spec {path} must be a JSON object")
    validate_launch_spec(data, require_required=False)
    base = p.resolve().parent
    out = dict(data)
    if isinstance(out.get("file"), str):
        fp = Path(out["file"])
        out["file"] = str(fp if fp.is_absolute() else (base / fp))
    if isinstance(out.get("include"), list):
        out["include"] = [str(Path(d) if Path(d).is_absolute() else (base / d)) for d in out["include"]]
    if isinstance(out.get("buffers"), list):
        resolved_bufs = []
        for b in out["buffers"]:
            if isinstance(b, str) and "=" in b:
                k, _, v = b.partition("=")
                if v.endswith(".npy") and not Path(v).is_absolute():
                    b = f"{k}={base / v}"
            elif isinstance(b, dict) and isinstance(b.get("file"), str):
                bfp = Path(b["file"])
                if not bfp.is_absolute():
                    b = {**b, "file": str(base / bfp)}
            resolved_bufs.append(b)
        out["buffers"] = resolved_bufs
    return out


# MTLCompileOptions' default math mode is fast, for source compiled at run time
COMPILE_OPTIONS = {"mathMode": 2}
_MATH_MODE_INT = {"safe": 0, "relaxed": 1, "fast": 2}
_FP32_MATH_INT = {"fast": 0, "precise": 1}


def _build_compile_options(
    defines,
    std: str | None,
    math_mode: str | None,
    fp32_math: str | None,
) -> tuple[dict[str, str | None], dict]:
    """Parse `-D`/std/math flags into `(def_map, compile_options)` shared by `build_dispatch` and `list_kernels`."""
    def_map: dict[str, str | None] = {}
    if isinstance(defines, dict):
        def_map = dict(defines)
    else:
        for item in defines:
            k, v = parse_define(item)
            def_map[k] = v

    opts = dict(COMPILE_OPTIONS)
    if std:
        s = std.strip().removeprefix("-std=").strip()
        if s:
            if s.startswith("macos-metal"):
                s = s.removeprefix("macos-metal")
            elif s.startswith("metal"):
                s = s.removeprefix("metal")
            opts["languageVersionStr"] = s
    if math_mode is not None:
        m = math_mode.lower()
        if m not in _MATH_MODE_INT:
            raise UsageError(f"bad --math-mode {math_mode!r}: expected safe, relaxed, or fast")
        opts["mathMode"] = _MATH_MODE_INT[m]
    if fp32_math is not None:
        fp = fp32_math.lower()
        if fp not in _FP32_MATH_INT:
            raise UsageError(f"bad --fp32-math {fp32_math!r}: expected fast or precise")
        opts["mathFloatingPointFunctions"] = _FP32_MATH_INT[fp]
    if def_map:
        opts["preprocessorMacros"] = {k: ("1" if v is None else str(v)) for k, v in def_map.items()}
    return def_map, opts


def _parse_dims_value(raw, label: str) -> tuple[int, int, int]:
    """Validate a string or 1..3-element positive integer sequence for `grid` / `threadgroup`."""
    if isinstance(raw, str):
        return dims(raw)
    if not isinstance(raw, (list, tuple)) or not (1 <= len(raw) <= 3):
        raise UsageError(f"bad {label} {raw!r}: expected 1 to 3 positive integers")
    vals: list[int] = []
    for x in raw:
        if isinstance(x, bool):
            raise UsageError(f"bad {label} {raw!r}: expected positive integers")
        try:
            iv = int(x)
        except (TypeError, ValueError) as exc:
            raise UsageError(f"bad {label} {raw!r}: expected positive integers") from exc
        if iv < 1:
            raise UsageError(f"bad {label} {raw!r}: dimensions must be positive")
        vals.append(iv)
    return (tuple(vals) + (1, 1, 1))[:3]


def build_dispatch(path, kernel: str, grid: tuple, threadgroup: tuple, bufs: list, *,
                   include_dirs: list | tuple = (),
                   defines: dict[str, str | None] | list[str] | tuple[str, ...] = (),
                   std: str | None = None,
                   math_mode: str | None = None,
                   fp32_math: str | None = None,
                   compile_flags: list[str] | tuple[str, ...] = (),
                   function_constants: dict | None = None,
                   threadgroup_memory: dict[str, int] | None = None,
                   textures: list[dict] | None = None,
                   dispatch_kind: str = "threads",
                   spec: dict | None = None) -> Dispatch:
    """The launch `airlean kernel` checks: `kernel` of a `.metal` source file or `.metallib`
    library over `grid`, with buffers, optional `-I`/`-D`/compile options, function constants,
    threadgroup memory, and textures."""
    from airlean.air.compile import CompileError, compile_metal, ll_from_metallib
    from airlean.cli import shown_path
    from airlean.engine.pipeline import compile_flags_for_options, missing_tool

    p = Path(path)
    if not p.is_file():
        raise UsageError(f"cannot read {path}: file not found")
    if dispatch_kind not in ("threads", "threadgroups"):
        raise UsageError(f"bad --dispatch-kind {dispatch_kind!r}: expected threads or threadgroups")

    def_map, opts = _build_compile_options(defines, std, math_mode, fp32_math)

    inc_paths = tuple(Path(d) for d in include_dirs)
    is_metallib = p.suffix == ".metallib"
    extra_meta: dict = {}

    if is_metallib:
        lib_path = str(p.resolve())
        try:
            ll = ll_from_metallib(lib_path, kernel)
        except Exception as e:  # noqa: BLE001
            tool = missing_tool(e)
            if tool:
                raise ToolError(f"the Metal toolchain is missing: `{tool}` cannot be run") from e
            raise UsageError(f"cannot extract kernel {kernel!r} from {path}: {e}") from None
        library_kind, source_text, metallib_path = "metallib", None, lib_path
    else:
        try:
            text = p.read_text()
        except (OSError, UnicodeDecodeError) as e:
            raise UsageError(f"cannot read {path}: {e}") from None
        std_flag, fast, extra = compile_flags_for_options(opts)
        extra = [*extra, *compile_flags]
        needs_metallib = bool(inc_paths or compile_flags or _LOCAL_INCLUDE_RE.search(text))
        try:
            if needs_metallib:
                built_lib = compile_to_metallib(
                    p, include_dirs=inc_paths, defines=def_map, std=std_flag,
                    fast_math=fast, extra_flags=extra,
                )
                ll = ll_from_metallib(built_lib, kernel)
                library_kind, source_text, metallib_path = "metallib", None, str(built_lib)
            else:
                ll = compile_metal(text=text, std=std_flag, fast_math=fast,
                                   defines=def_map or None, extra_flags=extra)
                library_kind, source_text, metallib_path = "source", text, None
                extra_meta["source_origin"] = {
                    "file": shown_path(path), "file_line": 1, "source_line": 1,
                    "lines": text.count("\n") + 1,
                }
        except CompileError as e:
            tool = missing_tool(e)
            if tool:
                raise ToolError(f"the Metal toolchain is missing: `{tool}` cannot be run") from e
            raise UsageError(f"{path} does not compile:\n{getattr(e, 'stderr', '') or e}") from None

    info = _kernel_info(ll, kernel)
    slots, tg_slots, tex_slots, sampler_slots = _slots_from_info(info, kernel)
    if spec is not None:
        spec_warnings = validate_spec_against_airinfo(spec, info)
        if spec_warnings:
            extra_meta["spec_warnings"] = spec_warnings
            for w in spec_warnings:
                print(f"airlean: warning: {w}", file=sys.stderr)
    given = {}
    for name, data in bufs:
        slot = int(name) if name.isdigit() else slots.get(name)
        if slot is None or (name.isdigit() and slot not in slots.values()):
            raise UsageError(f"{kernel} has no buffer argument {name!r} (its buffers: "
                             f"{', '.join(f'{n} [[buffer({i})]]' for n, i in slots.items())})")
        given[slot] = data
    missing = [f"{n} [[buffer({i})]]" for n, i in slots.items() if i not in given]
    if missing:
        raise UsageError(f"no --buf for {', '.join(missing)}")

    tgmem = {str(k): int(v) for k, v in (threadgroup_memory or {}).items()}
    missing_tg = [f"{n} [[threadgroup({i})]]" for n, i in tg_slots.items() if str(i) not in tgmem]
    if missing_tg:
        raise UsageError(f"no --tgmem for {', '.join(missing_tg)}")

    tex_list = list(textures or ())
    tex_by_idx = {int(t["index"]): t for t in tex_list}
    missing_tex = [f"{n} [[texture({i})]]" for n, i in tex_slots.items() if i not in tex_by_idx]
    if missing_tex:
        raise UsageError(f"no --tex for {', '.join(missing_tex)}")

    if not given and not tex_list:
        raise UsageError(f"{kernel} has no buffer or texture arguments to check")

    if tex_list:
        extra_meta["textures"] = tex_list
    if sampler_slots:
        extra_meta["samplers"] = sampler_slots
    origin = f"airlean kernel {p.name}"
    if tex_list:
        origin += " textures-bound(unsupported)"

    return Dispatch(
        kernel=kernel, library_kind=library_kind, library_path=metallib_path,
        source=source_text, compile_options=opts if library_kind == "source" else {},
        function_constants=dict(function_constants or {}),
        dispatch_kind=dispatch_kind, grid=grid, threads_per_threadgroup=threadgroup,
        threadgroup_memory=tgmem,
        buffers=[BufferBinding(index=i, length=len(b), buffer_id=f"buf{i}", alloc_length=len(b),
                               data=b, data_valid=True) for i, b in sorted(given.items())],
        origin=origin,
        extra=extra_meta,
    )


# --------------------------------------------------------------------------- watch loop

def watch_paths(file_path: str | Path, include_dirs: list | tuple = (),
                spec_path: str | Path | None = None) -> list[Path]:
    """Files whose modification triggers a re-check in `airlean kernel --watch`:
    the shader/metallib, all transitively `#include "..."` local headers, and `--spec`."""
    p = Path(file_path).resolve()
    paths: list[Path] = [p]
    if p.suffix != ".metallib" and p.is_file():
        inc_paths = tuple(Path(d) for d in include_dirs)
        for inc_str, _ in _collect_local_includes(p, inc_paths):
            ip = Path(inc_str)
            if ip not in paths:
                paths.append(ip)
    if spec_path:
        sp = Path(spec_path).resolve()
        if sp not in paths:
            paths.append(sp)
    return paths


def _files_stamp(paths: list[Path]) -> dict[str, tuple[int, int]]:
    out: dict[str, tuple[int, int]] = {}
    for p in paths:
        try:
            st = p.stat()
            out[str(p)] = (st.st_mtime_ns, st.st_size)
        except OSError:
            out[str(p)] = (-1, -1)
    return out


def finding_key(f) -> tuple:
    """Stable identity of a finding across watch re-checks (uses fingerprint when available)."""
    from airlean.report.output import finding_fingerprint
    return (f.tier, finding_fingerprint(f))


def format_finding_line(f) -> str:
    loc = f" (AIR line {f.line})" if f.line is not None else ""
    return f"[{f.tier.upper()}] {f.kind} in {f.kernel}{loc}: {f.message}"


def diff_watch_findings(prev: list, curr: list) -> tuple[list, list]:
    """Return `(added, resolved)` comparing finding lists across two watch runs."""
    prev_map = {finding_key(f): f for f in prev}
    curr_map = {finding_key(f): f for f in curr}
    added = [curr_map[k] for k in curr_map if k not in prev_map]
    resolved = [prev_map[k] for k in prev_map if k not in curr_map]
    return added, resolved


def watch_loop(run_once, get_paths, *, interval: float = 0.3, max_runs: int | None = None,
               stream=None, sleep_fn=None) -> int:
    """Re-run `run_once() -> (findings, exit_code)` whenever any watched file changes, printing
    only the findings that changed after the initial run. Mid-edit compile errors (`UsageError`)
    are printed without exiting the loop."""
    import time
    out = stream if stream is not None else sys.stdout
    do_sleep = sleep_fn if sleep_fn is not None else time.sleep
    prev: list | None = None
    last_rc = 0
    runs = 0

    try:
        stamp: dict[str, tuple[int, int]] | None = None
        last_path_err: str | None = None
        while True:
            runs += 1
            try:
                stamp = _files_stamp(get_paths())
                last_path_err = None
                findings, rc = run_once()
                last_rc = rc
                if prev is None:
                    if findings:
                        for f in findings:
                            print(format_finding_line(f), file=out, flush=True)
                    else:
                        print("no findings", file=out, flush=True)
                else:
                    added, resolved = diff_watch_findings(prev, findings)
                    if not added and not resolved:
                        print("(no change in findings)", file=out, flush=True)
                    else:
                        for f in resolved:
                            print(f"- {format_finding_line(f)}", file=out, flush=True)
                        for f in added:
                            print(f"+ {format_finding_line(f)}", file=out, flush=True)
                        if not findings:
                            print("all findings resolved (clean)", file=out, flush=True)
                prev = list(findings)
            except UsageError as e:
                print(f"watch: {e}", file=out, flush=True)
                last_rc = 2

            if max_runs is not None and runs >= max_runs:
                return last_rc

            while True:
                try:
                    cur_paths = get_paths()
                except UsageError as e:
                    err_s = str(e)
                    if err_s != last_path_err:
                        print(f"watch: {e}", file=out, flush=True)
                        last_path_err = err_s
                    last_rc = 2
                    stamp = None
                    do_sleep(interval)
                    continue
                last_path_err = None
                cur_stamp = _files_stamp(cur_paths)
                if stamp is None or cur_stamp != stamp:
                    old_stamp = stamp or {}
                    changed = sorted(Path(k).name for k in set(old_stamp) | set(cur_stamp)
                                     if old_stamp.get(k) != cur_stamp.get(k))
                    print(f"--- changed: {', '.join(changed)} ---", file=out, flush=True)
                    break
                do_sleep(interval)
    except KeyboardInterrupt:
        return last_rc


# --------------------------------------------------------------------------- framework helpers
# The checked call runs in a new process under `airlean check`, from a script that imports only
# the framework: arrays travel in an .npz file, everything else in JSON.

_CHILD = r'''
import json, sys
import numpy as np
d = sys.argv[1]
with open(d + "/spec.json", encoding="utf-8") as _sf:
    spec = json.load(_sf)
with np.load(d + "/arrays.npz") as _af:
    arrays = {k: _af[k] for k in _af.files}
if spec["lib"] == "mlx":
    import mlx.core as mx
    def val(v):
        if isinstance(v, dict) and "array" in v:
            a = arrays[v["array"]]
            return mx.array(a).view(mx.bfloat16) if v["dtype"] == "bfloat16" else mx.array(a)
        if isinstance(v, dict) and "dtype" in v:
            return getattr(mx, v["dtype"])
        if isinstance(v, list):
            return [val(x) for x in v]
        return v
    kernel = mx.fast.metal_kernel(**spec["make"])
    out = kernel(**{k: val(v) for k, v in spec["call"].items()})
    mx.eval(out)
else:
    import torch
    def val(v):
        if isinstance(v, dict) and "array" in v:
            t = torch.from_numpy(arrays[v["array"]])
            return (t.view(torch.bfloat16) if v["dtype"] == "bfloat16" else t).to("mps")
        return v
    lib = torch.mps.compile_shader(spec["make"]["source"])
    getattr(lib, spec["name"])(*[val(v) for v in spec["args"]],
                               **{k: val(v) for k, v in spec["call"].items()})
    torch.mps.synchronize()
'''


def _array(x, arrays: dict) -> dict:
    """An array argument as JSON; its contents go to `arrays` (saved as .npz). Views are copied
    contiguous: the checked call sees the same values, not the same strides."""
    import numpy as np
    key = f"a{len(arrays)}"
    mod = type(x).__module__.split(".")[0]
    dtype = str(x.dtype).rsplit(".", 1)[-1]
    if mod == "torch":
        import torch
        x = x.detach().cpu().contiguous()
        a = x.view(torch.int16).numpy() if dtype == "bfloat16" else x.numpy()
    elif mod == "mlx":
        import mlx.core as mx
        a = np.array(x.view(mx.int16) if dtype == "bfloat16" else x)
    else:
        a = np.asarray(x)
    arrays[key] = np.ascontiguousarray(a)
    return {"array": key, "dtype": dtype}


def _plain(v, arrays: dict):
    """Arguments as JSON: arrays (_array), dtypes as {"dtype": name}, lists and scalars as is."""
    if hasattr(v, "shape") and hasattr(v, "dtype"):
        return _array(v, arrays)
    if type(v).__name__ == "Dtype":          # mlx.core.Dtype
        return {"dtype": str(v).rsplit(".", 1)[-1]}
    if isinstance(v, (list, tuple)):
        return [_plain(x, arrays) for x in v]
    if v is None or isinstance(v, (bool, int, float, str)):
        return v
    raise TypeError(f"cannot pass {type(v).__name__} to the checked call")


def check_call(spec: dict, arrays: dict, kernels: str, timeout: float | None = None) -> dict:
    """Run one framework call (spec, as _CHILD reads it) under `airlean check --kernel KERNELS`
    in a new process; its findings document (docs/schema/findings-v1.json)."""
    import numpy as np
    with tempfile.TemporaryDirectory(prefix="airlean-kernel-") as d:
        Path(d, "spec.json").write_text(json.dumps(spec))
        np.savez(Path(d, "arrays.npz"), **arrays)
        Path(d, "child.py").write_text(_CHILD)
        doc = Path(d, "findings.json")
        cmd = [sys.executable, "-m", "airlean.cli", "check", "-q", "--json", str(doc),
               "--kernel", kernels, "--", sys.executable, str(Path(d, "child.py")), d]
        pp_parts = [str(Path(__file__).resolve().parents[2])]
        if prev_pp := os.environ.get("PYTHONPATH", ""):
            pp_parts.append(prev_pp)
        code, out = _run(cmd, timeout, env={**os.environ, "PYTHONPATH": os.pathsep.join(pp_parts)})
        if not doc.exists():
            raise ToolError(f"`airlean check` of the call failed (exit {code}): {out.strip()[-2000:]}")
        return json.loads(doc.read_text())


def _run(cmd: list, timeout: float | None, env: dict) -> tuple:
    """(exit code, stderr or else stdout) of `cmd`. After `timeout` seconds it gets SIGTERM, on
    which `airlean check` stops the program it records and its workers (SIGKILL of `airlean
    check` alone would leave them running), SIGKILL 30 s later; then subprocess.TimeoutExpired
    is raised."""
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                         errors="replace", env=env)
    try:
        out, err = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        p.terminate()
        try:
            p.communicate(timeout=30)
        except subprocess.TimeoutExpired:
            p.kill()
            p.communicate()
        raise
    return p.returncode, err or out


class MetalKernel:
    """mx.fast.metal_kernel(**make) that can also check one call (check()). Calling it runs
    the MLX kernel as usual."""

    def __init__(self, **make):
        self.make = make
        self._kernel = None

    def __call__(self, **call):
        if self._kernel is None:
            import mlx.core as mx
            self._kernel = mx.fast.metal_kernel(**self.make)
        return self._kernel(**call)

    def check(self, timeout: float | None = None, **call) -> dict:
        """The findings document of `airlean check` on this one call, made in a new process
        with copies of the inputs."""
        arrays: dict = {}
        spec = {"lib": "mlx", "make": {k: _plain(v, arrays) for k, v in self.make.items()},
                "call": {k: _plain(v, arrays) for k, v in call.items()}}
        return check_call(spec, arrays, f"custom_kernel_{self.make['name']}*", timeout)


class ShaderLibrary:
    """torch.mps.compile_shader(source) that can also check one call (check()). Its kernels
    are called as usual: lib.NAME(*args, **kw)."""

    def __init__(self, source: str):
        self.source = source
        self._lib = None

    def __getattr__(self, name: str):
        if name.startswith("_"):
            raise AttributeError(name)
        if self._lib is None:
            import torch
            self._lib = torch.mps.compile_shader(self.source)
        return getattr(self._lib, name)

    def check(self, name: str, *args, timeout: float | None = None, **call) -> dict:
        """The findings document of `airlean check` on the one call lib.NAME(*args, **call),
        made in a new process with copies of the tensors."""
        arrays: dict = {}
        spec = {"lib": "torch", "make": {"source": self.source}, "name": name,
                "args": [_plain(v, arrays) for v in args],
                "call": {k: _plain(v, arrays) for k, v in call.items()}}
        return check_call(spec, arrays, name, timeout)


def check_batch(
    specs: list[dict | str | Path],
    *,
    no_gpu: bool = True,
    sem: bool = True,
    repeats: int = 3,
    workers: int = 4,
    sem_time_limit: float = 30.0,
    threadgroups: str | None = "all",
    max_per_kernel: int = 0,
    budget: float | None = None,
    preview: bool = False,
    fail_on: frozenset[str] | tuple[str, ...] | None = None,
) -> list[dict]:
    """Batch-check multiple kernel launch specs in-process for generate-and-check loops.

    Each entry of `specs` may be:
      - a path (`str` / `Path`) to a JSON launch-spec file, or
      - a launch-spec `dict` with either `"file"` (`.metal` / `.metallib`) or inline `"source"`
        (Metal source text, written to a temp `.metal` file automatically).

    Returns one result dict per spec:
      `{"index", "kernel", "exit_code", "ok", "compile_error", "findings", "not_analysed"}`.
    """
    from airlean.analyze import Options, run_pipeline
    from airlean.report.output import finding_fingerprint

    results: list[dict] = []
    with tempfile.TemporaryDirectory(prefix="airlean-batch-") as tmp:
        tmp_dir = Path(tmp)
        for i, item in enumerate(specs):
            kname = ""
            try:
                if isinstance(item, (str, Path)):
                    sp = load_spec(item)
                elif isinstance(item, dict):
                    sp = validate_launch_spec(dict(item), require_required=False)
                else:
                    raise UsageError(f"batch spec #{i} must be a JSON object or path, got {type(item).__name__}")
                kname = str(sp.get("kernel") or "")
                if "source" in sp and not sp.get("file"):
                    src_file = tmp_dir / f"kernel_{i}.metal"
                    src_file.write_text(str(sp["source"]), encoding="utf-8")
                    fpath = src_file
                else:
                    if not sp.get("file"):
                        raise UsageError("spec must set 'file' or inline 'source'")
                    fpath = Path(sp["file"])
                if not kname:
                    raise UsageError("spec must set 'kernel'")
                if sp.get("grid") is None or sp.get("threadgroup") is None:
                    raise UsageError("spec must set 'grid' and 'threadgroup'")

                grid = _parse_dims_value(sp["grid"], "grid")
                tg = _parse_dims_value(sp["threadgroup"], "threadgroup")

                buf_specs = sp.get("buffers") or []
                buf_pairs = [buffer_entry_bytes(b) for b in buf_specs]
                includes = list(sp.get("include") or ())
                defines: dict[str, str | None] = {}
                for def_key in ("define", "defines"):
                    sdefs = sp.get(def_key) or ()
                    if isinstance(sdefs, dict):
                        for dk, dv in sdefs.items():
                            defines[str(dk)] = None if dv is None else str(dv)
                    else:
                        for dk_item in sdefs:
                            dk, dv = parse_define(str(dk_item))
                            defines[dk] = dv
                fcs = {}
                sfcs = sp.get("function_constants") or ()
                if isinstance(sfcs, dict):
                    for fk, fv in sfcs.items():
                        if isinstance(fv, dict) and "type" in fv and "raw" in fv:
                            fcs[str(fk)] = fv
                        else:
                            k2, v2 = parse_fc(f"{fk}={fv}")
                            fcs[k2] = v2
                else:
                    for fc_item in sfcs:
                        k2, v2 = parse_fc(str(fc_item))
                        fcs[k2] = v2
                tgmem = {}
                stg = sp.get("threadgroup_memory") or ()
                if isinstance(stg, dict):
                    for tk, tv in stg.items():
                        k2, v2 = parse_tgmem(f"{tk}={tv}")
                        tgmem[k2] = v2
                else:
                    for tg_item in stg:
                        k2, v2 = parse_tgmem(str(tg_item))
                        tgmem[k2] = v2
                textures = [
                    t if isinstance(t, dict) else parse_tex(str(t))
                    for t in (sp.get("textures") or ())
                ]
                sp_math = sp.get("math_mode")
                if sp_math is None and "fast_math" in sp:
                    sp_math = "fast" if sp["fast_math"] else "safe"

                d = build_dispatch(
                    fpath,
                    kname,
                    grid,
                    tg,
                    buf_pairs,
                    include_dirs=includes,
                    defines=defines,
                    std=sp.get("std"),
                    math_mode=sp_math,
                    fp32_math=sp.get("fp32_math"),
                    compile_flags=list(sp.get("compile_flags") or ()),
                    dispatch_kind=sp.get("dispatch_kind") or "threads",
                    function_constants=fcs,
                    threadgroup_memory=tgmem,
                    textures=textures,
                    spec=sp,
                )
                ana = run_pipeline(
                    [d],
                    None,
                    Options(
                        gpu=not no_gpu,
                        sem=sem,
                        repeats=repeats,
                        hazard=False,
                        diffexec=False,
                        workers=workers,
                        sem_time_limit=sem_time_limit,
                        threadgroups=threadgroups,
                        max_per_kernel=max_per_kernel,
                        budget=budget,
                        preview=preview,
                    ),
                )
                fs = [
                    {
                        "fingerprint": finding_fingerprint(f),
                        "tier": f.tier,
                        "kind": f.kind,
                        "kernel": f.kernel,
                        "line": int(f.line),
                        "src": f.src or "",
                        "message": f.message,
                        "thread": ([list(f.thread[0]), list(f.thread[1])] if f.thread else None),
                        "other_thread": ([list(f.other_thread[0]), list(f.other_thread[1])] if f.other_thread else None),
                        "address": f.address,
                        "dispatch_origin": f.dispatch_origin or d.origin,
                        "details": dict(f.details or {}),
                    }
                    for f in ana.findings
                ]
                fail_tiers = fail_on if fail_on is not None else FAIL_ON
                has_bug = any(f["tier"] in fail_tiers for f in fs)
                if has_bug:
                    ec = 1
                elif ana.status.tool_failures:
                    ec = 4
                elif ana.not_analysed or ana.status.interrupted or ana.status.untrusted:
                    ec = 3
                else:
                    ec = 0
                results.append({
                    "index": i,
                    "kernel": kname,
                    "exit_code": ec,
                    "ok": ec == 0,
                    "compile_error": None,
                    "findings": fs,
                    "not_analysed": [{"kernel": k, "reason": r} for k, r in ana.not_analysed],
                })
            except Exception as exc:  # noqa: BLE001
                results.append({
                    "index": i,
                    "kernel": kname,
                    "exit_code": 2 if isinstance(exc, UsageError) else 4,
                    "ok": False,
                    "compile_error": str(exc),
                    "findings": [],
                    "not_analysed": [],
                })
    return results


def batch_to_findings_doc(results: list[dict], *, cwd: str | None = None,
                          exit_code: int | None = None, no_gpu: bool = True) -> dict:
    """Convert `check_batch()` results into a `docs/schema/findings-v1.json` document."""
    import os
    import platform

    from airlean import __version__
    from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT
    from airlean.report.output import KIND_CWE

    tier_order = {CONFIRMED: 0, DEFINITE: 1, SUSPECT: 2}
    findings: list[dict] = []
    not_analysed: list[dict] = []
    not_analysed_counts: dict[str, int] = {}
    notes: list[str] = []
    full_count = 0

    for r in results:
        if r.get("compile_error"):
            reason = f"compile/spec error: {r['compile_error']}"
            not_analysed.append({"kernel": str(r.get("kernel") or ""), "reason": reason})
            not_analysed_counts["compile/spec error"] = not_analysed_counts.get("compile/spec error", 0) + 1
            notes.append(f"spec[{r.get('index', 0)}] ({r.get('kernel', '')}): {r['compile_error']}")
            continue
        if r.get("not_analysed"):
            for row in r["not_analysed"]:
                not_analysed.append({"kernel": str(row.get("kernel") or ""), "reason": str(row.get("reason") or "")})
                key = str(row.get("reason") or "not analysed")
                not_analysed_counts[key] = not_analysed_counts.get(key, 0) + 1
        elif r.get("exit_code") in (0, 1):
            full_count += 1
        for f in r.get("findings") or ():
            row = {
                "group": 0,
                "fingerprint": str(f.get("fingerprint") or ""),
                "kind": str(f["kind"]),
                "tier": str(f["tier"]),
                "kernel": str(f["kernel"]),
                "message": str(f["message"]),
                "line": int(f.get("line") or 0),
                "src": str(f.get("src") or ""),
                "thread": f.get("thread"),
                "other_thread": f.get("other_thread"),
                "address": f.get("address"),
                "dispatch_origin": str(f.get("dispatch_origin") or f"airlean kernel --batch[{r.get('index', 0)}]"),
                "details": dict(f.get("details") or {}),
            }
            if row["kind"] in KIND_CWE:
                row["cwe"], row["security_severity"] = KIND_CWE[row["kind"]]
            findings.append(row)

    findings.sort(key=lambda x: (tier_order.get(x["tier"], 3), x["kernel"], x["kind"], x["line"]))
    for idx, f in enumerate(findings, 1):
        f["group"] = idx

    if exit_code is None:
        codes = {r.get("exit_code", 0) for r in results}
        if 1 in codes:
            exit_code = 1
        elif 4 in codes:
            exit_code = 4
        elif 2 in codes or 3 in codes:
            exit_code = 3
        else:
            exit_code = 0
    # findings-v1.json enum is [0, 1, 3, 4]
    schema_ec = exit_code if exit_code in (0, 1, 3, 4) else 3

    return {
        "schema": "airlean-findings",
        "schema_version": 1,
        "airlean_version": __version__,
        "environment": {
            "python": platform.python_version(),
            "macos": platform.mac_ver()[0] or None,
            "macos_build": None,
            "machine": platform.machine() or "arm64",
            "gpu": None,
            "metal_compiler": None,
            "xcode": None,
            "airlean_commit": None,
            "libraries": [],
            "recorded": [],
        },
        "cwd": cwd if cwd is not None else os.getcwd(),
        "exit_code": schema_ec,
        "notes": notes,
        "stats": {"batch_specs": len(results), "batch_findings": len(findings)},
        "coverage": {
            "launches": len(results),
            "full": full_count,
            "sampled": [],
            "time_limited": [],
            "generated_inputs": 0,
            "represented": 0,
            "not_analysed": dict(sorted(not_analysed_counts.items())),
            "inter_dispatch": "not run",
            "gpu_validation": "not run" if no_gpu else "ran",
            "recording": [],
            "recorder": [],
            "recorder_counts": {},
        },
        "findings": findings,
        "not_analysed": not_analysed,
    }


# --------------------------------------------------------------------------- project flag discovery & --list-kernels

def _parse_metal_argv(argv: list[str], base_dir: Path) -> dict:
    """Extract `-I`/`-isystem`, `-D`, `-std=...`, `-fmetal-math-mode=...`, `-fno-fast-math`,
    `-ffast-math`, and `-fmetal-math-fp32-functions=...` from a compiler argv list."""
    includes: list[str] = []
    defines: dict[str, str | None] = {}
    std: str | None = None
    math_mode: str | None = None
    fp32_math: str | None = None
    extra_flags: list[str] = []

    def _resolve_dir(raw: str) -> str:
        p = Path(raw)
        return str((p if p.is_absolute() else (base_dir / p)).resolve())

    i = 0
    n = len(argv)
    while i < n:
        tok = argv[i]
        if tok in ("-I", "-isystem", "-iquote") and i + 1 < n:
            includes.append(_resolve_dir(argv[i + 1]))
            i += 2
            continue
        if tok.startswith("-I") and len(tok) > 2:
            includes.append(_resolve_dir(tok[2:]))
        elif tok == "-D" and i + 1 < n:
            k, v = parse_define(argv[i + 1])
            defines[k] = v
            i += 2
            continue
        elif tok.startswith("-D") and len(tok) > 2:
            k, v = parse_define(tok[2:])
            defines[k] = v
        elif tok.startswith("-std="):
            val = tok.split("=", 1)[1].strip()
            if "metal" in val:
                std = val
        elif tok.startswith("-fmetal-math-mode="):
            val = tok.split("=", 1)[1].strip().lower()
            if val in _MATH_MODE_INT:
                math_mode = val
        elif tok == "-fno-fast-math":
            math_mode = "safe"
        elif tok == "-ffast-math":
            math_mode = "fast"
        elif tok.startswith("-fmetal-math-fp32-functions="):
            val = tok.split("=", 1)[1].strip().lower()
            if val in _FP32_MATH_INT:
                fp32_math = val
        elif tok.startswith(("-fmetal-", "-W", "-O")):
            extra_flags.append(tok)
        i += 1
    return {
        "include_dirs": includes,
        "defines": defines,
        "std": std,
        "math_mode": math_mode,
        "fp32_math": fp32_math,
        "compile_flags": extra_flags,
    }


def _find_compile_commands(shader_path: Path, explicit: str | Path | None = None) -> Path | None:
    if explicit is not None:
        p = Path(explicit)
        if p.is_dir():
            p = p / "compile_commands.json"
        if not p.is_file():
            raise UsageError(f"compile_commands.json not found: {explicit}")
        return p.resolve()
    cur = shader_path.resolve().parent
    for d in (cur, *cur.parents):
        for cand in (d / "compile_commands.json", d / "build" / "compile_commands.json"):
            if cand.is_file():
                return cand.resolve()
    return None


def discover_compile_commands(shader_path: str | Path,
                              compile_commands_path: str | Path | None = None) -> dict:
    """Discover compiler flags (`-I`, `-D`, `--std`, math mode) for `shader_path` from
    `compile_commands.json` (explicit path or upward search)."""
    empty = {"include_dirs": [], "defines": {}, "std": None, "math_mode": None,
             "fp32_math": None, "compile_flags": [], "source": None}
    src = Path(shader_path).resolve()
    cc = _find_compile_commands(src, compile_commands_path)
    if cc is None:
        return empty
    try:
        entries = json.loads(cc.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        raise UsageError(f"cannot read {cc}: {exc}") from None
    if not isinstance(entries, list):
        raise UsageError(f"{cc}: expected a JSON array")

    exact = None
    by_name = []
    for entry in entries:
        if not isinstance(entry, dict) or not entry.get("file"):
            continue
        base = Path(entry.get("directory") or cc.parent)
        ep = Path(entry["file"])
        ep_res = (ep if ep.is_absolute() else (base / ep)).resolve()
        if ep_res == src:
            exact = (entry, base)
            break
        if ep_res.name == src.name:
            by_name.append((entry, base))
    hit = exact or (by_name[0] if len(by_name) == 1 else None)
    if hit is None:
        return empty
    entry, base = hit
    if isinstance(entry.get("arguments"), list):
        argv = [str(x) for x in entry["arguments"]]
    elif isinstance(entry.get("command"), str):
        try:
            argv = shlex.split(entry["command"])
        except ValueError as exc:
            raise UsageError(f"invalid command quoting in {cc}: {exc}") from exc
    else:
        return empty
    parsed = _parse_metal_argv(argv, base)
    parsed["source"] = str(cc)
    return parsed


def _normalize_mtl_std(raw: str) -> str | None:
    s = raw.strip().strip('"').strip("'")
    if not s:
        return None
    m = re.fullmatch(r"(?:macos-)?metal(\d+\.\d+)", s, re.I)
    if m:
        return f"metal{m.group(1)}"
    m = re.fullmatch(r"Metal(\d)(\d)", s, re.I)
    if m:
        return f"metal{m.group(1)}.{m.group(2)}"
    if re.fullmatch(r"\d+\.\d+", s):
        return f"metal{s}"
    return None


def parse_xcconfig(path: str | Path, *, _seen: set[Path] | None = None) -> dict:
    """Parse an Xcode `.xcconfig` file (following `#include "..."`) for Metal shader flags:
    `MTL_HEADER_SEARCH_PATHS` / `HEADER_SEARCH_PATHS`, `MTL_PREPROCESSOR_DEFINITIONS` /
    `GCC_PREPROCESSOR_DEFINITIONS`, `MTL_LANGUAGE_REVISION`, `MTL_FAST_MATH` / `MTL_MATH_MODE`,
    `MTL_MATH_FLOATING_POINT_FUNCTIONS`, and `OTHER_METAL_FLAGS` / `MTL_COMPILER_FLAGS`."""
    p = Path(path).resolve()
    if not p.is_file():
        raise UsageError(f"xcconfig file not found: {path}")
    seen = set() if _seen is None else _seen
    if p in seen:
        return {"include_dirs": [], "defines": {}, "std": None, "math_mode": None,
                "fp32_math": None, "compile_flags": []}
    seen.add(p)

    includes: list[str] = []
    defines: dict[str, str | None] = {}
    std: str | None = None
    math_mode: str | None = None
    fp32_math: str | None = None
    extra_flags: list[str] = []
    base = p.parent

    def _expand(val: str) -> str:
        val = val.replace("$(SRCROOT)", str(base)).replace("${SRCROOT}", str(base))
        val = val.replace("$(PROJECT_DIR)", str(base)).replace("${PROJECT_DIR}", str(base))
        return val

    for raw_line in p.read_text(encoding="utf-8", errors="replace").splitlines():
        line = re.sub(r"//.*$", "", raw_line).strip()
        if not line:
            continue
        inc_m = re.match(r'^#include\??\s+"([^"]+)"', line)
        if inc_m:
            sub = (base / inc_m.group(1)).resolve()
            if sub.is_file():
                child = parse_xcconfig(sub, _seen=seen)
                includes.extend(child["include_dirs"])
                defines.update(child["defines"])
                std = child["std"] or std
                math_mode = child["math_mode"] or math_mode
                fp32_math = child["fp32_math"] or fp32_math
                extra_flags.extend(child["compile_flags"])
            continue
        m = re.match(r"^([A-Za-z_]\w*)(?:\s*\[[^\]]*\])*\s*=\s*(.*)$", line)
        if not m:
            continue
        key, rhs = m.group(1), m.group(2)
        raw_val = rhs.strip()
        val = _expand(raw_val)
        try:
            raw_tokens = shlex.split(raw_val)
        except ValueError as exc:
            raise UsageError(f"invalid quoting in {path}: {exc}") from exc
        tokens = [_expand(t) for t in raw_tokens if t != "$(inherited)" and t != "${inherited}"]
        if key in ("MTL_HEADER_SEARCH_PATHS", "HEADER_SEARCH_PATHS"):
            for t in tokens:
                if "$(" in t or "${" in t:
                    continue
                tp = Path(t)
                includes.append(str((tp if tp.is_absolute() else (base / tp)).resolve()))
        elif key in ("MTL_PREPROCESSOR_DEFINITIONS", "GCC_PREPROCESSOR_DEFINITIONS"):
            for t in tokens:
                if "$(" in t or "${" in t:
                    continue
                k, v = parse_define(t)
                defines[k] = v
        elif key == "MTL_LANGUAGE_REVISION":
            std = _normalize_mtl_std(val) or std
        elif key == "MTL_FAST_MATH":
            low = val.strip().upper()
            if low in ("NO", "FALSE", "0"):
                math_mode = "safe"
            elif low in ("YES", "TRUE", "1"):
                math_mode = "fast"
        elif key == "MTL_MATH_MODE":
            low = val.strip().lower()
            if low in _MATH_MODE_INT:
                math_mode = low
        elif key == "MTL_MATH_FLOATING_POINT_FUNCTIONS":
            low = val.strip().lower()
            if low in _FP32_MATH_INT:
                fp32_math = low
        elif key in ("OTHER_METAL_FLAGS", "MTL_COMPILER_FLAGS"):
            parsed = _parse_metal_argv(tokens, base)
            includes.extend(parsed["include_dirs"])
            defines.update(parsed["defines"])
            std = parsed["std"] or std
            math_mode = parsed["math_mode"] or math_mode
            fp32_math = parsed["fp32_math"] or fp32_math
            extra_flags.extend(parsed["compile_flags"])

    return {
        "include_dirs": list(dict.fromkeys(includes)),
        "defines": defines,
        "std": std,
        "math_mode": math_mode,
        "fp32_math": fp32_math,
        "compile_flags": extra_flags,
    }


def discover_project_flags(
    shader_path: str | Path,
    *,
    compile_commands: str | Path | None = None,
    xcconfigs: list[str | Path] | tuple[str | Path, ...] = (),
) -> dict:
    """Merge discovered build flags from `.xcconfig` files and `compile_commands.json`
    (compile_commands overrides xcconfig; CLI flags override both)."""
    includes: list[str] = []
    defines: dict[str, str | None] = {}
    std: str | None = None
    math_mode: str | None = None
    fp32_math: str | None = None
    extra_flags: list[str] = []

    for xc in xcconfigs:
        d = parse_xcconfig(xc)
        includes.extend(d["include_dirs"])
        defines.update(d["defines"])
        std = d["std"] or std
        math_mode = d["math_mode"] or math_mode
        fp32_math = d["fp32_math"] or fp32_math
        extra_flags.extend(d["compile_flags"])

    if Path(shader_path).suffix != ".metallib":
        cc = discover_compile_commands(shader_path, compile_commands)
        includes.extend(cc["include_dirs"])
        defines.update(cc["defines"])
        std = cc["std"] or std
        math_mode = cc["math_mode"] or math_mode
        fp32_math = cc["fp32_math"] or fp32_math
        extra_flags.extend(cc["compile_flags"])

    return {
        "include_dirs": list(dict.fromkeys(includes)),
        "defines": defines,
        "std": std,
        "math_mode": math_mode,
        "fp32_math": fp32_math,
        "compile_flags": extra_flags,
    }


def list_kernels(
    path: str | Path,
    *,
    include_dirs: list | tuple = (),
    defines: dict[str, str | None] | list[str] | tuple[str, ...] = (),
    std: str | None = None,
    math_mode: str | None = None,
    fp32_math: str | None = None,
    compile_flags: list[str] | tuple[str, ...] = (),
) -> list[dict]:
    """List every compute kernel in `path` (`.metal` or `.metallib`) with its argument slots."""
    from airlean.air.compile import CompileError, compile_metal, list_metallib_functions, ll_from_metallib
    from airlean.engine.pipeline import compile_flags_for_options, missing_tool
    from airlean.lean import airinfo

    p = Path(path)
    if not p.is_file():
        raise UsageError(f"cannot read {path}: file not found")

    if p.suffix == ".metallib":
        from airlean.errors import Unsupported
        try:
            fn_map = list_metallib_functions(p)
        except CompileError as e:
            tool = missing_tool(e)
            if tool:
                raise ToolError(f"the Metal toolchain is missing: `{tool}` cannot be run") from e
            raise UsageError(f"cannot read metallib {path}: {e}") from None
        out = []
        for name, fe in sorted(fn_map.items()):
            if fe.type not in (None, 2):
                continue
            try:
                ll = ll_from_metallib(p, name)
            except CompileError as e:
                tool = missing_tool(e)
                if tool:
                    raise ToolError(f"the Metal toolchain is missing: `{tool}` cannot be run") from e
                raise UsageError(f"cannot extract kernel {name!r} from {path}: {e}") from None
            try:
                info = airinfo.kernel(ll, name)
            except Unsupported:
                if fe.type is None:
                    continue
                out.append({"name": name, "buffers": [], "threadgroup_memory": [], "textures": [], "samplers": []})
                continue
            bufs, tgs, texs, samps = _slots_from_info(info, name)
            out.append({
                "name": name,
                "buffers": [{"name": n, "slot": i} for n, i in sorted(bufs.items(), key=lambda kv: kv[1])],
                "threadgroup_memory": [{"name": n, "slot": i} for n, i in sorted(tgs.items(), key=lambda kv: kv[1])],
                "textures": [{"name": n, "slot": i} for n, i in sorted(texs.items(), key=lambda kv: kv[1])],
                "samplers": samps,
            })
        return out

    def_map, opts = _build_compile_options(defines, std, math_mode, fp32_math)
    std_flag, fast, extra = compile_flags_for_options(opts)
    extra = [*extra, *compile_flags]
    inc_paths = tuple(Path(d) for d in include_dirs)
    try:
        text = p.read_text(encoding="utf-8", errors="replace")
    except OSError as exc:
        raise UsageError(f"cannot read {path}: {exc}") from exc
    needs_metallib = bool(inc_paths or compile_flags or _LOCAL_INCLUDE_RE.search(text))
    try:
        if needs_metallib:
            built_lib = compile_to_metallib(
                p, include_dirs=inc_paths, defines=def_map, std=std_flag,
                fast_math=fast, extra_flags=extra,
            )
            return list_kernels(built_lib)
        ll = compile_metal(text=text, std=std_flag, fast_math=fast, defines=def_map or None, extra_flags=extra)
    except CompileError as e:
        tool = missing_tool(e)
        if tool:
            raise ToolError(f"the Metal toolchain is missing: `{tool}` cannot be run") from e
        raise UsageError(f"{path} does not compile:\n{getattr(e, 'stderr', '') or e}") from None

    out = []
    for kname in sorted(airinfo.kernels(ll)):
        bufs, tgs, texs, samps = kernel_slots(ll, kname)
        out.append({
            "name": kname,
            "buffers": [{"name": n, "slot": i} for n, i in sorted(bufs.items(), key=lambda kv: kv[1])],
            "threadgroup_memory": [{"name": n, "slot": i} for n, i in sorted(tgs.items(), key=lambda kv: kv[1])],
            "textures": [{"name": n, "slot": i} for n, i in sorted(texs.items(), key=lambda kv: kv[1])],
            "samplers": samps,
        })
    return out


def format_kernel_list(kernels: list[dict]) -> str:
    if not kernels:
        return "no compute kernels found\n"
    lines = []
    for k in kernels:
        parts = []
        if k["buffers"]:
            parts.append("buffers: " + ", ".join(f"{b['name']}[{b['slot']}]" for b in k["buffers"]))
        if k["threadgroup_memory"]:
            parts.append("tgmem: " + ", ".join(f"{t['name']}[{t['slot']}]" for t in k["threadgroup_memory"]))
        if k["textures"]:
            parts.append("textures: " + ", ".join(f"{t['name']}[{t['slot']}]" for t in k["textures"]))
        if k["samplers"]:
            parts.append("samplers: " + ", ".join(str(s) for s in k["samplers"]))
        suffix = f"  ({'; '.join(parts)})" if parts else ""
        lines.append(f"{k['name']}{suffix}")
    return "\n".join(lines) + "\n"


def metal_kernel(**make) -> MetalKernel:
    """Use like mx.fast.metal_kernel (same arguments)."""
    return MetalKernel(**make)


def compile_shader(source: str) -> ShaderLibrary:
    """Use like torch.mps.compile_shader."""
    return ShaderLibrary(source)


# --------------------------------------------------------------------------- view-offset variants & A/B/A/B check

_DTYPE_ITEMSIZE: dict[str, int] = {
    "bool": 1,
    "i8": 1, "int8": 1, "u8": 1, "uint8": 1,
    "i16": 2, "int16": 2, "u16": 2, "uint16": 2,
    "f16": 2, "float16": 2, "half": 2,
    "bf16": 2, "bfloat16": 2, "bfloat": 2,
    "i32": 4, "int32": 4, "u32": 4, "uint32": 4,
    "f32": 4, "float32": 4, "float": 4,
    "i64": 8, "int64": 8, "u64": 8, "uint64": 8,
    "f64": 8, "float64": 8, "double": 8,
    "float2": 8, "uint2": 8, "int2": 8,
    "float3": 16, "float4": 16, "uint3": 16, "uint4": 16, "int3": 16, "int4": 16,
}


def _buffer_entry_elem_bytes(entry: str | dict, raw_bytes: bytes, *, base_dir: Path | None = None) -> int:
    if isinstance(entry, str):
        _, _, rest = entry.partition("=")
        if rest.endswith(".npy"):
            import numpy as np
            fp = Path(rest)
            if base_dir is not None and not fp.is_absolute():
                fp = base_dir / fp
            arr = np.load(fp, allow_pickle=False, mmap_mode="r")
            return max(1, int(arr.dtype.itemsize))
        _, _, tail = rest.partition(":")
        dt, _, _ = tail.partition(":")
        return _DTYPE_ITEMSIZE.get(dt.strip().lower(), 4)
    dt = entry.get("dtype") or entry.get("type")
    if isinstance(dt, str) and dt.strip().lower() in _DTYPE_ITEMSIZE:
        return _DTYPE_ITEMSIZE[dt.strip().lower()]
    tn = entry.get("type_name")
    if isinstance(tn, str) and tn.strip():
        norm = _normalize_type_name(tn)
        if norm.lower() in _DTYPE_ITEMSIZE:
            return _DTYPE_ITEMSIZE[norm.lower()]
    if isinstance(entry.get("file"), str) and entry["file"].endswith(".npy"):
        import numpy as np
        fp = Path(entry["file"])
        if base_dir is not None and not fp.is_absolute():
            fp = base_dir / fp
        arr = np.load(fp, allow_pickle=False, mmap_mode="r")
        return max(1, int(arr.dtype.itemsize))
    return 4 if len(raw_bytes) >= 4 else 1


def _pad_rows(raw: bytes, rows: int, row_bytes: int, pad: bytes) -> bytes:
    if rows <= 1 or row_bytes <= 0:
        return raw + pad
    out = bytearray()
    pos = 0
    for r in range(rows):
        end = len(raw) if r == rows - 1 else min(len(raw), pos + row_bytes)
        out.extend(raw[pos:end])
        out.extend(pad)
        pos = end
    return bytes(out)


def build_view_offset_variants(
    spec: dict,
    *,
    base_dir: Path | None = None,
    guard_pattern: bytes | None = None,
) -> list[dict]:
    """Generate valid offset and stride-padded launch spec variants from a kernel spec JSON.

    Emits `offset_1elem`, `offset_16b`, and `padded_stride` variants for every non-constant
    data buffer in `spec["buffers"]` while preserving `constant: true` / struct `fields` buffers
    unchanged. Each variant's `"spec"` passes `validate_launch_spec` and `kernel-spec-v1.json`.
    """
    from airlean.gpu.uninit_diff import (
        POISON_A_NONFLOAT_BYTES,
        make_poison_buffer,
        view_offset_perturbations,
    )

    validate_launch_spec(spec, require_required=True)
    bufs = spec.get("buffers") or []
    if not bufs:
        return []

    pat = POISON_A_NONFLOAT_BYTES if guard_pattern is None else bytes(guard_pattern)
    resolved: list[tuple[int, str | dict, str, bytes, int, bool]] = []
    any_perturbable = False
    for idx, entry in enumerate(bufs):
        is_const_or_struct = isinstance(entry, dict) and (bool(entry.get("constant")) or "fields" in entry)
        if is_const_or_struct:
            resolved.append((idx, entry, "", b"", 0, False))
            continue
        key, raw = buffer_entry_bytes(entry, base_dir=base_dir)
        if not raw:
            resolved.append((idx, entry, key, raw, 0, False))
            continue
        elem_bytes = _buffer_entry_elem_bytes(entry, raw, base_dir=base_dir)
        resolved.append((idx, entry, key, raw, elem_bytes, True))
        any_perturbable = True

    if not any_perturbable:
        return []

    variants: list[dict] = []
    for pert_name in ("offset_1elem", "offset_16b", "padded_stride"):
        variant_spec = copy.deepcopy(spec)
        new_buffers: list[str | dict] = []
        buffer_offsets: dict[str, int] = {}
        buffer_layouts: dict[str, dict] = {}

        for _idx, orig, key, raw, elem_bytes, perturb in resolved:
            if not perturb:
                new_buffers.append(copy.deepcopy(orig))
                continue
            perts = {p["name"]: p for p in view_offset_perturbations(elem_bytes, len(raw))}
            pert = perts[pert_name]
            off = int(pert["offset_bytes"])
            if off > 0:
                backing = make_poison_buffer(off, pat) + raw
            else:
                pad = make_poison_buffer(int(pert["stride_pad_bytes"]), pat)
                backing = _pad_rows(raw, int(pert["rows"]), int(pert["row_bytes"]), pad)

            if isinstance(orig, str):
                bobj: dict = {"index": int(key)} if key.isdigit() else {"name": key}
                _, _, rest = orig.partition("=")
                if not rest.endswith(".npy"):
                    _, _, tail = rest.partition(":")
                    dt, _, _ = tail.partition(":")
                    if dt in DTYPES:
                        bobj["dtype"] = dt
            else:
                bobj = {
                    k: copy.deepcopy(orig[k])
                    for k in ("name", "index", "access", "type_name", "dtype", "type")
                    if k in orig
                }
            bobj["hex"] = backing.hex()
            new_buffers.append(bobj)
            buffer_offsets[key] = off
            buffer_layouts[key] = pert

        variant_spec["buffers"] = new_buffers
        validate_launch_spec(variant_spec, require_required=True)
        variants.append({
            "name": pert_name,
            "spec": variant_spec,
            "buffer_offsets": buffer_offsets,
            "buffer_layouts": buffer_layouts,
        })

    return variants


def ab_ab_check(
    dispatch: Dispatch,
    output_indices: Sequence[int] | None = None,
    *,
    runner_fn: Callable | None = None,
    poison_mode: str = "f32",
    poison_a: bytes | None = None,
    poison_b: bytes | None = None,
    elem_bytes: int | None = None,
    timeout_s: float = 60.0,
    isolate: bool = False,
) -> tuple[dict[int, object], list[Finding]]:
    """Run an A/B/A/B uninitialized output-buffer check on `dispatch` using `uninit_diff`.

    `runner_fn(dispatch, inputs_map)` may return either a `dict[int, bytes]` mapping buffer
    indices to output bytes or a `GpuResult` (with `.status` and `.buffers_out`). When
    `runner_fn` is None, runs on Metal via `airlean.gpu.runner.run_on_gpu`.

    Emits `SUSPECT` findings only (`unwritten-output` / `uninit-read`).
    """
    from airlean.gpu.uninit_diff import (
        poison_pair,
        run_ab_ab_differential,
        to_suspect_findings,
    )

    base_inputs: dict[int, bytes] = {
        b.index: (bytes(b.data) if b.data is not None else bytes(b.length))
        for b in dispatch.buffers
    }
    if poison_a is not None and poison_b is not None:
        pat_a, pat_b = bytes(poison_a), bytes(poison_b)
    else:
        pat_a, pat_b = poison_pair(poison_mode)

    def _invoke(inputs_map: dict[int, bytes]) -> dict[int, bytes]:
        if runner_fn is None:
            from airlean.gpu.runner import run_on_gpu
            res = run_on_gpu(dispatch, inputs=inputs_map, timeout_s=timeout_s, isolate=isolate)
        else:
            res = runner_fn(dispatch, inputs_map)
        if hasattr(res, "buffers_out") and hasattr(res, "status"):
            if res.status != "ok":
                raise ToolError(f"ab_ab_check runner failed ({res.status}): {getattr(res, 'error', '')}")
            return {int(k): bytes(v) for k, v in res.buffers_out.items()}
        if isinstance(res, dict):
            return {int(k): bytes(v) for k, v in res.items()}
        raise TypeError(f"ab_ab_check runner returned unexpected type {type(res).__name__}")

    if output_indices is not None:
        targets: list[int] = []
        seen: set[int] = set()
        for raw_idx in output_indices:
            idx = int(raw_idx)
            if idx not in base_inputs:
                raise UsageError(f"ab_ab_check: buffer index {idx} not bound on dispatch {dispatch.kernel!r}")
            if idx not in seen:
                seen.add(idx)
                targets.append(idx)
    else:
        extra_outs = (dispatch.extra or {}).get("output_indices")
        if isinstance(extra_outs, list) and extra_outs:
            targets = [int(i) for i in extra_outs if int(i) in base_inputs]
        else:
            probe = _invoke(base_inputs)
            targets = [
                b.index
                for b in dispatch.buffers
                if b.index in probe and probe[b.index] != base_inputs[b.index]
            ]

    reports: dict[int, object] = {}
    findings: list[Finding] = []
    for idx in targets:
        nbytes = len(base_inputs[idx])

        def _run_one(poison_buf: bytes, *, _idx: int = idx) -> bytes:
            out_map = _invoke({**base_inputs, _idx: poison_buf})
            if _idx not in out_map:
                raise ToolError(f"ab_ab_check runner omitted output buffer {_idx}")
            return out_map[_idx]

        rep = run_ab_ab_differential(
            _run_one,
            nbytes,
            poison_a=pat_a,
            poison_b=pat_b,
            elem_bytes=elem_bytes,
            mode=poison_mode,
        )
        reports[idx] = rep
        findings.extend(to_suspect_findings(dispatch.kernel, idx, rep, dispatch_origin=dispatch.origin))

    return reports, findings
