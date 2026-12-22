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
from pathlib import Path

from airlean.dispatch import BufferBinding, Dispatch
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


def kernel_slots(ll, kernel: str) -> tuple[dict, dict, dict, list[int]]:
    """Return `(buffers, tg_slots, tex_slots, sampler_slots)` of `kernel`'s used arguments in `ll`."""
    from airlean.errors import Unsupported
    from airlean.lean import airinfo
    try:
        info = airinfo.kernel(ll, kernel)
    except Unsupported as e:
        raise UsageError(f"no kernel {kernel!r} in the source ({e})") from None
    return _slots_from_info(info, kernel)


def load_spec(path: str | Path) -> dict:
    """Load a JSON launch-spec file for `airlean kernel --spec`. Relative paths inside the spec
    resolve relative to the spec file's parent directory."""
    p = Path(path)
    try:
        data = json.loads(p.read_text())
    except (OSError, ValueError) as e:
        raise UsageError(f"cannot read launch spec {path}: {e}") from None
    if not isinstance(data, dict):
        raise UsageError(f"launch spec {path} must be a JSON object")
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
                   dispatch_kind: str = "threads") -> Dispatch:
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

    slots, tg_slots, tex_slots, sampler_slots = kernel_slots(ll, kernel)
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
                    sp = dict(item)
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
                buf_pairs = [buffer_bytes(b if isinstance(b, str) else str(b)) for b in buf_specs]
                includes = list(sp.get("include") or ())
                defines: dict[str, str | None] = {}
                sdefs = sp.get("define") or ()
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

                d = build_dispatch(
                    fpath,
                    kname,
                    grid,
                    tg,
                    buf_pairs,
                    include_dirs=includes,
                    defines=defines,
                    std=sp.get("std"),
                    math_mode=sp.get("math_mode"),
                    fp32_math=sp.get("fp32_math"),
                    compile_flags=list(sp.get("compile_flags") or ()),
                    dispatch_kind=sp.get("dispatch_kind") or "threads",
                    function_constants=fcs,
                    threadgroup_memory=tgmem,
                    textures=textures,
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
