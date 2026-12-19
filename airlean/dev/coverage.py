"""Kernel coverage: which shipped GPU kernels have our recordings exercised, and which not.

    python -m airlean.dev.coverage [--md out/results/coverage.md] [--json out.json] [--no-scan]
    python -m airlean.dev.coverage --support PATH... [--json out.json]

`--support` is a separate static scan: which kernels use a construct the
Lean finder (stage B) does not model, per construct and per kernel (`lean_support`).

Three steps:

1. **Universe**: every compute kernel a library ships.
   - MLX: the function table of ``mlx.metallib`` (AOT kernels, exact names) plus the kernels
     MLX always compiles at run time (gather/scatter/masked_assign/dynamic offset/hadamard,
     ``indexing.cpp``, ``slicing.cpp``, ``hadamard.cpp``). Their names contain unbounded
     template parameters (number of index arrays, index rank, sizes), so they are enumerated as
     *slots*: family x dtype signature.  ``mx.compile`` fused kernels and
     ``mx.fast.metal_kernel`` kernels are generated per program and have no universe.
   - PyTorch: the metallib embedded in ``libtorch_cpu.dylib`` (loaded from memory with
     ``newLibraryWithData``; the recorder saves it as ``libs/<hash>.metallib``).  The dylib
     carries two variants (for different OS versions); the one this machine loads is the one
     the recordings reference, the universe is the union of names.
   - llama.cpp/ggml (optional): every ``[[host_name("...")]]`` in ``ggml-metal/kernels/*.metal``
     (ggml compiles its embedded source at run time).
2. **Exercised**: every ``"kernel"`` field in any JSONL under ``out/`` (recordings, suite,
   regress, targets, fuzzsan, results).  Files are streamed in chunks with a regex (some are
   ~1 GB of base64 snapshots), with ``F_NOCACHE`` so the scan does not evict the page cache,
   and the per-file result is cached by (size, mtime) in ``out/cache/coverage/scan.json``.
   Plain ``airlean dev fuzz`` runs are not recorded, so kernels only the plain fuzzer reached are
   not counted (``fuzz_ops`` lists which catalog ops exist for each family's API instead).
3. **Report**: coverage per library, per family (``parse_kernel``: name -> family, dtypes,
   variant), per dtype; families with zero coverage, the families with the most never-run
   instantiations, and the Python API that reaches each family (``api_for``).
"""
from __future__ import annotations

import argparse
import fcntl
import json
import mmap
import os
import re
import struct
import sys
import time
from collections import Counter, defaultdict
from collections.abc import Iterable
from dataclasses import dataclass, field
from pathlib import Path

from airlean.engine import loadwait
from airlean.lean import exe as leanexe
from airlean.paths import CACHE, OUT, REPO, ggml_src

# --------------------------------------------------------------------------- dtypes

#: canonical dtype names used in the report
CANON = ("bool", "uint8", "uint16", "uint32", "uint64", "int8", "int16", "int32", "int64",
         "float8", "float16", "bfloat16", "float32", "float64", "complex32", "complex64")

_MLX_DT = {
    "bool_": "bool", "bool": "bool", "uint8": "uint8", "uint16": "uint16", "uint32": "uint32",
    "uint64": "uint64", "int8": "int8", "int16": "int16", "int32": "int32", "int64": "int64",
    "float16": "float16", "float32": "float32", "float": "float32", "bfloat16": "bfloat16",
    "float64": "float64", "complex64": "complex64", "complex32": "complex32",
    "float2": "complex64",                     # fft.metal instantiations
}
_TORCH_DT = {
    "bool": "bool", "uchar": "uint8", "char": "int8", "short": "int16", "int": "int32",
    "long": "int64", "ushort": "uint16", "uint": "uint32", "ulong": "uint64", "half": "float16",
    "bfloat": "bfloat16", "float": "float32", "double": "float64", "float2": "complex64",
    "half2": "complex32", "float16": "float16", "bfloat16": "bfloat16", "float32": "float32",
    "uint8": "uint8", "int8": "int8", "int16": "int16", "int32": "int32", "int64": "int64",
}
_GGML_DT = {
    "f32": "float32", "f16": "float16", "bf16": "bfloat16", "i32": "int32", "i16": "int16",
    "i8": "int8", "u8": "uint8", "i64": "int64",
}
#: torch float8 type names contain '_' and are pre-joined like ggml quant types
_TORCH_JOINED = ("float8_e4m3fn", "float8_e5m2", "float8_e4m3fnuz", "float8_e5m2fnuz",
                 "float8_e8m0fnu")
_TORCH_DT.update({k: "float8" for k in _TORCH_JOINED})
#: ggml block-quantised types (kept as their own "dtype"); contain '_' so they are pre-joined
_GGML_QUANT = ("q4_0", "q4_1", "q5_0", "q5_1", "q8_0", "q8_1", "q2_K", "q3_K", "q4_K", "q5_K",
               "q6_K", "q8_K", "q1_0", "q2_0", "iq2_xxs", "iq2_xs", "iq3_xxs", "iq3_s", "iq2_s", "iq1_s",
               "iq1_m", "iq4_nl", "iq4_xs", "mxfp4", "nvfp4", "f8_e4m3", "tq1_0", "tq2_0")

#: tokens that end the family part of a name but are not tensor dtypes
_TORCH_STOP = {"dense", "strided", "inner", "contiguous", "scalar", "lhs", "rhs", "broadcast",
               "cast", "castout", "ilp", "ilp4", "innermost", "outer", "flat", "i32", "i64",
               "u16", "u32", "int32_t", "int64_t", "uint32_t", "uint64_t", "float3", "void",
               "stable", "inplace"}
_GGML_STOP = {"4", "8"}
_BITS = re.compile(r"^\d+bit$")

_MLX_DT_TOK = {**_MLX_DT, "BOOL": "bool"}      # 'bool_' protected from the '_' split
_DT_ALT_MLX = "|".join(sorted((re.escape(k) for k in _MLX_DT_TOK), key=len, reverse=True))
_MLX_OPWORDS = {"sum", "prod", "min", "max", "and", "or", "logaddexp"}
_GLUED_MLX = re.compile(r"^([A-Za-z]+?)((?:%s)+)$" % _DT_ALT_MLX)
_DT_SPLIT_MLX = re.compile(_DT_ALT_MLX)

# MLX elementwise: <kind><ndim>[n<work>][large]_<Op><dtypes>  (unary.cpp, binary.cpp,
# ternary.cpp, copy.cpp): s/v/v2/g1../gn4large/sv/vs/vv/gg ... and copy prefixes
_MLX_ELEM = re.compile(
    r"^(?P<kind>s|v|g|ss|sv|vs|vv|gg)(?P<nd>\d*)(?P<n>n\d*)?(?P<large>large)?(?P<dyn>_dynamic)?_"
    r"(?P<op>copy|[A-Z][A-Za-z0-9]*?)(?P<dts>(?:%s)+)$" % "|".join(
        sorted((re.escape(k) for k in _MLX_DT), key=len, reverse=True)))


@dataclass(frozen=True)
class KernelInfo:
    name: str
    lib: str
    family: str
    dtypes: tuple = ()          # canonical dtype names, in order of appearance
    variant: str = ""


def _split_glued_mlx(tok: str) -> tuple | None:
    """'sumfloat32' -> ('sum', ['float32']); 'float32' -> ('', ['float32']); else None."""
    if tok in _MLX_DT_TOK:
        return "", [_MLX_DT_TOK[tok]]
    m = _GLUED_MLX.match(tok)
    if not m:
        return None
    return m.group(1), [_MLX_DT_TOK[d] for d in _DT_SPLIT_MLX.findall(m.group(2))]


def _parse_mlx(name: str) -> KernelInfo:
    m = _MLX_ELEM.match(name)
    if m:
        op = m.group("op")
        dts = [_MLX_DT_TOK[d] for d in _DT_SPLIT_MLX.findall(m.group("dts"))]
        if op == "copy":
            cat = "copy"
        elif op == "Select":
            cat = "ternary"
        elif len(dts) >= 2:
            cat = "unary"
        else:
            cat = "binary"
        variant = (m.group("kind") + m.group("nd") + (m.group("n") or "") + (m.group("large") or "")
                   + (m.group("dyn") or ""))
        return KernelInfo(name, "mlx", f"{cat}_{op}" if cat != "copy" else "copy", tuple(dts),
                          variant)
    # 'bool_' contains the separator: protect it before splitting
    toks = [t for t in name.replace("bool_", "BOOL").split("_") if t]
    fam, var, dts = [], [], []
    stopped = False
    prev_dtype = False
    for t in toks:
        if prev_dtype and t == "t":          # float16_t, bfloat16_t
            prev_dtype = False
            continue
        g = _split_glued_mlx(t)
        if g is not None:
            word, ds = g
            if word:
                # reduction/scan operator words go to the variant ('all_reduce_minfloat16'),
                # other glued words are part of the name ('layer_normfloat32')
                (var if stopped or (fam and word in _MLX_OPWORDS) else fam).append(word)
            dts += ds
            stopped = True
            prev_dtype = True
            continue
        prev_dtype = False
        if not stopped and fam and t.isdigit():
            stopped = True
        (var if stopped else fam).append(t)
    return KernelInfo(name, "mlx", "_".join(fam) or name, tuple(dts), "_".join(var))


def _parse_generic(name: str, lib: str, dmap: dict, stop: set) -> KernelInfo:
    s = name
    joined = _TORCH_JOINED if lib == "torch" else _GGML_QUANT
    if lib == "ggml" and s.startswith("kernel_"):
        s = s[len("kernel_"):]
    for q in joined:
        if q in s:
            s = re.sub(r"(?<![A-Za-z0-9])%s(?![A-Za-z0-9])" % re.escape(q), q.replace("_", "\x02"), s)
    toks = [t.replace("\x02", "_") for t in s.split("_") if t]
    fam, var, dts = [], [], []
    stopped = False
    for t in toks:
        if t in dmap or (lib == "ggml" and t in _GGML_QUANT):
            dts.append(dmap.get(t, t))
            stopped = True
            continue
        if fam and (t in stop or t.isdigit() or _BITS.match(t)):
            stopped = True
        (var if stopped else fam).append(t)
    return KernelInfo(name, lib, "_".join(fam) or s, tuple(dts), "_".join(var))


def parse_kernel(name: str, lib: str) -> KernelInfo:
    """Split an instantiation name into family + dtypes + variant.

    >>> parse_kernel('steel_gemm_fused_nn_float32_float32_bm64_bn64_bk16_wm2_wn2', 'mlx').family
    'steel_gemm_fused_nn'
    >>> parse_kernel('fill_scalar_dense_int', 'torch').dtypes
    ('int32',)
    """
    if lib == "mlx":
        jit = parse_mlx_jit(name)
        if jit is not None:
            return jit
        return _parse_mlx(name)
    if lib == "torch":
        return _parse_generic(name, "torch", _TORCH_DT, _TORCH_STOP)
    if lib == "ggml":
        return _parse_generic(name, "ggml", _GGML_DT, _GGML_STOP)
    raise ValueError(lib)


# --------------------------------------------------------------------------- MLX JIT

_MLX_TYPES = ("bool_", "uint8", "uint16", "uint32", "uint64", "int8", "int16", "int32", "int64",
              "float16", "bfloat16", "float32", "complex64")
_MLX_IDX = ("uint8", "uint16", "uint32", "uint64", "int8", "int16", "int32", "int64")
_MLX_SCATTER_OPS = ("none", "sum", "prod", "max", "min")
_T = "|".join(sorted(_MLX_TYPES, key=len, reverse=True))
_I = "|".join(sorted(_MLX_IDX, key=len, reverse=True))

#: run-time compiled MLX kernels (names from indexing.cpp / slicing.cpp / hadamard.cpp)
_MLX_JIT = [
    ("gather_front", re.compile(rf"^gather_front(?P<o>{_T})_(?P<i>{_I})_(?P<v>int|int64_t)_(?P<w>\d+)$")),
    ("gather_axis", re.compile(rf"^gather_axis(?P<o>{_T})(?P<i>{_I})_(?P<v>int|int64_t)(?P<c>(?:n?c){{2}})$")),
    ("scatter_axis", re.compile(rf"^scatter_axis(?P<o>{_T})(?P<i>{_I})_(?P<op>none|sum)_(?P<v>int|int64_t)(?P<c>(?:n?c){{2}})$")),
    ("gather", re.compile(rf"^gather(?P<o>{_T})(?P<i>(?:{_I})?)_(?P<v>\d+_\d+_(?:int|int64_t))$")),
    ("scatter", re.compile(rf"^scatter(?P<o>{_T})(?P<i>(?:{_I})?)_(?P<op>none|sum|prod|max|min)_(?P<v>\d+_updc_(?:true|false)_nwork\d+_(?:int|int64_t))$")),
    ("masked_assign", re.compile(rf"^masked_assign_(?P<o>{_T})_(?P<v>true|false)$")),
    ("compute_dynamic_offset", re.compile(rf"^compute_dynamic_offset_(?P<i>{_I})$")),
    ("hadamard", re.compile(r"^(?P<v>n1|n2|m)hadamard_(?P<n>\d+)_(?P<o>float16|bfloat16|float32)$")),
]


def parse_mlx_jit(name: str) -> KernelInfo | None:
    """KernelInfo for a run-time compiled MLX kernel name, or None."""
    for fam, rx in _MLX_JIT:
        m = rx.match(name)
        if not m:
            continue
        g = m.groupdict()
        dts = tuple(_MLX_DT[x] for x in (g.get("o"), g.get("i")) if x)
        var = "_".join(x for x in (g.get("op"), g.get("v"), g.get("c"), g.get("w"), g.get("n")) if x)
        return KernelInfo(name, "mlx", "jit:" + fam, dts, var)
    return None


def mlx_jit_slots() -> set:
    """(family, dtype signature) slots of the run-time compiled MLX kernels.

    A slot is reached when any instantiation with that family and dtypes ran.  Upper bound:
    not every combination is accepted by the Python API (e.g. scatter-max on complex)."""
    out = set()
    for o in _MLX_TYPES:
        oc = _MLX_DT[o]
        out.add(("jit:masked_assign", (oc,)))
        for i in _MLX_IDX:
            ic = _MLX_DT[i]
            for fam in ("gather_front", "gather", "gather_axis"):
                out.add((f"jit:{fam}", (oc, ic)))
            for op in _MLX_SCATTER_OPS:
                out.add(("jit:scatter", (oc, ic), op))
            for op in ("none", "sum"):
                out.add(("jit:scatter_axis", (oc, ic), op))
        out.add(("jit:gather", (oc,)))              # nidx == 0 (no index arrays)
        for op in _MLX_SCATTER_OPS:
            out.add(("jit:scatter", (oc,), op))
    for i in _MLX_IDX:
        out.add(("jit:compute_dynamic_offset", (_MLX_DT[i],)))
    for o in ("float16", "bfloat16", "float32"):
        out.add(("jit:hadamard", (o,)))
    return out


def jit_slot(info: KernelInfo):
    """The slot (see mlx_jit_slots) an exercised JIT kernel name fills."""
    if info.family in ("jit:scatter", "jit:scatter_axis"):
        return (info.family, info.dtypes, info.variant.split("_")[0])
    return (info.family, info.dtypes)


# --------------------------------------------------------------------------- universes

def _metallib_names_at(buf, base: int) -> dict:
    """{name: type} of the MTLB container starting at buf[base] (see air/compile.py)."""
    fl_off, fl_size = struct.unpack_from("<QQ", buf, base + 0x18)
    fl = buf[base + fl_off: base + fl_off + fl_size + 4]
    n = struct.unpack_from("<I", fl, 0)[0]
    p, out = 4, {}
    for _ in range(n):
        sz = struct.unpack_from("<I", fl, p)[0]
        q, end, name, ty = p + 4, p + sz, None, None
        while q < end:
            tag = fl[q:q + 4]
            q += 4
            if tag == b"ENDT":
                break
            ln = struct.unpack_from("<H", fl, q)[0]
            q += 2
            if tag == b"NAME":
                name = bytes(fl[q:q + ln]).split(b"\0")[0].decode()
            elif tag == b"TYPE":
                ty = fl[q]
            q += ln
        if name is not None:
            out[name] = ty
        p = end
    return out


def metallib_kernels(path: Path) -> set:
    """Kernel (TYPE 2) function names of a .metallib file."""
    with open(path, "rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as m:
        return {n for n, t in _metallib_names_at(m, 0).items() if t in (2, None)}


def embedded_metallibs(path: Path) -> list:
    """[(offset, size, {kernel names})] of every MTLB container embedded in a binary."""
    found = []
    with open(path, "rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as m:
        i = 0
        while True:
            i = m.find(b"MTLB", i)
            if i < 0:
                break
            try:
                size = struct.unpack_from("<Q", m, i + 0x10)[0]
                if 0x58 < size <= len(m) - i:
                    names = _metallib_names_at(m, i)
                    found.append((i, size, {n for n, t in names.items() if t in (2, None)}))
                    i += size
                    continue
            except (struct.error, IndexError, UnicodeDecodeError, ValueError):
                pass
            i += 4
    return found


_HOST_NAME = re.compile(r'host_name\(\s*"([^"]+)"\s*\)')


_KERNEL_FN = re.compile(r"\bkernel\s+void\s+(\w+)\s*\(")


def metal_source_kernels(text: str) -> set:
    """Kernel names a Metal source defines: every [[host_name("...")]] instantiation plus
    every non-template `kernel void name(` function."""
    names = set(_HOST_NAME.findall(text))
    for m in _KERNEL_FN.finditer(text):
        head = text[max(0, m.start() - 400):m.start()]
        cut = max(head.rfind(";"), head.rfind("}"))
        if "template" not in head[cut + 1:]:
            names.add(m.group(1))
    return names


def ggml_kernels(src_dir: Path) -> set:
    names = set()
    for f in sorted(Path(src_dir).glob("*.metal")):
        names |= metal_source_kernels(f.read_text(errors="replace"))
    return names


DEFAULT_MLX_METALLIB = OUT / "venvs/mlx0325/lib/python3.12/site-packages/mlx/lib/mlx.metallib"
DEFAULT_TORCH_DYLIB = OUT / "venvs/torch215/lib/python3.12/site-packages/torch/lib/libtorch_cpu.dylib"
DEFAULT_GGML_SRC = ggml_src() / "ggml" / "src" / "ggml-metal" / "kernels"


@dataclass
class Universe:
    lib: str
    label: str
    names: set                       # exact AOT kernel names
    slots: set = field(default_factory=set)   # JIT slots (MLX only)
    notes: list = field(default_factory=list)


def load_universes(mlx_metallib: Path | None = DEFAULT_MLX_METALLIB,
                   torch_dylib: Path | None = DEFAULT_TORCH_DYLIB,
                   ggml_src: Path | None = DEFAULT_GGML_SRC) -> dict:
    us = {}
    if mlx_metallib and Path(mlx_metallib).exists():
        us["mlx"] = Universe("mlx", "MLX 0.32.5 (mlx.metallib + run-time indexing kernels)",
                             metallib_kernels(Path(mlx_metallib)), mlx_jit_slots())
    if torch_dylib and Path(torch_dylib).exists():
        libs = embedded_metallibs(Path(torch_dylib))
        names = set().union(*(x[2] for x in libs)) if libs else set()
        u = Universe("torch", "PyTorch 2.15.0 MPS (metallib embedded in libtorch_cpu.dylib)", names)
        for off, size, n in libs:
            u.notes.append(f"embedded metallib at {off:#x}: {size} bytes, {len(n)} kernels")
        us["torch"] = u
    if ggml_src and Path(ggml_src).is_dir():
        us["ggml"] = Universe("ggml", "llama.cpp b13115 ggml-metal (host_name in kernels/*.metal)",
                              ggml_kernels(Path(ggml_src)))
    return us


# --------------------------------------------------------------------------- exercised

_KERNEL_RE = re.compile(rb'"kernel":\s?"([^"\\]{1,400})"')
_KIND_RE = re.compile(rb'"library_kind":\s?"(\w+)"')
_LIBPATH_RE = re.compile(rb'"library_path":\s?"([^"\\]{0,600})"')
_CHUNK = 16 << 20
_AHEAD = 4096            # library_path look-ahead after a kernel field
_BACK = 2048             # library_kind look-back window
# a kernel field starting in the last _KEEP bytes of a chunk waits for the next one: _KEEP
# covers the longest match plus the library_path look-ahead and its match
_KEEP = 1 << 13


def scan_file(path: Path, chunk: int = _CHUNK) -> Counter:
    """Count (kernel, library_kind, library file name) of every "kernel" field in a JSONL file.

    Streams the file in chunks (never a whole line in memory), bypassing the page cache."""
    out: Counter = Counter()
    with open(path, "rb") as f:
        if hasattr(fcntl, "F_NOCACHE"):
            try:
                fcntl.fcntl(f.fileno(), fcntl.F_NOCACHE, 1)
            except OSError:
                pass
        carry, start = b"", 0
        while True:
            data = f.read(chunk)
            eof = not data
            buf = carry + data
            limit = len(buf) if eof else max(start, len(buf) - _KEEP)
            for m in _KERNEL_RE.finditer(buf, start):
                s = m.start()
                if s >= limit:
                    break
                kind = ""
                k = buf.rfind(b'"library_kind":', max(0, s - _BACK), s)
                if k >= 0:
                    km = _KIND_RE.match(buf, k)
                    kind = km.group(1).decode() if km else ""
                lib = ""
                if kind == "metallib":
                    lm = _LIBPATH_RE.search(buf, m.end(), m.end() + _AHEAD)
                    if lm:
                        lib = lm.group(1).decode(errors="replace").rsplit("/", 1)[-1]
                out[(m.group(1).decode(errors="replace"), kind, lib)] += 1
            if eof:
                break
            # keep the unscanned tail plus some context for the library_kind look-back
            start = min(limit, _BACK)
            carry = buf[limit - start:]
    return out


_SCAN_VERSION = 2
DEFAULT_ROOTS = (OUT,)
_SKIP_DIRS = {"venvs", "cache", "air"}


def jsonl_files(roots: Iterable[Path]) -> list:
    files = []
    for r in roots:
        r = Path(r)
        if r.is_file():
            files.append(r)
            continue
        for dp, dns, fns in os.walk(r):
            if Path(dp) == r:
                dns[:] = [d for d in dns if d not in _SKIP_DIRS]
            for fn in fns:
                if fn.endswith(".jsonl") and not fn.endswith((".meta.jsonl", ".after.jsonl", ".gpu.jsonl")):
                    files.append(Path(dp) / fn)
    return sorted(files)


def collect_exercised(roots: Iterable[Path] = DEFAULT_ROOTS, cache_file: Path | None = None,
                      scan: bool = True, verbose: bool = False) -> dict:
    """{(kernel, kind, lib file): count} over every JSONL file below `roots` (cached per file).

    Before scanning a file it waits while the 1-minute load average is above $AIRLEAN_MAX_LOAD."""
    cache_file = cache_file or (CACHE / "coverage" / "scan.json")
    cache = {}
    if cache_file.exists():
        try:
            cache = json.loads(cache_file.read_text())
        except ValueError:
            cache = {}
    total: Counter = Counter()
    dirty = 0
    for p in jsonl_files(roots):
        try:
            st = p.stat()
        except OSError:
            continue
        key = str(p)
        sig = [st.st_size, st.st_mtime_ns]
        ent = cache.get(key)
        if not (ent and ent.get("sig") == sig and ent.get("v") == _SCAN_VERSION):
            if not scan:
                continue
            loadwait.wait(poll=5)
            t0 = time.time()
            c = scan_file(p)
            ent = {"sig": sig, "v": _SCAN_VERSION,
                   "k": [[k, kd, lb, n] for (k, kd, lb), n in c.items()]}
            cache[key] = ent
            dirty += 1
            if verbose:
                print(f"  scanned {p} ({st.st_size >> 20} MiB, {time.time() - t0:.1f} s, "
                      f"{len(c)} kernels)", file=sys.stderr)
            if dirty % 20 == 0:
                _write_cache(cache_file, cache)
        for k, kd, lb, n in ent["k"]:
            total[(k, kd, lb)] += n
    if dirty:
        _write_cache(cache_file, cache)
    return dict(total)


def _write_cache(path: Path, cache: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(cache))
    tmp.replace(path)


# --------------------------------------------------------------------------- API mapping

def _snake(camel: str) -> str:
    s = re.sub(r"(?<=[a-z0-9])(?=[A-Z])", "_", camel).lower()
    return s.replace("na_n", "nan").replace("arc_", "arc").replace("_tan2", "tan2")


_MLX_UNARY_API = {"ErfInv": "mx.erfinv", "BitwiseInvert": "mx.bitwise_invert",
                  "Conjugate": "mx.conj", "Imag": "mx.imag", "Real": "mx.real",
                  "FromFP8": "mx.from_fp8", "ToFP8": "mx.to_fp8", "LogicalNot": "mx.logical_not",
                  "Expm1": "mx.expm1", "Log1p": "mx.log1p", "Log10": "mx.log10", "Log2": "mx.log2"}
_MLX_BINARY_API = {"DivMod": "mx.divmod", "NaNEqual": "mx.array_equal(equal_nan=True)",
                   "LogAddExp": "mx.logaddexp", "ArcTan2": "mx.arctan2",
                   "Power": "mx.power", "Remainder": "mx.remainder (also `%`)"}

#: (family regex, API) -- first match wins
_API_MLX = [
    (r"^jit:gather_front$", "x[idx] / mx.take with one row-contiguous index on axis 0"),
    (r"^jit:gather$", "x[idx], x[i, j], mx.take (general gather; nidx = number of index arrays)"),
    (r"^jit:gather_axis$", "mx.take_along_axis"),
    (r"^jit:scatter_axis$", "mx.put_along_axis (none) / scatter_add_axis (sum)"),
    (r"^jit:scatter$", "x.at[idx].add/multiply/maximum/minimum, x[idx] = v (none)"),
    (r"^jit:masked_assign$", "x[mask] = v (boolean-mask assignment)"),
    (r"^jit:hadamard$", "mx.hadamard_transform"),
    (r"nax", "M5-only (NAX) variant of the same op; not dispatched on M1-M4 GPUs"),
    (r"^copy$", "astype, and every op that copies a strided view (copy/g*/gg* = non-contiguous input)"),
    (r"^gg\d.*_dynamic$|^jit:compute_dynamic_offset$",
     "mx.slice / mx.slice_update with array start indices (dynamic slicing)"),
    (r"^ternary_Select$", "mx.where"),
    (r"^(affine|mxfp4|mxfp8|nvfp4)_gather_q", "mx.gather_qmm(mode=affine|mxfp4|mxfp8|nvfp4)"),
    (r"^(affine|mxfp4|mxfp8|nvfp4)_q(mm|mv|vm)", "mx.quantized_matmul(mode=..., transpose=...) (qmv: M small; qvm: transpose=False; splitk: large K)"),
    (r"_quantize_dequantize$", "mx.quantize + mx.dequantize round trip of fp modes (QQLinear-style fake quant)"),
    (r"_dequantize$", "mx.dequantize(mode=...)"),
    (r"_quantize$", "mx.quantize(mode=...)"),
    (r"^(row|col|all|init)_reduce", "mx.sum/prod/max/min/all/any (row = reduce last axis, col = other axes, all = full reduce)"),
    (r"^arange", "mx.arange"),
    (r"^argm(ax|in)", "mx.argmax / mx.argmin"),
    (r"softmax", "mx.softmax (precise=True -> *_precise)"),
    (r"logsumexp", "mx.logsumexp"),
    (r"fft|^rader|^bluestein|^four_step|^generate_bluestein", "mx.fft.fft/ifft/rfft/irfft/fftn (four_step: n > 4096; rader/bluestein: prime factors > 13)"),
    (r"arg_block_sort", "mx.argsort / mx.argpartition (nc = sort axis not last)"),
    (r"block_sort|mbsort", "mx.sort / mx.argsort / mx.partition (mbsort: rows > 2048 elements)"),
    (r"_scan_", "mx.cumsum/cumprod/cummax/cummin/logcumsumexp (reverse=, inclusive=; strided = axis not last)"),
    (r"^cross_entropy", "mx.fast.cross_entropy (+ grad)"),
    (r"^depthwise_conv|^implicit_gemm_conv|^winograd|^naive_unfold", "mx.conv1d/conv2d/conv3d/conv_general/conv_transpose*"),
    (r"^dot_product", "mx.matmul / inner with M == N == 1"),
    (r"gated_delta", "mx.fast.gated_delta_update (+ grad)"),
    (r"^gemv_(t_)?outmask|^steel_gemm_block", "mx.block_masked_mm"),
    (r"gather", "mx.gather_mm (gemv_gather: M == 1; rhs: sorted indices)"),
    (r"^steel_segmented_mm", "mx.segmented_mm"),
    (r"^gemv|^steel_gemm", "mx.matmul / mx.addmm (gemv: one side is a vector; splitk: large K, small M*N)"),
    (r"layer_norm|vjp_layer|^layer$", "mx.fast.layer_norm (+ grad)"),
    (r"^rms|vjp_rms", "mx.fast.rms_norm (+ grad)"),
    (r"^vjp$", "grad of mx.fast.layer_norm / rms_norm"),
    (r"^rope", "mx.fast.rope (single: one position; freqs: freqs=; large: big T*D)"),
    (r"^sdpa_vjp", "mx.grad of mx.fast.scaled_dot_product_attention"),
    (r"^sdpa|^steel_attention", "mx.fast.scaled_dot_product_attention (vector: q_len <= 8; steel: q_len > 8)"),
    (r"^searchsorted", "mx.searchsorted"),
    (r"^rbits", "mx.random.bits/uniform/normal/... (rbitsc: contiguous keys)"),
    (r"^fence|^input_coherent", "internal synchronisation (no API)"),
]

_TORCH_SPECIAL = {"bessel_j0", "bessel_j1", "bessel_y0", "bessel_y1", "modified_bessel_i0",
                  "modified_bessel_i1", "modified_bessel_k0", "modified_bessel_k1",
                  "scaled_modified_bessel_k0", "scaled_modified_bessel_k1", "spherical_bessel_j0",
                  "chebyshev_polynomial_t", "chebyshev_polynomial_u", "chebyshev_polynomial_v",
                  "chebyshev_polynomial_w", "shifted_chebyshev_polynomial_t",
                  "shifted_chebyshev_polynomial_u", "shifted_chebyshev_polynomial_v",
                  "shifted_chebyshev_polynomial_w", "hermite_polynomial_h", "hermite_polynomial_he",
                  "laguerre_polynomial_l", "legendre_polynomial_p", "entr", "erfcx", "i0e", "i1",
                  "i1e", "zeta", "xlog1py", "airy_ai", "log_ndtr", "ndtr", "ndtri", "sinc"}

_API_TORCH = [
    (r"^(mb_sort_block|mb_merge|sort_block|radix_)", "torch.sort / argsort(stable=) / topk / kthvalue / median (radix: large rows; topk/fkey variants)"),
    (r"^median", "torch.median / nanmedian (dim=)"),
    (r"^cat$", "torch.cat / torch.stack"),
    (r"^gemv", "torch.mv / matmul / linear with a vector operand"),
    (r"^naive_(bmm|addbmm|baddbmm)$|^matmul$|^addmm$|^inner$", "torch.bmm / addbmm / baddbmm / mm / addmm on dtypes MPSGraph lacks (integer, complex)"),
    (r"^conv", "F.conv1d / conv2d / conv3d (depthwise, channels_last)"),
    (r"^grouped_mm", "torch._grouped_mm (MoE)"),
    (r"^scaled_mm", "torch._scaled_mm (float8)"),
    (r"int4pack|int8pack", "torch._weight_int4pack_mm / _weight_int8pack_mm"),
    (r"^int_mm", "torch._int_mm"),
    (r"^prefill_attention|^sdpa", "F.scaled_dot_product_attention"),
    (r"^(cumsum|cumprod|cummax|cummin|logcumsumexp)", "torch.cumsum / cumprod / cummax / cummin / logcumsumexp"),
    (r"^copy_conj", "materialising .conj() views (resolve_conj, copy_)"),
    (r"^copy_neg", "materialising neg-bit views (resolve_neg)"),
    (r"^copy_identity|^contiguous_byte_copy", "Tensor.to(dtype) / copy_ / .contiguous() of strided views"),
    (r"^fill$", "Tensor.fill_ / torch.full / zero_"),
    (r"^(constant_pad_nd)", "F.pad(mode='constant')"),
    (r"^(reflection|replication)_pad", "F.pad(mode='reflect'|'replicate') (+ backward)"),
    (r"^upsample", "F.interpolate (+ backward)"),
    (r"^grid_sampler", "F.grid_sample (+ backward)"),
    (r"^(apply|factor|gemm|laswp|lu|trsm|transposeInPlace|unpack_pivots)", "torch.linalg.lu_factor / lu / solve / inv / det / cholesky"),
    (r"^(geqrf|orgqr|householder)", "torch.linalg.qr / householder_product / geqrf"),
    (r"^(svd|eigh)_jacobi", "torch.linalg.svd / eigh"),
    (r"^triangular_solve", "torch.linalg.solve_triangular / triangular_solve"),
    (r"^(bernoulli|cauchy|exponential|geometric|log_normal|normal|poisson|random|uniform_dist|standard_|dirichlet_grad|randperm)",
     "torch random sampling (bernoulli, Tensor.cauchy_/exponential_/geometric_/log_normal_, normal, poisson, randint, rand, _standard_gamma, binomial, dirichlet, randperm)"),
    (r"^fused_(adam|sgd)", "torch.optim.Adam/AdamW/SGD(fused=True)"),
    (r"^amp", "torch.amp.GradScaler (_amp_foreach_non_finite_check_and_unscale_, _amp_update_scale_)"),
    (r"^embedding", "F.embedding / F.embedding_bag (+ backward)"),
    (r"^hist", "torch.histc / torch.histogramdd"),
    (r"^(unique|mark_unique|mark_segments|compute_output_positions)", "torch.unique / unique_consecutive (return_inverse/counts)"),
    (r"^(spmm|dense_sparse|coalesce|flatten_indices|build_|intersect_binary|fused_gather_mul|softmax_sparse|compute_offsets)", "torch.sparse ops (coalesce, sparse @ dense, sparse.softmax, sparse_mask)"),
    (r"^ctc_loss", "F.ctc_loss (+ backward)"),
    (r"^nllnd_loss", "F.nll_loss / cross_entropy with N-D input"),
    (r"^cdist", "torch.cdist backward"),
    (r"^(polar|make_complex)$", "torch.polar / torch.complex"),
    (r"^(linspace|logspace|arange|eye|tril_indices|triu_indices)", "factories (linspace, logspace, arange, eye, tril/triu_indices)"),
    (r"^layer_norm", "F.layer_norm"), (r"^rms_norm", "F.rms_norm"), (r"^group_norm", "F.group_norm (+ backward)"),
    (r"^log_softmax", "F.log_softmax"), (r"^softmax", "F.softmax"),
    (r"^(max_pool|avg_pool|max_unpool)", "F.max_pool*d / avg_pool*d / max_unpool*d (+ backward)"),
    (r"^(col2im|im2col)", "F.fold / F.unfold"),
    (r"^unfold_backward", "Tensor.unfold (+ backward)"),
    (r"^nchw_to_nhwc|^conv_weight", "channels_last conversion (to(memory_format=torch.channels_last))"),
    (r"^dropout", "F.dropout (training)"),
    (r"^index_check|^index_put|^index_select|^index_copy|^index_fill|^index_add|^index_reduce",
     "torch.index_put_ / index_select / index_copy / index_fill / index_add / index_reduce, x[idx] (= v)"),
    (r"^scatter_nonzero|^count_nonzero_prefix|^prefix_sum|^kogge_stone|^shift_right", "torch.nonzero / argwhere / masked_select"),
    (r"^scatter", "torch.scatter / scatter_add / scatter_reduce"),
    (r"^gather", "torch.gather"),
    (r"^masked_fill", "Tensor.masked_fill_"),
    (r"^where$", "torch.where"),
    (r"^(tril|triu)$", "torch.tril / torch.triu"),
    (r"^flip", "torch.flip"),
    (r"^assert_async", "torch._assert_async"),
    (r"^repeat_interleave", "torch.repeat_interleave"),
    (r"^renorm", "torch.renorm"),
    (r"^cross$", "torch.linalg.cross"),
    (r"^(igamma|igammac)$", "torch.special.gammainc / gammaincc"),
    (r"^polygamma", "torch.polygamma"),
    (r"^(div_true|div_floor|div_trunc)", "torch.div(rounding_mode=None|'floor'|'trunc')"),
    (r"^(add|sub|lerp)_alpha", "torch.add/sub(alpha=) / torch.lerp with tensor weight"),
    (r"^sqr$", "torch.square"),
    (r"^shrink_backward$", "autograd of F.hardshrink / F.softshrink"),
    (r"^compute_linear_combination", "torch._compute_linear_combination (internal, e.g. matrix_exp)"),
    (r"^frexp", "torch.frexp"),
    (r"^round_decimals", "torch.round(decimals=)"),
]


def api_for(lib: str, family: str) -> str:
    """Python API that reaches a kernel family (best effort, from the libraries' sources)."""
    if lib == "mlx":
        m = re.match(r"^(unary|binary)_(\w+)$", family)
        if m:
            table = _MLX_UNARY_API if m.group(1) == "unary" else _MLX_BINARY_API
            return table.get(m.group(2), "mx." + _snake(m.group(2)))
        for rx, api in _API_MLX:
            if re.search(rx, family):
                return api
        return ""
    if lib == "torch":
        mpp = " (mpp: Metal Performance Primitives tensor-op variant)" if "_mpp" in family else ""
        if "_reduction" in family:
            op = family.split("_reduction")[0]
            op = {"norm_l0": "linalg.vector_norm(ord=0)", "norm_l1": "linalg.vector_norm(ord=1)",
                  "norm_l2": "linalg.vector_norm", "norm_l2_combine": "linalg.vector_norm (large dims)",
                  "norm_inf": "linalg.vector_norm(ord=inf)", "norm_neginf": "linalg.vector_norm(ord=-inf)",
                  "max": "amax / max(dim)", "min": "amin / min(dim)"}.get(op, op)
            narrow = " (narrow: small reduced dim)" if "narrow" in family else ""
            return f"torch.{op} over dims" + narrow
        for rx, api in _API_TORCH:
            if re.search(rx, family):
                return api + mpp
        base = family
        bwd = base.endswith("_backward")
        base = re.sub(r"_(forward|backward)$", "", base)
        api = ("torch.special." if base in _TORCH_SPECIAL else "torch.") + base
        return f"autograd of {api}" if bwd else api
    if lib == "ggml":
        base = family
        if "tensor" in base.split("_"):
            return api_for("ggml", base.replace("_tensor", "")) + \
                " (Metal 4 tensor-API variant: default on M5+, GGML_METAL_TENSOR_ENABLE=1 on older GPUs)"
        for a, b in (("mul_mm_id", "MUL_MAT_ID"), ("mul_mv_id", "MUL_MAT_ID"), ("mul_m", "MUL_MAT"),
                     ("flash_attn_ext", "FLASH_ATTN_EXT"), ("cpy", "CPY / DUP / CONT"),
                     ("rope", "ROPE"), ("soft_max", "SOFT_MAX"), ("bin_fuse", "ADD/SUB/MUL/DIV (fused)"),
                     ("unary", "UNARY"), ("swiglu", "GLU"), ("geglu", "GLU"), ("reglu", "GLU"),
                     ("rms_norm", "RMS_NORM (+ fused MUL/ADD)"), ("norm", "NORM (+ fused MUL/ADD)")):
            if base.startswith(a):
                return "GGML_OP_" + b
        return "GGML_OP_" + re.sub(r"_(f32|f16|bf16)$", "", base).upper()
    return ""


def hw_gated(lib: str, family: str) -> str:
    """Reason a family cannot run on this machine's GPU, or ''."""
    if lib == "mlx" and "nax" in family.split("_"):
        return "NAX (needs an Apple GPU generation >= 17 (M5) and macOS 26.2)"
    return ""


# --------------------------------------------------------------------------- fuzz catalog

def fuzz_ops() -> dict:
    """{lib: {op name}} of the API fuzzer's catalog (empty if it cannot be imported)."""
    try:
        from airlean.fuzz.ops import registry
        out: dict = defaultdict(set)
        for (lib, name) in registry():
            out[lib].add(name)
        return dict(out)
    except Exception:  # noqa: BLE001 - optional fuzzer package may be absent or fail to import
        return {}


_FUZZ_PREFIX = re.compile(r"^(c|cu|u|int|grad|cg|true_divide)_")


def fuzz_hits(api: str, family: str, ops: set) -> list:
    """Fuzz catalog ops whose name appears in a family's API string or name (heuristic)."""
    words = set(re.findall(r"[a-z][a-z0-9_]*", (api + " " + family).lower()))
    words |= {w.split(".")[-1] for w in words}
    hits = []
    for op in sorted(ops):
        base = _FUZZ_PREFIX.sub("", op)
        if op in words or base in words:
            hits.append(op)
    return hits


# --------------------------------------------------------------------------- fuzz-catalog pass

_FUZZCAT_CHILD = r'''
import sys, time, numpy as np
sys.path.insert(0, {repo!r})
from airlean.fuzz import ops, gen, core
lib = {lib!r}
for op in sorted(n for (l, n) in ops.registry() if l == lib):
    spec = ops.get(lib, op)
    rng = np.random.default_rng({seed})
    t0 = time.time()
    for i in range({cases}):
        if time.time() - t0 > 20:
            break
        try:
            case = spec.gen(gen.Ctx(rng, lib))
            if case.nbytes() <= (64 << 20):
                core.run_device(spec, case, "gpu")
        except Exception:
            pass
'''


def record_fuzz_catalog(lib: str, python: str, out: Path, cases: int = 10, seed: int = 12345) -> int:
    """Record one pass over the API fuzzer's whole catalog for `lib` (cases per op, inputs up to
    64 MiB, no value checks, no buffer snapshots) so the kernels the plain fuzzer reaches can
    be counted.  Returns the number of recorded dispatches."""
    from airlean.record.recorder import record
    code = _FUZZCAT_CHILD.format(repo=str(REPO), lib=lib, cases=cases, seed=seed)
    ds = record(code, out, snapshot=False, python=python, check=False, timeout=5400, extents=False)
    return len(ds)


# --------------------------------------------------------------------------- aggregation

@dataclass
class FamilyStat:
    lib: str
    family: str
    total: int = 0
    hit: int = 0
    dispatches: int = 0
    dt_total: Counter = field(default_factory=Counter)
    dt_hit: Counter = field(default_factory=Counter)
    missing: list = field(default_factory=list)
    jit: bool = False

    @property
    def never(self) -> int:
        return self.total - self.hit

    def dtypes_never(self) -> list:
        return [d for d in sorted(self.dt_total, key=_dt_key) if not self.dt_hit.get(d)]


def _dt_key(d: str):
    return (CANON.index(d) if d in CANON else 99, d)


@dataclass
class LibCoverage:
    lib: str
    label: str
    names_total: int
    names_hit: int
    slots_total: int
    slots_hit: int
    families: dict
    dt_total: Counter
    dt_hit: Counter
    by_libfile: Counter
    notes: list


def merge_names(exercised: dict) -> Counter:
    """{(kernel, kind, lib file): n} -> {kernel: n}."""
    out: Counter = Counter()
    for (k, _kd, _lb), n in exercised.items():
        out[k] += n
    return out


def aggregate(u: Universe, exercised: dict) -> LibCoverage:
    """Coverage of one library's universe by the exercised kernels."""
    names = merge_names(exercised)
    fams: dict = {}
    dt_total: Counter = Counter()
    dt_hit: Counter = Counter()

    def add(info_family, dtypes, hit, n, label, jit=False):
        st = fams.get(info_family)
        if st is None:
            st = fams[info_family] = FamilyStat(u.lib, info_family, jit=jit)
        st.total += 1
        if hit:
            st.hit += 1
            st.dispatches += n
        else:
            st.missing.append(label)
        for d in (sorted(set(dtypes), key=_dt_key) or ["-"]):
            st.dt_total[d] += 1
            dt_total[d] += 1
            if hit:
                st.dt_hit[d] += 1
                dt_hit[d] += 1

    names_hit = 0
    for n in sorted(u.names):
        info = parse_kernel(n, u.lib)
        hit = n in names
        names_hit += hit
        add(info.family, info.dtypes, hit, names.get(n, 0), n)
    slots_hit: Counter = Counter()
    if u.slots:
        for n, c in names.items():
            info = parse_mlx_jit(n) if u.lib == "mlx" else None
            if info is not None:
                slots_hit[jit_slot(info)] += c
        for slot in sorted(u.slots, key=repr):
            label = slot[0] + "[" + ",".join(slot[1]) + (f",{slot[2]}" if len(slot) > 2 else "") + "]"
            add(slot[0], slot[1], slot in slots_hit, slots_hit.get(slot, 0), label, jit=True)
    by_libfile: Counter = Counter()
    seen = set()
    for (k, kd, lb) in exercised:
        if k in u.names and (k, lb) not in seen:
            seen.add((k, lb))
            by_libfile[lb or kd or "?"] += 1
    return LibCoverage(u.lib, u.label, len(u.names), names_hit, len(u.slots),
                       sum(1 for s in u.slots if s in slots_hit), fams, dt_total, dt_hit,
                       by_libfile, list(u.notes))


_OTHER_RULES = [
    (lambda k, kd, lb: "." in k or " " in k, "API names in fuzz logs (not kernels)"),
    (lambda k, kd, lb: k.startswith("generated_kernel"), "torch.compile / Inductor generated kernels"),
    (lambda k, kd, lb: kd == "source" and ("_contiguous" in k or "_strided_" in k), "mx.compile fused kernels"),
    (lambda k, kd, lb: lb == "default.metallib" or k[:7].lower() in ("ndarray", "mpsgrap") or k.startswith(("MPS", "mps")),
     "Apple MPS / MPSGraph internal kernels"),
    (lambda k, kd, lb: k.startswith("kernel_"), "ggml kernels of another llama.cpp build"),
    (lambda k, kd, lb: lb == "mlx.metallib", "MLX kernels of another version (0.32.4 names)"),
    (lambda k, kd, lb: lb.endswith(".metallib") and kd == "metallib", "PyTorch kernels of another version (2.9.1, nightly)"),
    (lambda k, kd, lb: kd == "source", "other run-time compiled kernels (tinygrad, candle, custom)"),
]


def other_exercised(exercised: dict, universes: dict) -> Counter:
    """Distinct exercised kernel names outside every universe, by category."""
    known = set().union(*(u.names for u in universes.values())) if universes else set()
    out: Counter = Counter()
    seen = set()
    for (k, kd, lb) in exercised:
        if k in known or parse_mlx_jit(k) is not None or k in seen:
            continue
        seen.add(k)
        for rule, cat in _OTHER_RULES:
            if rule(k, kd, lb):
                out[cat] += 1
                break
        else:
            out["unclassified"] += 1
    return out


# --------------------------------------------------------------------------- report

def _pct(a: int, b: int) -> str:
    return f"{100.0 * a / b:.1f}%" if b else "-"


def _summary_cells(c: LibCoverage) -> tuple:
    fams = c.families.values()
    anyc = sum(1 for f in fams if f.hit)
    slots = f"{c.slots_hit} / {c.slots_total} ({_pct(c.slots_hit, c.slots_total)})" if c.slots_total else "-"
    return (f"{c.names_hit} / {c.names_total} ({_pct(c.names_hit, c.names_total)})",
            f"{anyc} / {len(c.families)}", slots)


def _md(s: str) -> str:
    return s.replace("|", "/")


def render(covs: dict, other: Counter, fuzz: dict, top: int = 25, max_zero: int = 60,
           base: dict | None = None, extra_label: str = "") -> str:
    """Markdown report.  `covs`: coverage with every source; `base`: coverage without the
    extra roots (shown side by side in the summary when given)."""
    L = []
    w = L.append
    if base:
        w(f"| Library | Exact kernels: recordings in out/ | Exact kernels: {extra_label} "
          f"| Families with any coverage | JIT slots |")
        w("|---|---|---|---|---|")
        for lib, c in covs.items():
            b = _summary_cells(base[lib])
            a = _summary_cells(c)
            slots = f"{b[2]} -> {a[2]}" if c.slots_total else "-"
            w(f"| {c.label} | {b[0]} | {a[0]} | {b[1]} -> {a[1]} | {slots} |")
    else:
        w("| Library | Exact kernels exercised | Families with any coverage | JIT slots exercised |")
        w("|---|---|---|---|")
        for lib, c in covs.items():
            a = _summary_cells(c)
            w(f"| {c.label} | {a[0]} | {a[1]} | {a[2]} |")
    w("")
    for lib, c in covs.items():
        gated = [f for f in c.families.values() if hw_gated(lib, f.family)]
        if gated:
            gt = sum(f.total for f in gated)
            gh = sum(f.hit for f in gated)
            w(f"- {lib}: {gt} kernels in {len(gated)} families are hardware-gated "
              f"({hw_gated(lib, gated[0].family)}; {gh} exercised); without them "
              f"{c.names_hit - gh} / {c.names_total - gt} "
              f"({_pct(c.names_hit - gh, c.names_total - gt)}) reachable kernels were exercised.")
        if c.by_libfile:
            w(f"- {lib}: exercised universe names by recorded library file: "
              + ", ".join({"?": f"findings/log files {v}", "metallib": f"metallib without a recorded path {v}"}
                          .get(k, f"`{k}` {v}")
                          for k, v in c.by_libfile.most_common(6)) + ".")
        for n in c.notes:
            w(f"- {lib}: {n}.")
    w("")
    w("### Per dtype")
    w("")
    w("A kernel counts once for every distinct dtype in its name (input, output, accumulator).")
    w("")
    dts = [d for d in CANON + ("-",) if any(c.dt_total.get(d) for c in covs.values())]
    w("| dtype | " + " | ".join(covs) + " |")
    w("|---|" + "---|" * len(covs))

    def cell(h, t):
        return f"{h} / {t} ({_pct(h, t)})" if t else ""
    for d in dts:
        w(f"| {d} | " + " | ".join(cell(c.dt_hit.get(d, 0), c.dt_total.get(d, 0))
                                   for c in covs.values()) + " |")
    qt = {lib: (sum(v for d, v in c.dt_hit.items() if d not in CANON and d != "-"),
                sum(v for d, v in c.dt_total.items() if d not in CANON and d != "-"))
          for lib, c in covs.items()}
    if any(t for _, t in qt.values()):
        w("| block-quantised (ggml q*/iq*/tq*/mxfp4/nvfp4/f8) | "
          + " | ".join(cell(*qt[lib]) for lib in covs) + " |")
    w("")
    for lib, c in covs.items():
        ops = fuzz.get(lib if lib != "ggml" else "", set())
        fams = sorted((f for f in c.families.values() if not hw_gated(lib, f.family)),
                      key=lambda f: (-f.never, f.family))
        w(f"### {lib}: top {top} families by never-exercised instantiations")
        w("")
        w("| Family | Never run / total | Never-run dtypes | API | Fuzz catalog ops (name match) |")
        w("|---|---|---|---|---|")
        for f in fams[:top]:
            api = api_for(lib, f.family)
            hits = fuzz_hits(api, f.family, ops) if ops else []
            w(f"| `{f.family}` | {f.never} / {f.total} | {', '.join(f.dtypes_never()) or '-'} "
              f"| {_md(api)} | {', '.join(hits[:6]) or '-'} |")
        w("")
        zero = [f for f in c.families.values() if not f.hit and not hw_gated(lib, f.family)]
        zero.sort(key=lambda f: (-f.total, f.family))
        w(f"### {lib}: families with zero coverage ({len(zero)}, {sum(f.total for f in zero)} instantiations)")
        w("")
        w("| Family | Instantiations | dtypes | API | Fuzz catalog ops (name match) |")
        w("|---|---|---|---|---|")
        for f in zero[:max_zero]:
            api = api_for(lib, f.family)
            hits = fuzz_hits(api, f.family, ops) if ops else []
            w(f"| `{f.family}` | {f.total} | {', '.join(sorted(f.dt_total, key=_dt_key))} | {_md(api)} "
              f"| {', '.join(hits[:6]) or '-'} |")
        if len(zero) > max_zero:
            w("")
            w(f"Other zero-coverage {lib} families: "
              + ", ".join(f"`{f.family}` ({f.total})" for f in zero[max_zero:]) + ".")
        w("")
    if other:
        w("### Exercised kernels outside the universes")
        w("")
        w("| Category | Distinct names |")
        w("|---|---|")
        for k, v in other.most_common():
            w(f"| {k} | {v} |")
        w("")
    return "\n".join(L)


BEGIN = "<!-- BEGIN GENERATED: python -m airlean.dev.coverage --md REPORT.md -->"
END = "<!-- END GENERATED -->"


def write_md(path: Path, generated: str) -> None:
    """Replace the generated block of `path` (keep hand-written text around it)."""
    block = f"{BEGIN}\n\n{generated}\n{END}"
    if path.exists():
        text = path.read_text()
        if BEGIN in text and END in text:
            pre, rest = text.split(BEGIN, 1)
            post = rest.split(END, 1)[1]
            path.write_text(pre + block + post)
            return
    path.write_text("# Kernel coverage\n\n" + block + "\n")


def to_json(covs: dict, other: Counter) -> dict:
    out = {"other": dict(other)}
    for lib, c in covs.items():
        out[lib] = {
            "label": c.label, "names_total": c.names_total, "names_hit": c.names_hit,
            "slots_total": c.slots_total, "slots_hit": c.slots_hit,
            "dtypes": {d: [c.dt_hit.get(d, 0), t] for d, t in c.dt_total.items()},
            "families": {f.family: {"total": f.total, "hit": f.hit, "dispatches": f.dispatches,
                                    "dtypes_never": f.dtypes_never(), "api": api_for(lib, f.family),
                                    "hw_gated": hw_gated(lib, f.family), "missing": f.missing}
                         for f in c.families.values()},
        }
    return out


# --------------------------------------------------------------------------- support

def lean_support(files: list) -> list:
    """For each (.ll path, kernel names or None for all): {kernel: constructs} of the constructs
    that stop the Lean finder when executed (coveragecheck, lean/AIRLean/Coverage/Support.lean:
    arguments it cannot bind, instructions it compiles to a stop, calls of functions it does not
    model), or the message of a file that does not parse. An upper bound per kernel: a construct
    may sit on a path a given launch never takes; stops that depend on values are not seen."""
    if not files:
        return []
    out = leanexe.ask_json("coveragecheck", "coverage --support",
                           [{"support": str(Path(f).resolve()), "kernels": None if ks is None else sorted(ks)}
                            for f, ks in files], timeout=3600)
    return [{k: cons for k, cons in a["support"]} if "support" in a else str(a.get("error", a))
            for a in out]


def _support_lls(files: list):
    """(kernel, constructs) for the kernels of .ll files (path, kernel names or None for all);
    a file that does not parse gives its requested kernels (or its name) `parse: MESSAGE`."""
    for (f, ks), r in zip(files, lean_support(files)):
        if isinstance(r, str):
            for k in sorted(ks) if ks is not None else [Path(f).name]:
                yield k, [f"parse: {r}"]
        else:
            yield from sorted(r.items())


def _support_ll(path: Path, kernels=None):
    """(kernel, constructs) for the kernels of one .ll file (all, or those in `kernels`)."""
    yield from _support_lls([(path, kernels)])


def _support_metallib(path: Path):
    """Every kernel of a .metallib, extracted one at a time to a temporary directory."""
    import tempfile

    from airlean.air.compile import list_metallib_functions, ll_from_metallib
    for name, fe in sorted(list_metallib_functions(path).items()):
        if fe.type != 2:
            continue
        with tempfile.TemporaryDirectory() as td:
            try:
                ll = ll_from_metallib(path, name, out_dir=td)
            except Exception as e:  # noqa: BLE001
                yield name, [f"extract: {e}"]
                continue
            yield from _support_ll(ll, {name})


def _support_recording(path: Path, launches: Counter):
    """The distinct kernels of a recording, found as stage B finds them
    (pipeline.ll_for_dispatch); `launches` counts the dispatches per kernel."""
    from airlean.engine.pipeline import ll_for_dispatch
    from airlean.record.reader import read_without_snapshots
    ds, _full = read_without_snapshots(path)
    seen = {}
    for d in ds:
        launches[d.kernel] += 1
        seen.setdefault((d.kernel, d.library_path, d.source), d)
    for d in seen.values():
        ll, how = ll_for_dispatch(d, None)
        if ll is None:
            yield d.kernel, [f"no AIR: {how}"]
        else:
            yield from _support_ll(Path(ll), {d.kernel})


def support_scan(paths: Iterable[Path]) -> tuple:
    """({kernel: constructs}, Counter of launches per kernel) over .ll files, directories of
    them, .metallib files and recordings (.jsonl)."""
    res, launches = {}, Counter()
    for p in paths:
        p = Path(p)
        if p.is_dir():
            items = _support_lls([(f, None) for f in sorted(p.rglob("*.ll"))])
        elif p.suffix == ".metallib":
            items = _support_metallib(p)
        elif p.suffix == ".jsonl":
            items = _support_recording(p, launches)
        else:
            items = _support_ll(p)
        for k, cons in items:
            res[k] = sorted(set(res.get(k, ())) | set(cons))
    return res, launches


def render_support(res: dict, launches: Counter, top: int = 25) -> str:
    """Kernels per unsupported construct (and launches, for recordings), then each kernel."""
    by = defaultdict(list)
    for k, cons in res.items():
        for c in cons:
            by[c].append(k)
    blocked = sum(1 for c in res.values() if c)
    L = [f"{blocked} of {len(res)} kernels use a construct stage B does not model", ""]
    if by:
        L += ["| Construct | Kernels | Launches |", "|---|---|---|"]
        for c, ks in sorted(by.items(), key=lambda kv: (-len(kv[1]), kv[0]))[:top]:
            L.append(f"| {_md(c)} | {len(ks)} | {sum(launches[k] for k in ks)} |")
        L += ["", "| Kernel | Unsupported |", "|---|---|"]
        for k in sorted(k for k, c in res.items() if c):
            L.append(f"| {_md(k)} | {_md('; '.join(res[k]))} |")
    return "\n".join(L)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="python -m airlean.dev.coverage", description=__doc__.split("\n")[0])
    ap.add_argument("--md", type=Path, help="write/refresh the generated block of this Markdown file")
    ap.add_argument("--json", type=Path, help="write per-family details (incl. missing names) as JSON")
    ap.add_argument("--root", type=Path, action="append", help="directories/files to scan (default: out/)")
    ap.add_argument("--extra-root", type=Path, action="append",
                    help="more recordings, reported as a second column (e.g. a recorded fuzz-catalog pass)")
    ap.add_argument("--extra-label", default="+ recorded fuzz-catalog pass")
    ap.add_argument("--no-scan", action="store_true", help="use only cached per-file scan results")
    ap.add_argument("--max-load", type=float, help=loadwait.HELP)
    ap.add_argument("--mlx-metallib", type=Path, default=DEFAULT_MLX_METALLIB)
    ap.add_argument("--torch-dylib", type=Path, default=DEFAULT_TORCH_DYLIB)
    ap.add_argument("--ggml-src", type=Path, default=DEFAULT_GGML_SRC)
    ap.add_argument("--top", type=int, default=25)
    ap.add_argument("--no-fuzz-catalog", action="store_true")
    ap.add_argument("-v", "--verbose", action="store_true")
    ap.add_argument("--support", type=Path, nargs="+", metavar="PATH",
                    help="instead: list the constructs stage B does not model, per kernel, in "
                         ".ll files, directories of them, .metallib files or recordings")
    ap.add_argument("--record-fuzz-catalog", metavar="LIB=PYTHON", action="append", default=[],
                    help="first record one pass of the fuzz catalog (e.g. mlx=out/venvs/mlx0325/bin/python) "
                         "to out/recordings/coverage/fuzzcat_<lib>.jsonl and add it as an extra root")
    a = ap.parse_args(argv)
    loadwait.set_limit(a.max_load)
    if a.support:
        res, launches = support_scan(a.support)
        if a.json:
            a.json.write_text(json.dumps(res, indent=1))
        print(render_support(res, launches, a.top))
        return 0
    for spec in a.record_fuzz_catalog:
        lib, py = spec.split("=", 1)
        out = OUT / "recordings" / "coverage" / f"fuzzcat_{lib}.jsonl"
        n = record_fuzz_catalog(lib, py, out)
        print(f"recorded {n} dispatches of the {lib} fuzz catalog to {out}", file=sys.stderr)
        a.extra_root = (a.extra_root or []) + [out]
    us = load_universes(a.mlx_metallib, a.torch_dylib, a.ggml_src)
    if not us:
        print("no library universe found (see --mlx-metallib/--torch-dylib/--ggml-src)", file=sys.stderr)
        return 2
    ex = collect_exercised(a.root or DEFAULT_ROOTS, scan=not a.no_scan, verbose=a.verbose)
    base = None
    if a.extra_root:
        base = {lib: aggregate(u, ex) for lib, u in us.items()}
        ex2 = collect_exercised(a.extra_root, scan=not a.no_scan, verbose=a.verbose)
        for k, n in ex2.items():
            ex[k] = ex.get(k, 0) + n
    covs = {lib: aggregate(u, ex) for lib, u in us.items()}
    other = other_exercised(ex, us)
    fuzz = {} if a.no_fuzz_catalog else fuzz_ops()
    text = render(covs, other, fuzz, top=a.top, base=base, extra_label=a.extra_label)
    if a.md:
        write_md(a.md, text)
    if a.json:
        a.json.write_text(json.dumps(to_json(covs, other), indent=1))
    if not a.md:
        print(text)
    else:
        for lib, c in covs.items():
            print(f"{lib}: {c.names_hit}/{c.names_total} kernels ({_pct(c.names_hit, c.names_total)})"
                  + (f", JIT slots {c.slots_hit}/{c.slots_total}" if c.slots_total else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main())
