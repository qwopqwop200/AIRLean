"""Run one `Dispatch` on the real GPU (Metal via pyobjc) and return the output buffers.

    from airlean.gpu.runner import run_on_gpu
    r = run_on_gpu(d)                       # code from d.source / d.library_path
    r = run_on_gpu(d, code="k.ll")          # or an explicit .metal / .metallib / .ll
    r = run_on_gpu(d, validation=True)      # Metal shader validation (subprocess)
    r.status, r.buffers_out[2], r.validation_messages

By default every call runs in a fresh worker subprocess (`isolate=True`): that is the only
way to enforce `timeout_s` against a GPU hang, and the only way to turn Metal's validation
layers on (MTL_SHADER_VALIDATION / MTL_DEBUG_LAYER must be in the environment before Metal
initialises).  `isolate=False` runs in-process (fast, ~ms per dispatch); a hang then only
produces status='timeout' after polling, and the GPU work may keep running.

Replay semantics:
  * one MTLBuffer (shared storage) per distinct `buffer_id` (bindings without an id get their
    own buffer), sized max(offset+length, alloc_length) over its bindings, so aliasing between
    bindings is reproduced;
  * contents: `inputs[index]` if given, else `BufferBinding.data`, else zeros, written at the
    binding offset; `BufferBinding.data_before` (bytes [0, offset), recorded for negative-stride
    reads) is written first, below every binding's contents;
  * `bytes_args` -> setBytes, `threadgroup_memory` -> setThreadgroupMemoryLength,
    `function_constants` -> MTLFunctionConstantValues (raw bytes when recorded);
  * `linked_functions` (Dispatch.extra) -> MTLLinkedFunctions, each function rebuilt from its
    recorded library (source, metallib or stitching graphs); one that cannot be fails the run;
  * `textures` (Dispatch.extra) -> 2D textures made from their replay buffer (linear layout);
  * `function_tables` (Dispatch.extra) -> visible function tables of the pipeline with the
    recorded entries; the dynamic libraries of `compile_options["libraries"]` and
    `preloaded_libraries` rebuilt from their recorded source or file;
  * `buffers_out[index]` = the `length` visible bytes (from `offset`) after completion.
"""
from __future__ import annotations

import base64
import contextlib
import copy
import ctypes
import hashlib
import json
import os
import struct
import subprocess
import sys
import tempfile
import threading
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path

from airlean.dispatch import Dispatch, LazyBytes, stored
from airlean.paths import GPU_CACHE as CACHE_DIR
from airlean.paths import GPU_TMP, REPO


@dataclass
class GpuResult:
    buffers_out: dict = field(default_factory=dict)   # index -> bytes (visible bytes after completion)
    buffers_before: dict = field(default_factory=dict)  # index -> bytes [0, offset) after completion
    status: str = "ok"                                 # 'ok' | 'error' | 'timeout' | 'validation'
    error: str = ""
    validation_messages: list = field(default_factory=list)
    gpu_time_s: float | None = None
    late: bool = False      # gpucheck.ValidationWorker: the reports may be an earlier replay's
    pipeline_stats: dict | None = None  # official MTLComputePipelineState runtime facts

    def to_dict(self) -> dict:
        d = asdict(self)
        d["buffers_out"] = {str(k): base64.b64encode(v).decode() for k, v in self.buffers_out.items()}
        d["buffers_before"] = {str(k): base64.b64encode(v).decode() for k, v in self.buffers_before.items()}
        if d["pipeline_stats"] is None:
            del d["pipeline_stats"]
        return d

    @staticmethod
    def from_dict(d: dict) -> GpuResult:
        d = dict(d)
        d["buffers_out"] = {int(k): base64.b64decode(v) for k, v in d.get("buffers_out", {}).items()}
        d["buffers_before"] = {int(k): base64.b64decode(v) for k, v in d.get("buffers_before", {}).items()}
        return GpuResult(**d)


def pipeline_stats_of(pso) -> dict[str, int]:
    """Read official MTLComputePipelineState runtime properties (exact Metal API facts, no heuristics)."""
    stats: dict[str, int] = {}
    if pso is None:
        return stats
    for attr, key, positive in (
        ("maxTotalThreadsPerThreadgroup", "max_total_threads_per_threadgroup", True),
        ("threadExecutionWidth", "thread_execution_width", True),
        ("staticThreadgroupMemoryLength", "static_threadgroup_memory_length", False),
    ):
        fn = getattr(pso, attr, None)
        if fn is None:
            continue
        try:
            val = int(fn())
        except Exception:  # noqa: BLE001 - best-effort read on live Metal PSO
            continue
        if val > 0 or (not positive and val >= 0):
            stats[key] = val
    return stats


# --------------------------------------------------------------------------- data types
# MTLDataType value -> (name, struct format, element count)
_DT = {
    3: ("float", "f", 1), 4: ("float2", "f", 2), 5: ("float3", "f", 3), 6: ("float4", "f", 4),
    16: ("half", "e", 1), 17: ("half2", "e", 2), 18: ("half3", "e", 3), 19: ("half4", "e", 4),
    29: ("int", "i", 1), 30: ("int2", "i", 2), 31: ("int3", "i", 3), 32: ("int4", "i", 4),
    33: ("uint", "I", 1), 34: ("uint2", "I", 2), 35: ("uint3", "I", 3), 36: ("uint4", "I", 4),
    37: ("short", "h", 1), 38: ("short2", "h", 2), 39: ("short3", "h", 3), 40: ("short4", "h", 4),
    41: ("ushort", "H", 1), 42: ("ushort2", "H", 2), 43: ("ushort3", "H", 3), 44: ("ushort4", "H", 4),
    45: ("char", "b", 1), 46: ("char2", "b", 2), 47: ("char3", "b", 3), 48: ("char4", "b", 4),
    49: ("uchar", "B", 1), 50: ("uchar2", "B", 2), 51: ("uchar3", "B", 3), 52: ("uchar4", "B", 4),
    53: ("bool", "?", 1), 54: ("bool2", "?", 2), 55: ("bool3", "?", 3), 56: ("bool4", "?", 4),
    81: ("long", "q", 1), 82: ("long2", "q", 2), 83: ("long3", "q", 3), 84: ("long4", "q", 4),
    85: ("ulong", "Q", 1), 86: ("ulong2", "Q", 2), 87: ("ulong3", "Q", 3), 88: ("ulong4", "Q", 4),
    121: ("bfloat", None, 1), 122: ("bfloat2", None, 2),
    123: ("bfloat3", None, 3), 124: ("bfloat4", None, 4),
}
_DT_BY_NAME = {v[0]: k for k, v in _DT.items()}


def constant_bytes(spec: dict) -> tuple[int, bytes]:
    """Function-constant spec {"type": name|int, "value": .., "raw": b64?} -> (MTLDataType, bytes)."""
    t = spec.get("type")
    dt = t if isinstance(t, int) else _DT_BY_NAME[str(t)]
    if spec.get("raw") is not None:
        return dt, base64.b64decode(spec["raw"])
    name, fmt, n = _DT[dt]
    v = spec["value"]
    vals = list(v) if isinstance(v, (list, tuple)) else [v]
    if fmt is None:  # bfloat: top half of float32 (bfloat3 padded to 4 elements)
        if n == 3 and len(vals) == 3:
            vals = vals + [0.0]
        return dt, b"".join(struct.pack("<f", float(x))[2:] for x in vals)
    if n == 3 and len(vals) == 3:  # Metal 3-vectors (including char3/uchar3/bool3) are padded to 4 elements
        vals = vals + [False if fmt == "?" else 0]
    return dt, struct.pack("<" + fmt * len(vals), *vals)


# --------------------------------------------------------------------------- code loading
def _sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()[:20]


def assemble_ll(ll_path: str | Path) -> Path:
    """Textual AIR (.ll) -> .metallib, cached under out/cache/gpu by content hash."""
    from airlean.air.compile import compile_ll_to_metallib
    ll_path = Path(ll_path)
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    lib = CACHE_DIR / f"{_sha(ll_path.read_bytes())}.metallib"
    if lib.exists():
        return lib
    tmp = CACHE_DIR / f".{lib.name}.{os.getpid()}.{threading.get_ident()}.tmp"
    try:
        built = Path(compile_ll_to_metallib(ll_path, tmp, verify_load=False))
        os.replace(built, lib)
    finally:
        if tmp.exists():
            try:
                tmp.unlink()
            except OSError:
                pass
    return lib


def resolve_code(d: Dispatch, code=None) -> tuple[str, str]:
    """('source', msl_text) or ('metallib', path) for `code` (a .metal, .metallib or .ll file),
    else for the dispatch's own source or library. With --untrusted a recorded library must lie
    in the recording's libs/ folder (airlean.engine.sandbox.library raises otherwise)."""
    if code is None:
        if d.source:
            return "source", d.source
        if d.library_path:
            from airlean.engine import sandbox
            return "metallib", str(sandbox.library(d.library_path)) if sandbox.untrusted() else d.library_path
        from airlean.gpu.render_replay import is_render_dispatch
        if is_render_dispatch(d):
            return "render", ""
        raise ValueError(f"dispatch {d.kernel!r} has no source and no library_path; pass code=")
    p = Path(code)
    suf = p.suffix.lower()
    if suf == ".metal":
        return "source", p.read_text()
    if suf == ".metallib":
        return "metallib", str(p)
    if suf == ".ll":
        return "metallib", str(assemble_ll(p))
    raise ValueError(f"cannot infer code kind of {code} (give a .metal, .metallib or .ll file)")


# --------------------------------------------------------------------------- Metal execution
_STATE: dict = {}
_STATE_LOCK = threading.RLock()
_EXEC_LOCK = threading.Lock()
_THREAD_LOCAL = threading.local()

_POOL_MAX_BUF_BYTES = 16 * 1024 * 1024
_POOL_MAX_TOTAL_BYTES = 128 * 1024 * 1024
_POOL_MAX_PER_SIZE = 8


class _BufferPool:
    """Exact-size MTLBuffer pool per device (exact length preserved for shader validation;
    zero-filled on every reuse to prevent cross-dispatch contamination; never pools timed-out
    buffers whose GPU work may still be in flight)."""

    def __init__(self) -> None:
        self._buckets: dict[int, list] = {}
        self._total = 0
        self.hits = 0
        self.misses = 0

    def acquire(self, dev, Metal, size: int):
        bucket = self._buckets.get(size)
        if bucket:
            buf = bucket.pop()
            self._total -= size
            self.hits += 1
            return buf, True
        self.misses += 1
        return dev.newBufferWithLength_options_(size, Metal.MTLResourceStorageModeShared), False

    def release(self, size: int, buf, mv=None) -> None:
        if buf is None or size > _POOL_MAX_BUF_BYTES:
            return
        bucket = self._buckets.setdefault(size, [])
        if len(bucket) >= _POOL_MAX_PER_SIZE or self._total + size > _POOL_MAX_TOTAL_BYTES:
            return
        # Zero on release so idle pooled buffers never leave stale bytes in adjacent GPU pages
        # (and are already clean when re-acquired).
        _zero_buffer(mv if mv is not None else buf.contents().as_buffer(size), size)
        bucket.append(buf)
        self._total += size

    def clear(self) -> None:
        self._buckets.clear()
        self._total = 0


def _zero_buffer(mv, size: int) -> None:
    """Zero `size` bytes of a shared MTLBuffer view without allocating a Python bytes object."""
    if size <= 0:
        return
    try:
        ctypes.memset(ctypes.addressof(ctypes.c_char.from_buffer(mv)), 0, size)
    except (TypeError, ValueError):
        mv[0:size] = bytes(size)


def _autorelease_pool():
    try:
        import objc
        return objc.autorelease_pool()
    except Exception:  # noqa: BLE001 - non-macOS / stub fallback
        return contextlib.nullcontext()


def _metal():
    if os.environ.get("AIRLEAN_NO_GPU"):
        raise RuntimeError("AIRLEAN_NO_GPU is set")
    if "dev" in _STATE:
        return _STATE
    with _STATE_LOCK:
        if "dev" not in _STATE:
            import Metal  # noqa: F401  (pyobjc)
            dev = Metal.MTLCreateSystemDefaultDevice()
            if dev is None:
                raise RuntimeError("no Metal device")
            _STATE.update(Metal=Metal, dev=dev, queue=dev.newCommandQueue(),
                          libs={}, psos={}, linked={}, bufpool=_BufferPool())
        return _STATE


def _queue(st):
    """Per-thread MTLCommandQueue for worker threads so parallel replay waves can overlap
    on the GPU without serializing on one queue; main thread keeps `st['queue']`."""
    if threading.current_thread() is threading.main_thread():
        return st["queue"]
    dev_id = id(st["dev"])
    if getattr(_THREAD_LOCAL, "dev_id", None) != dev_id or getattr(_THREAD_LOCAL, "queue", None) is None:
        _THREAD_LOCAL.queue = st["dev"].newCommandQueue()
        _THREAD_LOCAL.dev_id = dev_id
    return _THREAD_LOCAL.queue


def _reset_queue(st) -> None:
    """Replace the current thread's Metal command queue after a timeout so subsequent
    in-process replays do not stall behind a poisoned queue."""
    if threading.current_thread() is threading.main_thread():
        with _STATE_LOCK:
            st["queue"] = st["dev"].newCommandQueue()
    else:
        _THREAD_LOCAL.queue = st["dev"].newCommandQueue()
        _THREAD_LOCAL.dev_id = id(st["dev"])


def _reset_mtl4_queue(st) -> None:
    """Replace the current thread's Metal 4 command queue after a timeout."""
    dev = st["dev"]
    if not hasattr(dev, "newMTL4CommandQueue"):
        return
    if threading.current_thread() is threading.main_thread():
        with _STATE_LOCK:
            st["mtl4_queue"] = dev.newMTL4CommandQueue()
    else:
        _THREAD_LOCAL.mtl4_queue = dev.newMTL4CommandQueue()
        _THREAD_LOCAL.mtl4_dev_id = id(dev)


def _compile_options(Metal, opts: dict, st=None):
    o = Metal.MTLCompileOptions.new()
    if not opts:
        return o
    if opts.get("libraries"):
        o.setLibraries_([_dynamic_library(st, lib) for lib in opts["libraries"]])
    lv = opts.get("languageVersion")
    if isinstance(lv, str):
        maj, mnr = (lv.split(".") + ["0"])[:2]
        lv = (int(maj) << 16) | int(mnr)
    if lv:
        o.setLanguageVersion_(int(lv))
    if opts.get("mathMode") is not None and hasattr(o, "setMathMode_"):
        o.setMathMode_(int(opts["mathMode"]))
    elif opts.get("fastMathEnabled") is not None:
        o.setFastMathEnabled_(bool(opts["fastMathEnabled"]))
    if opts.get("mathFloatingPointFunctions") is not None and hasattr(o, "setMathFloatingPointFunctions_"):
        o.setMathFloatingPointFunctions_(int(opts["mathFloatingPointFunctions"]))
    if opts.get("optimizationLevel") is not None and hasattr(o, "setOptimizationLevel_"):
        o.setOptimizationLevel_(int(opts["optimizationLevel"]))
    if opts.get("enableLogging") is not None and hasattr(o, "setEnableLogging_"):
        o.setEnableLogging_(bool(opts["enableLogging"]))
    if opts.get("preserveInvariance") is not None and hasattr(o, "setPreserveInvariance_"):
        o.setPreserveInvariance_(bool(opts["preserveInvariance"]))
    if opts.get("maxTotalThreadsPerThreadgroup") and hasattr(o, "setMaxTotalThreadsPerThreadgroup_"):
        o.setMaxTotalThreadsPerThreadgroup_(int(opts["maxTotalThreadsPerThreadgroup"]))
    if opts.get("allowReferencingUndefinedSymbols") is not None and hasattr(o, "setAllowReferencingUndefinedSymbols_"):
        o.setAllowReferencingUndefinedSymbols_(bool(opts["allowReferencingUndefinedSymbols"]))
    macros = opts.get("preprocessorMacros")
    if macros:
        o.setPreprocessorMacros_({str(k): v for k, v in macros.items()})
    return o


def _library(st, kind: str, payload: str, copts: dict):
    key = (kind, _sha(payload.encode()) if kind == "source" else payload,
           json.dumps(copts, sort_keys=True, default=str))
    with _STATE_LOCK:
        lib = st["libs"].get(key)
    if lib is not None:
        return lib
    Metal, dev = st["Metal"], st["dev"]
    if kind == "source":
        lib, err = dev.newLibraryWithSource_options_error_(payload, _compile_options(Metal, copts, st), None)
    else:
        from Foundation import NSURL
        lib, err = dev.newLibraryWithURL_error_(NSURL.fileURLWithPath_(payload), None)
    if lib is None:
        raise RuntimeError(f"library load failed ({kind}): {err}")
    with _STATE_LOCK:
        return st["libs"].setdefault(key, lib)


def _dynamic_library(st, e: dict):
    """The MTLDynamicLibrary of the recorded provenance `e`: its source
    compiled as a dynamic library under its install name, or the file it was loaded from."""
    key = ("dylib", json.dumps(e, sort_keys=True, default=str), "")
    with _STATE_LOCK:
        lib = st["libs"].get(key)
    if lib is not None:
        return lib
    from Foundation import NSURL
    Metal, dev = st["Metal"], st["dev"]
    if e.get("unknown"):
        raise RuntimeError("a dynamic library the recorder could not describe")
    if e.get("source"):
        o = _compile_options(Metal, e.get("compile_options") or {}, st)
        o.setLibraryType_(Metal.MTLLibraryTypeDynamic)
        o.setInstallName_(e.get("install_name") or "")
        src, err = dev.newLibraryWithSource_options_error_(e["source"], o, None)
        lib, err = dev.newDynamicLibrary_error_(src, None) if src is not None else (None, err)
    elif isinstance(e.get("library_path"), str) and e.get("library_origin") == "newDynamicLibraryWithURL":
        lib, err = dev.newDynamicLibraryWithURL_error_(NSURL.fileURLWithPath_(e["library_path"]), None)
    elif isinstance(e.get("library_path"), str):
        src, err = dev.newLibraryWithURL_error_(NSURL.fileURLWithPath_(e["library_path"]), None)
        lib, err = dev.newDynamicLibrary_error_(src, None) if src is not None else (None, err)
    else:
        raise RuntimeError(f"dynamic library {e.get('install_name')!r}: its library was not recorded")
    if lib is None:
        raise RuntimeError(f"dynamic library {e.get('install_name')!r}: {err}")
    with _STATE_LOCK:
        return st["libs"].setdefault(key, lib)


def _constant_values(Metal, fc: dict) -> tuple:
    """(MTLFunctionConstantValues of `fc`, the buffers it points into: keep them alive)."""
    cv = Metal.MTLFunctionConstantValues.new()
    keep = []
    for k, spec in fc.items():
        dt, raw = constant_bytes(spec)
        buf = ctypes.create_string_buffer(raw, len(raw))
        keep.append(buf)
        if str(k).lstrip("-").isdigit():
            cv.setConstantValue_type_atIndex_(ctypes.addressof(buf), dt, int(k))
        else:
            cv.setConstantValue_type_withName_(ctypes.addressof(buf), dt, spec.get("name", k))
    return cv, keep


def _function(st, lib, name: str, fc: dict):
    """Function `name` of `lib`, specialised with the function constants `fc` (in the form of
    Dispatch.function_constants)."""
    Metal = st["Metal"]
    if fc:
        cv, keep = _constant_values(Metal, fc)
        fn, err = lib.newFunctionWithName_constantValues_error_(name, cv, None)
    else:
        fn = lib.newFunctionWithName_(name)
        err = None
        if fn is not None:
            # building a pipeline from an unspecialised function aborts the process
            fcd = fn.functionConstantsDictionary() or {}
            missing = [str(k) for k, c in fcd.items() if c.required()]
            if missing:
                raise RuntimeError(f"function {name!r} needs function constants {missing} "
                                   f"but the dispatch has none")
    if fn is None:
        raise RuntimeError(f"function {name!r} not found / not specialisable: {err}")
    return fn


# --------------------------------------------------------------------------- linked functions
# A pipeline built with MTLLinkedFunctions is rebuilt from the recorded provenance of each linked
# function (the recorder's fn_entry: its library's source, path or stitching graphs), or not at
# all: a function that cannot be resolved fails the replay.

_ATTRIBUTES = ("MTLFunctionStitchingAttributeAlwaysInline",)


def _linked_function(st, e: dict):
    lib = _linked_library(st, e)
    if not e.get("function"):
        return _function(st, lib, e["name"], e.get("function_constants") or {})
    # made from a descriptor: library function `function`, specialised under the name `name`
    Metal = st["Metal"]
    desc = Metal.MTLFunctionDescriptor.new()
    desc.setName_(e["function"])
    desc.setSpecializedName_(e["name"])
    cv, keep = _constant_values(Metal, e.get("function_constants") or {})
    desc.setConstantValues_(cv)
    fn, err = lib.newFunctionWithDescriptor_error_(desc, None)
    if fn is None:
        raise RuntimeError(f"function {e['function']!r} as {e['name']!r}: {err}")
    return fn


def _linked_library(st, e: dict):
    if e.get("stitched"):
        return _stitched_library(st, e["stitched"])
    if e.get("dag_functions") is not None:
        return _dag_library(st, e)
    if e.get("source"):
        return _library(st, "source", e["source"], e.get("compile_options") or {})
    path = e.get("library_path")
    if isinstance(path, str) and path:
        from airlean.engine import sandbox
        return _library(st, "metallib", str(sandbox.library(path)) if sandbox.untrusted() else path, {})
    raise RuntimeError(f"linked function {e.get('name')!r}: its library was not recorded")


def _stitched_library(st, s: dict):
    key = ("stitched", _sha(json.dumps(s, sort_keys=True).encode()), "")
    with _STATE_LOCK:
        lib = st["libs"].get(key)
    if lib is not None:
        return lib
    Metal, dev = st["Metal"], st["dev"]
    graphs = []
    for g in s["graphs"]:
        nodes = [Metal.MTLFunctionStitchingFunctionNode.alloc().initWithName_arguments_controlDependencies_(
            n["name"], [], []) for n in g["nodes"]]
        for n, spec in zip(nodes, g["nodes"]):
            n.setArguments_([nodes[a["node"]] if "node" in a else
                             Metal.MTLFunctionStitchingInputNode.alloc().initWithArgumentIndex_(a["input"])
                             for a in spec["args"]])
            n.setControlDependencies_([nodes[i] for i in spec["deps"]])
        attrs = []
        for a in g["attributes"]:
            cls = next((c for c in _ATTRIBUTES if a.startswith(c)), None)
            if cls is None:
                raise RuntimeError(f"stitching attribute {a} is not modelled")
            attrs.append(getattr(Metal, cls).new())
        out = g.get("output")
        graphs.append(Metal.MTLFunctionStitchingGraph.alloc().initWithFunctionName_nodes_outputNode_attributes_(
            g["name"], nodes[:g["n_nodes"]], None if out is None else nodes[out], attrs))
    desc = Metal.MTLStitchedLibraryDescriptor.new()
    desc.setFunctions_([_linked_function(st, e) for e in s["functions"]])
    desc.setFunctionGraphs_(graphs)
    lib, err = dev.newLibraryWithStitchedDescriptor_error_(desc, None)
    if lib is None:
        raise RuntimeError(f"stitched library failed: {err}")
    with _STATE_LOCK:
        return st["libs"].setdefault(key, lib)


def _dag_library(st, e: dict):
    """A library MPS built with the private -[MTLDevice newLibraryWithDAG:functions:error:],
    built again the same way from its recorded description and functions."""
    key = ("dag", _sha(json.dumps([e["dag"], e["dag_functions"]], sort_keys=True).encode()), "")
    with _STATE_LOCK:
        lib = st["libs"].get(key)
    if lib is None:
        fns = [_linked_function(st, f) for f in e["dag_functions"]]
        lib = st["dev"].newLibraryWithDAG_functions_error_(e["dag"], fns, None)
        if isinstance(lib, tuple):
            lib = lib[0]
        if lib is None:
            raise RuntimeError(f"the DAG library of {e.get('name')!r} could not be built")
        with _STATE_LOCK:
            lib = st["libs"].setdefault(key, lib)
    return lib


def _pipeline(st, lib, d: Dispatch):
    Metal, dev = st["Metal"], st["dev"]
    fc = d.function_constants or {}
    ex = d.extra or {}
    linked, preloaded = ex.get("linked_functions"), ex.get("preloaded_libraries")
    popts = ex.get("pipeline_options") or {}
    key = (id(lib), d.kernel, json.dumps([fc, linked, ex.get("linked_groups"), preloaded, popts], sort_keys=True,
                                         default=str))
    with _STATE_LOCK:
        pso = st["psos"].get(key)
    if pso is not None:
        return pso
    fn = _function(st, lib, d.kernel, fc)
    made = {}
    if linked is None and preloaded is None and not popts:
        pso, err = dev.newComputePipelineStateWithFunction_error_(fn, None)
    else:
        desc = Metal.MTLComputePipelineDescriptor.new()
        desc.setComputeFunction_(fn)
        if popts.get("maxTotalThreadsPerThreadgroup"):
            desc.setMaxTotalThreadsPerThreadgroup_(int(popts["maxTotalThreadsPerThreadgroup"]))
        if popts.get("threadGroupSizeIsMultipleOfThreadExecutionWidth") is not None:
            desc.setThreadGroupSizeIsMultipleOfThreadExecutionWidth_(
                bool(popts["threadGroupSizeIsMultipleOfThreadExecutionWidth"]))
        if popts.get("maxCallStackDepth") and hasattr(desc, "setMaxCallStackDepth_"):
            desc.setMaxCallStackDepth_(int(popts["maxCallStackDepth"]))
        if popts.get("supportIndirectCommandBuffers") and hasattr(desc, "setSupportIndirectCommandBuffers_"):
            desc.setSupportIndirectCommandBuffers_(True)
        if linked is not None:
            lf = Metal.MTLLinkedFunctions.new()
            for private in (False, True):
                fs = [made.setdefault(e["name"], _linked_function(st, e)) for e in linked
                      if bool(e.get("private")) == private]
                (lf.setPrivateFunctions_ if private else lf.setFunctions_)(fs)
            if ex.get("linked_groups"):
                lf.setGroups_({k: [made[n] for n in names] for k, names in ex["linked_groups"].items()})
            desc.setLinkedFunctions_(lf)
        if preloaded:
            desc.setPreloadedLibraries_([_dynamic_library(st, e) for e in preloaded])
        pso, err = dev.newComputePipelineStateWithDescriptor_options_reflection_error_(desc, 0, None, None)
    if pso is None:
        raise RuntimeError(f"pipeline creation failed for {d.kernel!r}: {err}")
    with _STATE_LOCK:
        existing = st["psos"].get(key)
        if existing is not None:
            return existing
        st["psos"][key] = pso
        st["linked"][id(pso)] = made
    return pso


def _build_tables(Metal, pso, made: dict, d: Dispatch) -> tuple[str | None, list[tuple[int, object]]]:
    """Build d.extra["function_tables"], each made again from the pipeline with its recorded
    entries. Returns `(error_or_none, [(buffer_index, table), ...])`."""
    out: list[tuple[int, object]] = []
    for t in (d.extra or {}).get("function_tables") or ():
        vd = Metal.MTLVisibleFunctionTableDescriptor.new()
        vd.setFunctionCount_(int(t["size"]))
        table = pso.newVisibleFunctionTableWithDescriptor_(vd)
        for k, name in enumerate(t["entries"]):
            if name is None:
                continue
            h = pso.functionHandleWithFunction_(made[name]) if name in made else None
            if h is None:
                return f"function table at buffer({t['index']}): {name} is not a linked function", []
            table.setFunction_atIndex_(h, k)
        out.append((int(t["index"]), table))
    return None, out


def _bind_tables(Metal, enc, pso, made: dict, d: Dispatch):
    """Bind d.extra["function_tables"], each made again from the pipeline with its recorded
    entries. An error text when an entry is not a linked function."""
    err, tables = _build_tables(Metal, pso, made, d)
    if err is not None:
        return err
    for idx, table in tables:
        enc.setVisibleFunctionTable_atBufferIndex_(table, idx)
    return None


REPLAY_TEX_TYPES = frozenset({0, 1, 2, 3, 5, 6, 7})  # 1D, 1DArray, 2D, 2DArray, Cube, CubeArray, 3D
_DEPTH_FORMATS = frozenset({250, 252, 255, 260})     # Depth16Unorm, Depth32Float, Depth24Stencil8, Depth32Stencil8
_SRGB_FORMATS = frozenset({11, 31, 71, 81})          # R8/RG8/RGBA8/BGRA8 Unorm_sRGB


def _tex_usage(Metal, pf: int, t: dict) -> int:
    ro = Metal.MTLTextureUsageShaderRead
    rw = ro | Metal.MTLTextureUsageShaderWrite
    if pf in _DEPTH_FORMATS or pf in _SRGB_FORMATS:
        return ro
    rec = t.get("usage")
    if isinstance(rec, int) and rec > 0:
        u = rec & rw
        return u if u else ro
    return rw


def _build_textures_and_samplers(
    Metal, dev, d: Dispatch, mtlbufs: dict
) -> tuple[str | None, list[tuple[int, object]], list[tuple[int, object]]]:
    """Construct d.extra["textures"] and d.extra["samplers"] for Metal 3 or Metal 4 binding.
    Buffer-backed 2D textures share their replay buffer's bytes; standalone textures (1D, 1DArray,
    2D, 2DArray, Cube, CubeArray, 3D, Depth2D, BGRA, sRGB) are allocated with their recorded
    descriptor (zero-initialized; gpucheck.chained_inputs marks their dispatch inexact so Stage A
    never promotes unrecorded texels to CONFIRMED)."""
    texs: list[tuple[int, object]] = []
    smps: list[tuple[int, object]] = []
    for t in (d.extra or {}).get("textures") or ():
        if not isinstance(t, dict) or t.get("pixel_format") is None or not t.get("width"):
            return f"texture {t.get('index') if isinstance(t, dict) else '?'}: missing descriptor metadata", [], []
        ttype = int(t.get("type", 2))
        if ttype not in REPLAY_TEX_TYPES:
            return f"texture {t.get('index')}: texture type {ttype} cannot replay", [], []
        pf = int(t["pixel_format"])
        w = max(1, int(t["width"]))
        h = max(1, int(t.get("height", 1)))
        depth = max(1, int(t.get("depth", 1)))
        usage = _tex_usage(Metal, pf, t)
        sw = t.get("swizzle")
        buf = mtlbufs.get(t.get("buffer"))
        if buf is not None and ttype == 2 and pf not in _DEPTH_FORMATS and t.get("bytes_per_row") is not None \
                and t.get("base_level", 0) == 0 and t.get("base_slice", 0) == 0:
            desc = Metal.MTLTextureDescriptor.texture2DDescriptorWithPixelFormat_width_height_mipmapped_(
                pf, w, h, False)
            desc.setStorageMode_(Metal.MTLStorageModeShared)
            desc.setUsage_(usage)
            if isinstance(sw, list) and len(sw) == 4 and hasattr(Metal, "MTLTextureSwizzleChannelsMake"):
                desc.setSwizzle_(Metal.MTLTextureSwizzleChannelsMake(int(sw[0]), int(sw[1]), int(sw[2]), int(sw[3])))
            tex = buf[0].newTextureWithDescriptor_offset_bytesPerRow_(
                desc, int(t.get("buffer_offset", 0)), int(t["bytes_per_row"]))
            if tex is None:
                return f"texture {t.get('index')}: cannot be made from its buffer", [], []
        else:
            desc = Metal.MTLTextureDescriptor.new()
            desc.setTextureType_(ttype)
            desc.setPixelFormat_(pf)
            desc.setWidth_(w)
            desc.setHeight_(1 if ttype in (0, 1) else h)
            desc.setDepth_(depth if ttype == 7 else 1)
            mips = 1 if ttype in (0, 1) else max(1, int(t.get("mipmap_levels", 1)))
            desc.setMipmapLevelCount_(mips)
            arr = max(1, int(t.get("array_length", 1))) if ttype in (1, 3, 6) else 1
            desc.setArrayLength_(arr)
            if pf in _DEPTH_FORMATS or t.get("storage") == 2:
                desc.setStorageMode_(Metal.MTLStorageModePrivate)
            else:
                desc.setStorageMode_(Metal.MTLStorageModeShared)
            desc.setUsage_(usage)
            if isinstance(sw, list) and len(sw) == 4 and hasattr(Metal, "MTLTextureSwizzleChannelsMake"):
                desc.setSwizzle_(Metal.MTLTextureSwizzleChannelsMake(int(sw[0]), int(sw[1]), int(sw[2]), int(sw[3])))
            tex = dev.newTextureWithDescriptor_(desc)
            if tex is None:
                return f"texture {t.get('index')}: cannot allocate descriptor (type={ttype}, pf={pf})", [], []
        texs.append((int(t["index"]), tex))
    for s in (d.extra or {}).get("samplers") or ():
        try:
            idx = int(s["index"]) if isinstance(s, dict) else int(s)
        except (KeyError, TypeError, ValueError):
            return f"sampler {s!r}: invalid index", [], []
        sd = Metal.MTLSamplerDescriptor.new()
        if hasattr(sd, "setSupportArgumentBuffers_"):
            sd.setSupportArgumentBuffers_(True)
        smp = dev.newSamplerStateWithDescriptor_(sd)
        if smp is None:
            return f"sampler {idx}: cannot allocate sampler state", [], []
        smps.append((idx, smp))
    return None, texs, smps


def _bind_textures(Metal, dev, enc, d: Dispatch, mtlbufs: dict):
    """Bind d.extra["textures"] and d.extra["samplers"] onto a Metal 3 compute encoder."""
    err, texs, smps = _build_textures_and_samplers(Metal, dev, d, mtlbufs)
    if err is not None:
        return err
    for idx, tex in texs:
        enc.setTexture_atIndex_(tex, idx)
    for idx, smp in smps:
        enc.setSamplerState_atIndex_(smp, idx)
    return None


def _mtl4_queue(st):
    """Per-thread MTL4CommandQueue when the device supports Metal 4."""
    dev = st["dev"]
    if not hasattr(dev, "newMTL4CommandQueue"):
        return None
    if threading.current_thread() is threading.main_thread():
        q = st.get("mtl4_queue")
        if q is None:
            q = st["mtl4_queue"] = dev.newMTL4CommandQueue()
        return q
    dev_id = id(dev)
    if getattr(_THREAD_LOCAL, "mtl4_dev_id", None) != dev_id or getattr(_THREAD_LOCAL, "mtl4_queue", None) is None:
        _THREAD_LOCAL.mtl4_queue = dev.newMTL4CommandQueue()
        _THREAD_LOCAL.mtl4_dev_id = dev_id
    return _THREAD_LOCAL.mtl4_queue


def _execute_mtl4(st, pso, d: Dispatch, groups: dict, mtlbufs: dict, timeout_s: float) -> GpuResult | None:
    """Native Metal 4 MTL4ArgumentTable + MTL4ComputeCommandEncoder replay path.
    Reconstructs buffers, textures, samplers, visible function tables, and acceleration structures
    into an MTL4ArgumentTable and MTLResidencySet. Returns None if the dispatch requires Metal 3
    setBytes or Metal 4 APIs are unavailable, allowing fallback to the Metal 3 encoder."""
    Metal, dev = st["Metal"], st["dev"]
    ex = d.extra or {}
    if d.bytes_args or ex.get("icb_fixups") or ex.get("pso_fixups") or ex.get("icb_resources"):
        return None
    q = _mtl4_queue(st)
    if q is None or not (hasattr(Metal, "MTL4CommitOptions") and hasattr(q, "commit_count_options_")):
        return None
    terr, texs, smps = _build_textures_and_samplers(Metal, dev, d, mtlbufs)
    if terr:
        return GpuResult(status="error", error=terr)
    with _STATE_LOCK:
        linked_map = st["linked"].get(id(pso), {})
    ferr, vfts = _build_tables(Metal, pso, linked_map, d)
    if ferr:
        return GpuResult(status="error", error=ferr)
    accels: list[tuple[int, object]] = []
    child_blases: list[object] = []
    rt_keep: list[object] = []
    if ex.get("acceleration_structures"):
        from airlean.gpu import raytrace
        rerr, accels, child_blases, rt_keep = raytrace.build_metal_accel_structures(Metal, dev, _queue(st), d)
        if rerr:
            return GpuResult(status="error", error=rerr)
    buf_indices = [b.index for bs in groups.values() for b in bs if b.index >= 0]
    buf_indices.extend(idx for idx, _ in vfts)
    buf_indices.extend(idx for idx, _ in accels)
    max_buf_idx = max(buf_indices, default=-1)
    max_tex_idx = max((idx for idx, _ in texs), default=-1)
    max_smp_idx = max((idx for idx, _ in smps), default=-1)
    # Metal 4 MTL4ArgumentTableDescriptor hardware slot limits: 31 buffers, 128 textures, 16 samplers.
    if max_buf_idx >= 31 or max_tex_idx >= 128 or max_smp_idx >= 16:
        return None
    has_strides = any((b.extra or {}).get("attribute_stride") is not None
                      for bs in groups.values() for b in bs if b.index >= 0)
    atd = Metal.MTL4ArgumentTableDescriptor.new()
    atd.setMaxBufferBindCount_(max(1, max_buf_idx + 1))
    if texs:
        atd.setMaxTextureBindCount_(max_tex_idx + 1)
    if smps:
        atd.setMaxSamplerStateBindCount_(max_smp_idx + 1)
    if has_strides and hasattr(atd, "setSupportAttributeStrides_"):
        atd.setSupportAttributeStrides_(True)
    at, err = dev.newArgumentTableWithDescriptor_error_(atd, None)
    if at is None:
        return GpuResult(status="error", error=f"MTL4ArgumentTable creation failed: {err}")
    rs, err = dev.newResidencySetWithDescriptor_error_(Metal.MTLResidencySetDescriptor.new(), None)
    if rs is None:
        return GpuResult(status="error", error=f"MTLResidencySet creation failed: {err}")
    for _key, (buf, _mv) in mtlbufs.items():
        rs.addAllocation_(buf)
    for _idx, tex in texs:
        rs.addAllocation_(tex)
    for _idx, vft in vfts:
        rs.addAllocation_(vft)
    for _idx, accel in accels:
        rs.addAllocation_(accel)
    for blas in child_blases:
        rs.addAllocation_(blas)
    rs.commit()
    alloc = dev.newCommandAllocator()
    cb = dev.newCommandBuffer()
    cb.beginCommandBufferWithAllocator_(alloc)
    cb.useResidencySet_(rs)
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(pso)
    enc.setArgumentTable_(at)
    for key, bs in groups.items():
        base_addr = int(mtlbufs[key][0].gpuAddress())
        for b in bs:
            if b.index < 0:
                continue
            stride = (b.extra or {}).get("attribute_stride")
            if stride is not None and hasattr(at, "setAddress_attributeStride_atIndex_"):
                at.setAddress_attributeStride_atIndex_(base_addr + int(b.offset), int(stride), int(b.index))
            else:
                at.setAddress_atIndex_(base_addr + int(b.offset), int(b.index))
    for idx, tex in texs:
        at.setTexture_atIndex_(tex.gpuResourceID(), idx)
    for idx, smp in smps:
        at.setSamplerState_atIndex_(smp.gpuResourceID(), idx)
    for idx, vft in vfts:
        at.setResource_atBufferIndex_(vft.gpuResourceID(), idx)
    for idx, accel in accels:
        at.setResource_atBufferIndex_(accel.gpuResourceID(), idx)
    for idx, ln in (d.threadgroup_memory or {}).items():
        enc.setThreadgroupMemoryLength_atIndex_(int(ln), int(idx))
    g = Metal.MTLSizeMake(*[int(x) for x in d.grid])
    t = Metal.MTLSizeMake(*[int(x) for x in d.threads_per_threadgroup])
    if d.dispatch_kind == "threads":
        enc.dispatchThreads_threadsPerThreadgroup_(g, t)
    elif d.dispatch_kind == "threadgroups":
        enc.dispatchThreadgroups_threadsPerThreadgroup_(g, t)
    else:
        enc.endEncoding()
        cb.endCommandBuffer()
        return GpuResult(status="error", error=f"unsupported dispatch_kind {d.dispatch_kind!r}")
    enc.endEncoding()
    cb.endCommandBuffer()
    ev = dev.newSharedEvent()
    opts = Metal.MTL4CommitOptions.new()
    fb_done = threading.Event()
    fb_err: list = []
    inflight_key = object()
    inflight_keep = (
        tuple(buf for buf, _mv in mtlbufs.values()),
        texs, smps, vfts, accels, child_blases, rt_keep, rs, at, alloc, cb, ev, pso,
    )

    def _on_feedback(fb):
        fb_err.append(fb.error())
        with _STATE_LOCK:
            fb_done.set()
            inflight = st.get("mtl4_inflight")
            if isinstance(inflight, dict):
                inflight.pop(inflight_key, None)

    opts.addFeedbackHandler_(_on_feedback)
    q.commit_count_options_([cb], 1, opts)
    q.signalEvent_value_(ev, 1)
    ms = max(1, int(float(timeout_s) * 1000))
    if not ev.waitUntilSignaledValue_timeoutMS_(1, ms):
        with _STATE_LOCK:
            if not fb_done.is_set():
                st.setdefault("mtl4_inflight", {})[inflight_key] = inflight_keep
        _reset_mtl4_queue(st)
        return GpuResult(status="timeout", error=f"Metal 4 command buffer not complete after {timeout_s}s",
                         gpu_time_s=None)
    if not fb_done.wait(min(1.0, max(0.05, float(timeout_s)))):
        with _STATE_LOCK:
            if not fb_done.is_set():
                st.setdefault("mtl4_inflight", {})[inflight_key] = inflight_keep
        return GpuResult(status="error", error="Metal 4 commit feedback did not report command buffer status",
                         gpu_time_s=None)
    # Keep non-buffer GPU objects alive through completion.
    del inflight_keep
    msgs: list[str] = []
    if hasattr(cb, "logs"):
        try:
            logs = cb.logs()
            if logs is not None:
                msgs = [str(lg) for lg in logs]
        except Exception:  # noqa: BLE001 - best-effort log extraction on Metal 4
            msgs = []
    err = fb_err[0] if fb_err else None
    errtxt = str(err.localizedDescription()) if err is not None else ""
    if msgs:
        return GpuResult(status="validation", error=errtxt, validation_messages=msgs, gpu_time_s=None)
    if err is not None:
        low = errtxt.lower()
        if "timeout" in low or "timed out" in low:
            _reset_mtl4_queue(st)
            return GpuResult(status="timeout", error=errtxt, gpu_time_s=None)
        if _is_validation_error(low):
            return GpuResult(status="validation", error=errtxt, gpu_time_s=None)
        return GpuResult(status="error", error=errtxt, gpu_time_s=None)
    return GpuResult(status="ok", gpu_time_s=None)


def _is_validation_error(low: str) -> bool:
    """True only for Metal shader-validation error text, never generic 'invalid argument' errors."""
    return (
        "validation" in low
        or "invalid load" in low
        or "invalid store" in low
        or "invalid atomic" in low
    )


def _wait_completed(cb, Metal, timeout_s: float) -> bool:
    """Commit `cb` and wait for completion via `addCompletedHandler_` + Event (no busy polling)."""
    if hasattr(cb, "addCompletedHandler_"):
        done = threading.Event()
        cb.addCompletedHandler_(lambda _cb: done.set())
        cb.commit()
        return done.wait(max(0.0, float(timeout_s)))
    cb.commit()
    t0 = time.monotonic()
    while cb.status() < Metal.MTLCommandBufferStatusCompleted:
        if time.monotonic() - t0 > timeout_s:
            return False
        time.sleep(0.0002)
    return True


def _normalize_outputs(outputs) -> set[int] | None:
    """None = read back all bindings; set[int] = read back only these binding indices."""
    if isinstance(outputs, bool):
        return None if outputs else set()
    return {int(i) for i in outputs}


def _execute(d: Dispatch, kind: str, payload: str, inputs: dict, timeout_s: float,
             outputs: bool | set[int] | list[int] | tuple[int, ...] = True) -> GpuResult:
    st = _metal()
    from airlean.gpu.render_replay import execute_render, is_render_dispatch
    if is_render_dispatch(d):
        with _EXEC_LOCK, _autorelease_pool():
            return execute_render(st, d, inputs, timeout_s)
    with _autorelease_pool():
        try:
            lib = _library(st, kind, payload, d.compile_options or {})
            pso = _pipeline(st, lib, d)
        except Exception as e:  # compile / link errors
            return GpuResult(status="error", error=str(e))
        # Materialize lazy blob snapshots in parallel before taking _EXEC_LOCK so zlib
        # decompression overlaps across concurrent waves while GPU buffer lifetimes stay isolated
        # (preventing an OOB kernel in one wave from reading/writing another wave's live buffers).
        groups: dict = {}
        for b in list(d.buffers) + list(getattr(d, "resources", []) or []):
            key = b.buffer_id or f"__idx{b.index}"
            groups.setdefault(key, []).append(b)
        preloaded: dict[int, tuple] = {}
        for bs in groups.values():
            for b in bs:
                pre = None
                if inputs:
                    pre = inputs.get(("before", b.index)) if b.index >= 0 else None
                    if pre is None and b.buffer_id:
                        pre = inputs.get(("before", b.buffer_id))
                if pre is None and b.data_valid:
                    pre = getattr(b, "data_before", None)
                src = None
                if inputs:
                    src = inputs.get(b.index) if b.index >= 0 else None
                    if src is None and b.buffer_id:
                        src = inputs.get(b.buffer_id)
                preloaded[id(b)] = (pre, b.data, src)
    with _EXEC_LOCK, _autorelease_pool():
        return _execute_in_pool(st, d, pso, groups, preloaded, timeout_s, _normalize_outputs(outputs))


def _make_live_icb(Metal, dev, desc_dict: dict):
    """Allocate a live MTLIndirectCommandBuffer matching a recorded descriptor dict."""
    from airlean.record.reader import validate_icb_descriptor
    desc, why = validate_icb_descriptor(desc_dict)
    if desc is None:
        return None, why
    icbd = Metal.MTLIndirectCommandBufferDescriptor.new()
    icbd.setCommandTypes_(int(desc.command_types))
    icbd.setInheritBuffers_(bool(desc.inherit_buffers))
    icbd.setInheritPipelineState_(bool(desc.inherit_pipeline_state))
    icbd.setMaxKernelBufferBindCount_(int(desc.max_kernel_buffer_bind_count))
    if desc.max_kernel_tgmem_bind_count and hasattr(icbd, "setMaxKernelThreadgroupMemoryBindCount_"):
        icbd.setMaxKernelThreadgroupMemoryBindCount_(int(desc.max_kernel_tgmem_bind_count))
    if desc.support_ray_tracing and hasattr(icbd, "setSupportRayTracing_"):
        icbd.setSupportRayTracing_(True)
    icb = dev.newIndirectCommandBufferWithDescriptor_maxCommandCount_options_(
        icbd, int(desc.max_count), Metal.MTLResourceStorageModeShared,
    )
    if icb is None:
        return None, f"cannot allocate MTLIndirectCommandBuffer (max_count={desc.max_count})"
    return icb, ""


def _pipeline_from_spec(st, spec: dict, *, support_icb: bool = True):
    """Rebuild an MTLComputePipelineState from a recorded `icb_pipelines` provenance spec."""
    if not isinstance(spec, dict) or not spec.get("kernel"):
        return None, "missing target pipeline spec"
    note = str(spec.get("note") or "")
    if "(unsupported)" in note:
        return None, f"unsupported target pipeline {spec.get('kernel')!r}: {note}"
    popts = dict(spec.get("pipeline_options") or {})
    if support_icb:
        popts["supportIndirectCommandBuffers"] = True
    extra = {k: v for k, v in spec.items()
             if k not in ("kernel", "library_kind", "library_path", "source",
                          "compile_options", "function_constants")}
    extra["pipeline_options"] = popts
    sd = Dispatch(
        kernel=str(spec["kernel"]),
        library_kind=str(spec.get("library_kind") or "unknown"),
        library_path=spec.get("library_path"),
        source=spec.get("source"),
        compile_options=dict(spec.get("compile_options") or {}),
        function_constants=dict(spec.get("function_constants") or {}),
        extra=extra,
    )
    try:
        kind, payload = resolve_code(sd, None)
        lib = _library(st, kind, payload, sd.compile_options or {})
        pso = _pipeline(st, lib, sd)
    except Exception as e:  # noqa: BLE001
        return None, f"target pipeline {sd.kernel!r} build failed: {e}"
    return pso, ""


def _patch_u64_slot(f: dict, val: int, bytes_args: dict, mtlbufs: dict,
                    key_of: dict, off_of: dict, what: str) -> str | None:
    raw = struct.pack("<Q", int(val))
    o = int(f["offset"])
    where = f.get("in")
    if where == "bytes":
        bidx = int(f["index"])
        ba = bytes_args.get(bidx)
        if ba is None or o < 0 or o + 8 > len(ba):
            return f"{what} bytes({bidx})+{o} out of range"
        ba[o:o + 8] = raw
    elif where == "resource":
        holder = mtlbufs.get(f["buffer"])
        if holder is None:
            return f"{what} holder {f['buffer']} not recorded"
        if o < 0 or o + 8 > len(holder[1]):
            return f"{what} resource+{o} out of range"
        holder[1][o:o + 8] = raw
    else:
        bidx = int(f["index"])
        if bidx not in key_of or key_of[bidx] not in mtlbufs:
            return f"{what} buffer({bidx}) not bound"
        mv = mtlbufs[key_of[bidx]][1]
        base = off_of[bidx] + o
        if o < 0 or base < 0 or base + 8 > len(mv):
            return f"{what} buffer({bidx})+{o} out of range"
        mv[base:base + 8] = raw
    return None


def _patch_icb_pso_fixups(st, d: Dispatch, mtlbufs: dict, bytes_args: dict,
                          live_icbs: dict, live_psos: dict, *, prefix: str = "_") -> tuple[str | None, list]:
    """Ensure live ICBs & target PSOs exist for `d` and patch `icb_fixups` / `pso_fixups`.
    Returns `(error_or_None, [(live_icb, usage), ...])`."""
    ex = d.extra or {}
    icb_fix = ex.get("icb_fixups") or ()
    pso_fix = ex.get("pso_fixups") or ()
    icb_res = ex.get("icb_resources") or ()
    if not icb_fix and not pso_fix and not icb_res:
        return None, []
    Metal, dev = st["Metal"], st["dev"]
    rw = Metal.MTLResourceUsageRead | Metal.MTLResourceUsageWrite
    icb_pipes = ex.get("icb_pipelines") or {}
    key_of = {b.index: (b.buffer_id or f"{prefix}_idx{b.index}") for b in d.buffers}
    off_of = {b.index: b.offset for b in d.buffers}
    usages: dict[str, int] = {}
    for ent in icb_res:
        if not isinstance(ent, dict) or not ent.get("icb"):
            continue
        iid = str(ent["icb"])
        usages[iid] = usages.get(iid, 0) | int(ent.get("usage") or rw)
        if iid not in live_icbs:
            icb, why = _make_live_icb(Metal, dev, ent.get("descriptor"))
            if icb is None:
                return f"ICB {iid}: {why}", []
            live_icbs[iid] = icb
    for f in icb_fix:
        if not isinstance(f, dict) or not f.get("icb"):
            return f"malformed icb_fixup {f!r}", []
        iid = str(f["icb"])
        usages.setdefault(iid, rw)
        if iid not in live_icbs:
            icb, why = _make_live_icb(Metal, dev, f.get("descriptor"))
            if icb is None:
                return f"ICB {iid}: {why}", []
            live_icbs[iid] = icb
        rid = int(live_icbs[iid].gpuResourceID()._impl)
        err = _patch_u64_slot(f, rid, bytes_args, mtlbufs, key_of, off_of, "icb fixup")
        if err:
            return err, []
    for f in pso_fix:
        if not isinstance(f, dict) or not f.get("pso"):
            return f"malformed pso_fixup {f!r}", []
        pid = str(f["pso"])
        if pid not in live_psos:
            spec = icb_pipes.get(pid)
            pso, why = _pipeline_from_spec(st, spec, support_icb=True)
            if pso is None:
                return f"PSO {pid}: {why}", []
            live_psos[pid] = pso
        rid = int(live_psos[pid].gpuResourceID()._impl)
        err = _patch_u64_slot(f, rid, bytes_args, mtlbufs, key_of, off_of, "pso fixup")
        if err:
            return err, []
    used_icbs = [(live_icbs[iid], u or rw) for iid, u in usages.items() if iid in live_icbs]
    return None, used_icbs


def _execute_in_pool(st, d: Dispatch, pso, groups: dict, preloaded: dict, timeout_s: float,
                     want_out: set[int] | None = None) -> GpuResult:
    Metal, dev = st["Metal"], st["dev"]
    pool = st.setdefault("bufpool", _BufferPool())
    pstats = pipeline_stats_of(pso) or None

    # ---- buffers: one MTLBuffer per buffer_id (aliasing preserved)
    mtlbufs = {}
    allocated: list[tuple[int, object, object]] = []
    completed = False
    try:
        for key, bs in groups.items():
            size = max(max(b.offset + b.length, b.alloc_length or 0) for b in bs)
            size = max(size, 16)
            buf, _from_pool = pool.acquire(dev, Metal, size)
            if buf is None:
                return GpuResult(status="error", error=f"cannot allocate {size} bytes")
            mv = buf.contents().as_buffer(size)
            allocated.append((size, buf, mv))
            # bytes before each binding offset (read by negative-stride kernels) first, so that
            # visible bytes and chained inputs of any binding of this buffer take precedence
            for b in bs:
                pre = preloaded[id(b)][0]
                if pre:
                    raw_pre = pre.get() if isinstance(pre, LazyBytes) else pre
                    n = min(len(raw_pre), b.offset, size)
                    mv[0:n] = bytes(raw_pre[:n])
            # recorded snapshots first, then the caller's inputs on top: when one MTLBuffer is
            # bound at several indices, an override given for one binding must not be undone by
            # another binding's recorded snapshot
            for b in bs:
                bdata = preloaded[id(b)][1]
                if bdata:
                    n = min(len(bdata), size - b.offset)
                    mv[b.offset:b.offset + n] = memoryview(bdata)[:n]
            for b in bs:
                src = preloaded[id(b)][2]
                if src:
                    raw_src = src.get() if isinstance(src, LazyBytes) else src
                    n = min(len(raw_src), size - b.offset)
                    mv[b.offset:b.offset + n] = memoryview(raw_src)[:n]
            mtlbufs[key] = (buf, mv)

        # ---- GPU pointers passed by value: rewrite them to the replay buffers' addresses
        bytes_args = {ba.index: bytearray(ba.data) for ba in d.bytes_args}
        bytes_strides = {ba.index: ba.attribute_stride for ba in d.bytes_args if ba.attribute_stride is not None}
        fixups = list(getattr(d, "pointer_fixups", []) or [])
        if fixups:
            key_of = {b.index: (b.buffer_id or f"__idx{b.index}") for b in d.buffers}
            off_of = {b.index: b.offset for b in d.buffers}
            for f in fixups:
                tgt = mtlbufs.get(f["target"])
                if tgt is None:
                    return GpuResult(status="error", error=f"pointer fixup target {f['target']} not recorded")
                toff = int(f["target_offset"])
                if toff < 0 or toff > len(tgt[1]):
                    return GpuResult(status="error", error=f"pointer fixup target_offset {toff} out of range")
                addr = struct.pack("<Q", int(tgt[0].gpuAddress()) + toff)
                o = int(f["offset"])
                if f["in"] == "bytes":
                    bidx = int(f["index"])
                    ba = bytes_args.get(bidx)
                    if ba is None or o < 0 or o + 8 > len(ba):
                        return GpuResult(status="error", error=f"pointer fixup bytes({bidx})+{o} out of range")
                    ba[o:o + 8] = addr
                elif f["in"] == "resource":
                    holder = mtlbufs.get(f["buffer"])
                    if holder is None:
                        return GpuResult(status="error", error=f"pointer fixup holder {f['buffer']} not recorded")
                    if o < 0 or o + 8 > len(holder[1]):
                        return GpuResult(status="error", error=f"pointer fixup resource+{o} out of range")
                    holder[1][o:o + 8] = addr
                else:
                    bidx = int(f["index"])
                    if bidx not in key_of:
                        return GpuResult(status="error", error=f"pointer fixup buffer({bidx}) not bound")
                    mv = mtlbufs[key_of[bidx]][1]
                    base = off_of[bidx] + o
                    if o < 0 or base < 0 or base + 8 > len(mv):
                        return GpuResult(status="error", error=f"pointer fixup buffer({bidx})+{o} out of range")
                    mv[base:base + 8] = addr

        # ---- ICB / target PSO gpuResourceID fixups (GPU-written ICB producer dispatches)
        live_icbs: dict = {}
        live_psos: dict = {}
        icb_err, used_icbs = _patch_icb_pso_fixups(st, d, mtlbufs, bytes_args, live_icbs, live_psos)
        if icb_err:
            completed = True
            return GpuResult(status="error", error=icb_err)

        # Native Metal 4 replay via MTL4ArgumentTable when the dispatch came from Metal 4.
        use_mtl4 = "mtl4" in (d.origin or "").split()
        if use_mtl4:
            m4_res = _execute_mtl4(st, pso, d, groups, mtlbufs, timeout_s)
            if m4_res is not None:
                if m4_res.status not in ("ok", "validation"):
                    if m4_res.status == "error":
                        completed = True
                    return m4_res
                completed = True
                bout: dict[int, bytes] = {}
                bbef: dict[int, bytes] = {}
                if want_out is None or want_out:
                    for b in d.buffers:
                        if b.index < 0:
                            continue
                        if want_out is not None and b.index not in want_out:
                            continue
                        key = b.buffer_id or f"__idx{b.index}"
                        mv = mtlbufs[key][1]
                        bout[b.index] = bytes(mv[b.offset:b.offset + b.length])
                        if b.offset > 0:
                            bbef[b.index] = bytes(mv[0:b.offset])
                return GpuResult(
                    status=m4_res.status,
                    error=m4_res.error,
                    validation_messages=m4_res.validation_messages,
                    buffers_out=bout,
                    buffers_before=bbef,
                    gpu_time_s=m4_res.gpu_time_s,
                    pipeline_stats=pstats,
                )

        desc = Metal.MTLCommandBufferDescriptor.new()
        desc.setErrorOptions_(Metal.MTLCommandBufferErrorOptionEncoderExecutionStatus)
        cb = _queue(st).commandBufferWithDescriptor_(desc)
        enc = cb.computeCommandEncoder()
        enc.setComputePipelineState_(pso)
        for key, bs in groups.items():
            for b in bs:
                if b.index >= 0:
                    stride = (b.extra or {}).get("attribute_stride")
                    if stride is not None and hasattr(enc, "setBuffer_offset_attributeStride_atIndex_"):
                        enc.setBuffer_offset_attributeStride_atIndex_(mtlbufs[key][0], b.offset, int(stride), b.index)
                    else:
                        enc.setBuffer_offset_atIndex_(mtlbufs[key][0], b.offset, b.index)
        for idx, data in bytes_args.items():
            stride = bytes_strides.get(idx)
            if stride is not None and hasattr(enc, "setBytes_length_attributeStride_atIndex_"):
                enc.setBytes_length_attributeStride_atIndex_(bytes(data), len(data), int(stride), idx)
            else:
                enc.setBytes_length_atIndex_(bytes(data), len(data), idx)
        bound_keys = {b.buffer_id or f"__idx{b.index}" for b in d.buffers}
        for key, (buf, _mv) in mtlbufs.items():
            if key not in bound_keys:   # reachable only through pointers
                enc.useResource_usage_(buf, Metal.MTLResourceUsageRead | Metal.MTLResourceUsageWrite)
        for live_icb, usage in used_icbs:
            enc.useResource_usage_(live_icb, int(usage))
        for idx, ln in (d.threadgroup_memory or {}).items():
            enc.setThreadgroupMemoryLength_atIndex_(int(ln), int(idx))
        with _STATE_LOCK:
            linked_map = st["linked"].get(id(pso), {})
        terr = _bind_textures(Metal, dev, enc, d, mtlbufs) or \
            _bind_tables(Metal, enc, pso, linked_map, d)
        rt_keep: list = []
        if not terr and (d.extra or {}).get("acceleration_structures"):
            from airlean.gpu import raytrace
            terr, rt_keep = raytrace.bind_metal_accel_structures(Metal, dev, _queue(st), enc, d)
        if terr:
            enc.endEncoding()
            completed = True
            return GpuResult(status="error", error=terr)
        g = Metal.MTLSizeMake(*[int(x) for x in d.grid])
        t = Metal.MTLSizeMake(*[int(x) for x in d.threads_per_threadgroup])
        if d.dispatch_kind == "threads":
            enc.dispatchThreads_threadsPerThreadgroup_(g, t)
        elif d.dispatch_kind == "threadgroups":
            enc.dispatchThreadgroups_threadsPerThreadgroup_(g, t)
        else:
            enc.endEncoding()
            completed = True
            return GpuResult(status="error", error=f"unsupported dispatch_kind {d.dispatch_kind!r}")
        enc.endEncoding()
        if not _wait_completed(cb, Metal, timeout_s):
            _reset_queue(st)
            return GpuResult(status="timeout", error=f"command buffer not complete after {timeout_s}s")
        completed = True

        msgs = []
        logs = cb.logs()
        if logs is not None:
            for lg in logs:
                msgs.append(str(lg))
        err = cb.error()
        errtxt = ""
        if err is not None:
            errtxt = str(err.localizedDescription())
            ui = err.userInfo() or {}
            for info in ui.get(Metal.MTLCommandBufferEncoderInfoErrorKey, None) or []:
                errtxt += f" [encoder {info.label()} state={info.errorState()}]"
        out = {}
        out_before = {}
        if want_out is None or want_out:
            for key, bs in groups.items():
                mv = mtlbufs[key][1]
                for b in bs:
                    if b.index >= 0 and (want_out is None or b.index in want_out):
                        out[b.index] = bytes(mv[b.offset:b.offset + b.length])
                        if b.offset > 0:
                            out_before[b.index] = bytes(mv[0:b.offset])
        gpu_t = max(0.0, float(cb.GPUEndTime() - cb.GPUStartTime()))
        if msgs:
            status = "validation"
        elif cb.status() == Metal.MTLCommandBufferStatusError or err is not None:
            status = "error"
            low = errtxt.lower()
            if "timeout" in low or "timed out" in low:
                status = "timeout"
                _reset_queue(st)
            elif _is_validation_error(low):
                status = "validation"
        else:
            status = "ok"
        return GpuResult(buffers_out=out, buffers_before=out_before, status=status, error=errtxt,
                         validation_messages=msgs, gpu_time_s=gpu_t, pipeline_stats=pstats)
    finally:
        # Release in reverse acquisition order onto the LIFO pool so consecutive replays of the
        # same dispatch re-acquire identical MTLBuffers in identical order.
        if completed:
            for size, buf, mv in reversed(allocated):
                pool.release(size, buf, mv)


def _execute_icb_chain(st, producers: list[tuple[Dispatch, str, str, dict]], consumer: Dispatch,
                       consumer_inputs: dict, preserve_producer_bufs: set[str],
                       timeout_s: float, want_out: set[int] | None = None) -> GpuResult:
    """Replay one or more producer compute dispatches into a live MTLIndirectCommandBuffer,
    refresh consumer buffer bytes, and run `executeCommandsInBuffer` under Metal."""
    from airlean.record.reader import parse_icb_exec
    Metal, dev = st["Metal"], st["dev"]
    rw = Metal.MTLResourceUsageRead | Metal.MTLResourceUsageWrite
    spec, why = parse_icb_exec(consumer)
    if spec is None:
        return GpuResult(status="error", error=f"icb_exec: {why}")
    if not producers:
        return GpuResult(status="error", error="icb_exec has no producer dispatches")

    # Pre-compile all producer pipelines and optional inherited consumer pipeline before _EXEC_LOCK.
    prod_psos = []
    for prod_d, pkind, ppayload, _pinputs in producers:
        try:
            plib = _library(st, pkind, ppayload, prod_d.compile_options or {})
            prod_psos.append(_pipeline(st, plib, prod_d))
        except Exception as e:  # noqa: BLE001
            return GpuResult(status="error", error=f"producer {prod_d.kernel!r}: {e}")

    inherited_pso = None
    if spec.descriptor.inherit_pipeline_state:
        try:
            ckind, cpayload = resolve_code(consumer, None)
            clib = _library(st, ckind, cpayload, consumer.compile_options or {})
            c_popts = dict((consumer.extra or {}).get("pipeline_options") or {})
            c_popts["supportIndirectCommandBuffers"] = True
            c_copy = copy.copy(consumer)
            c_copy.extra = dict(consumer.extra or {}, pipeline_options=c_popts)
            inherited_pso = _pipeline(st, clib, c_copy)
        except Exception as e:  # noqa: BLE001
            return GpuResult(status="error", error=f"inherited ICB pipeline {consumer.kernel!r}: {e}")

    def _preload_step(d: Dispatch, inputs: dict) -> dict[int, tuple]:
        out_p: dict[int, tuple] = {}
        for b in list(d.buffers) + list(getattr(d, "resources", []) or []):
            pre = None
            if inputs:
                pre = inputs.get(("before", b.index)) if b.index >= 0 else None
                if pre is None and b.buffer_id:
                    pre = inputs.get(("before", b.buffer_id))
            if pre is None and b.data_valid:
                pre = getattr(b, "data_before", None)
            src = None
            if inputs:
                src = inputs.get(b.index) if b.index >= 0 else None
                if src is None and b.buffer_id:
                    src = inputs.get(b.buffer_id)
            out_p[id(b)] = (pre, b.data, src)
        return out_p

    prod_preloaded = [_preload_step(pd, pin) for pd, _, _, pin in producers]
    cons_preloaded = _preload_step(consumer, consumer_inputs)

    with _EXEC_LOCK, _autorelease_pool():
        pool = st.setdefault("bufpool", _BufferPool())
        # Compute unified buffer sizes across all producers + consumer so shared buffer_ids
        # receive identical MTLBuffers (preserving GPU addresses encoded into the ICB).
        buf_sizes: dict[str, int] = {}
        for si, (pd, _, _, _) in enumerate(producers):
            for b in list(pd.buffers) + list(getattr(pd, "resources", []) or []):
                k = b.buffer_id or f"__p{si}_idx{b.index}"
                buf_sizes[k] = max(buf_sizes.get(k, 0), b.offset + b.length, b.alloc_length or 0)
        for b in list(consumer.buffers) + list(getattr(consumer, "resources", []) or []):
            k = b.buffer_id or f"__c_idx{b.index}"
            buf_sizes[k] = max(buf_sizes.get(k, 0), b.offset + b.length, b.alloc_length or 0)

        mtlbufs: dict[str, tuple] = {}
        allocated: list[tuple[int, object, object]] = []
        completed = False
        try:
            for key, raw_sz in buf_sizes.items():
                size = max(raw_sz, 16)
                buf, _from_pool = pool.acquire(dev, Metal, size)
                if buf is None:
                    return GpuResult(status="error", error=f"cannot allocate {size} bytes")
                mv = buf.contents().as_buffer(size)
                allocated.append((size, buf, mv))
                mtlbufs[key] = (buf, mv)

            # Allocate target ICB from recorded descriptor and explicitly reset it.
            target_icb, iwhy = _make_live_icb(Metal, dev, (consumer.extra or {}).get("icb_exec", {}).get("descriptor"))
            if target_icb is None:
                completed = True
                return GpuResult(status="error", error=f"ICB {spec.icb_id}: {iwhy}")
            live_icbs: dict = {spec.icb_id: target_icb}
            live_psos: dict = {}

            # Reset target ICB to an empty state before producers populate it.
            cb_rst = _queue(st).commandBuffer()
            benc = cb_rst.blitCommandEncoder()
            benc.resetCommandsInBuffer_withRange_(target_icb, (0, int(spec.descriptor.max_count)))
            benc.endEncoding()
            if not _wait_completed(cb_rst, Metal, timeout_s):
                _reset_queue(st)
                return GpuResult(status="timeout", error=f"ICB reset command buffer timed out after {timeout_s}s")

            def _load_bindings(d: Dispatch, preloaded: dict, prefix: str,
                               skip_keys: set[str] | None = None) -> None:
                groups_s: dict[str, list] = {}
                for b in list(d.buffers) + list(getattr(d, "resources", []) or []):
                    k = b.buffer_id or f"{prefix}_idx{b.index}"
                    groups_s.setdefault(k, []).append(b)
                for key, bs in groups_s.items():
                    if skip_keys and key in skip_keys:
                        continue
                    _buf, mv = mtlbufs[key]
                    size = len(mv)
                    for b in bs:
                        pre = preloaded[id(b)][0]
                        if pre:
                            raw_pre = pre.get() if isinstance(pre, LazyBytes) else pre
                            n = min(len(raw_pre), b.offset, size)
                            mv[0:n] = bytes(raw_pre[:n])
                    for b in bs:
                        bdata = preloaded[id(b)][1]
                        if bdata:
                            n = min(len(bdata), size - b.offset)
                            mv[b.offset:b.offset + n] = memoryview(bdata)[:n]
                    for b in bs:
                        src = preloaded[id(b)][2]
                        if src:
                            raw_src = src.get() if isinstance(src, LazyBytes) else src
                            n = min(len(raw_src), size - b.offset)
                            mv[b.offset:b.offset + n] = memoryview(raw_src)[:n]

            def _apply_ptr_fixups(d: Dispatch, bytes_args: dict, prefix: str) -> str | None:
                fixups = list(getattr(d, "pointer_fixups", []) or [])
                if not fixups:
                    return None
                key_of = {b.index: (b.buffer_id or f"{prefix}_idx{b.index}") for b in d.buffers}
                off_of = {b.index: b.offset for b in d.buffers}
                for f in fixups:
                    tgt = mtlbufs.get(f["target"])
                    if tgt is None:
                        return f"pointer fixup target {f['target']} not recorded"
                    toff = int(f["target_offset"])
                    if toff < 0 or toff > len(tgt[1]):
                        return f"pointer fixup target_offset {toff} out of range"
                    err = _patch_u64_slot(f, int(tgt[0].gpuAddress()) + toff,
                                          bytes_args, mtlbufs, key_of, off_of, "pointer fixup")
                    if err:
                        return err
                return None

            # Step 1: replay each producer dispatch in order into live_icbs.
            for si, ((pd, _, _, _), ppso, ppre) in enumerate(zip(producers, prod_psos, prod_preloaded)):
                prefix = f"__p{si}"
                _load_bindings(pd, ppre, prefix)
                bytes_args = {ba.index: bytearray(ba.data) for ba in pd.bytes_args}
                bytes_strides = {ba.index: ba.attribute_stride for ba in pd.bytes_args
                                 if ba.attribute_stride is not None}
                perr = _apply_ptr_fixups(pd, bytes_args, prefix)
                if perr:
                    completed = True
                    return GpuResult(status="error", error=f"producer {pd.kernel!r}: {perr}")
                ierr, used_icbs = _patch_icb_pso_fixups(st, pd, mtlbufs, bytes_args, live_icbs, live_psos,
                                                        prefix=prefix)
                if ierr:
                    completed = True
                    return GpuResult(status="error", error=f"producer {pd.kernel!r}: {ierr}")

                cb_desc = Metal.MTLCommandBufferDescriptor.new()
                cb_desc.setErrorOptions_(Metal.MTLCommandBufferErrorOptionEncoderExecutionStatus)
                cb_p = _queue(st).commandBufferWithDescriptor_(cb_desc)
                enc_p = cb_p.computeCommandEncoder()
                enc_p.setComputePipelineState_(ppso)
                p_bound: set[str] = set()
                for b in pd.buffers:
                    if b.index < 0:
                        continue
                    k = b.buffer_id or f"{prefix}_idx{b.index}"
                    p_bound.add(k)
                    stride = (b.extra or {}).get("attribute_stride")
                    if stride is not None and hasattr(enc_p, "setBuffer_offset_attributeStride_atIndex_"):
                        enc_p.setBuffer_offset_attributeStride_atIndex_(mtlbufs[k][0], b.offset, int(stride), b.index)
                    else:
                        enc_p.setBuffer_offset_atIndex_(mtlbufs[k][0], b.offset, b.index)
                for idx, data in bytes_args.items():
                    stride = bytes_strides.get(idx)
                    if stride is not None and hasattr(enc_p, "setBytes_length_attributeStride_atIndex_"):
                        enc_p.setBytes_length_attributeStride_atIndex_(bytes(data), len(data), int(stride), idx)
                    else:
                        enc_p.setBytes_length_atIndex_(bytes(data), len(data), idx)
                for r in getattr(pd, "resources", []) or ():
                    rk = r.buffer_id or f"{prefix}_idx{r.index}"
                    if rk not in p_bound and rk in mtlbufs:
                        enc_p.useResource_usage_(mtlbufs[rk][0], rw)
                for live_icb, usage in used_icbs:
                    enc_p.useResource_usage_(live_icb, int(usage))
                for idx, ln in (pd.threadgroup_memory or {}).items():
                    enc_p.setThreadgroupMemoryLength_atIndex_(int(ln), int(idx))
                with _STATE_LOCK:
                    linked_map = st["linked"].get(id(ppso), {})
                terr = _bind_textures(Metal, dev, enc_p, pd, mtlbufs) or \
                    _bind_tables(Metal, enc_p, ppso, linked_map, pd)
                if terr:
                    enc_p.endEncoding()
                    completed = True
                    return GpuResult(status="error", error=f"producer {pd.kernel!r}: {terr}")
                g = Metal.MTLSizeMake(*[int(x) for x in pd.grid])
                t = Metal.MTLSizeMake(*[int(x) for x in pd.threads_per_threadgroup])
                if pd.dispatch_kind == "threads":
                    enc_p.dispatchThreads_threadsPerThreadgroup_(g, t)
                elif pd.dispatch_kind == "threadgroups":
                    enc_p.dispatchThreadgroups_threadsPerThreadgroup_(g, t)
                else:
                    enc_p.endEncoding()
                    completed = True
                    return GpuResult(status="error", error=f"producer {pd.kernel!r}: unsupported kind {pd.dispatch_kind!r}")
                enc_p.endEncoding()
                if not _wait_completed(cb_p, Metal, timeout_s):
                    _reset_queue(st)
                    return GpuResult(status="timeout", error=f"producer {pd.kernel!r} timed out after {timeout_s}s")
                p_logs = [str(lg) for lg in (cb_p.logs() or ())]
                p_err = cb_p.error()
                if p_logs or cb_p.status() == Metal.MTLCommandBufferStatusError or p_err is not None:
                    completed = True
                    detail = p_logs[0][:200] if p_logs else (str(p_err.localizedDescription()) if p_err else "failed")
                    return GpuResult(status="error", error=f"ICB producer {pd.kernel!r} faulted: {detail}")

            # Step 2: refresh consumer buffers (preserving post-producer bytes when requested)
            _load_bindings(consumer, cons_preloaded, "__c", skip_keys=preserve_producer_bufs)
            c_bytes = {ba.index: bytearray(ba.data) for ba in consumer.bytes_args}
            c_strides = {ba.index: ba.attribute_stride for ba in consumer.bytes_args
                         if ba.attribute_stride is not None}
            cerr = _apply_ptr_fixups(consumer, c_bytes, "__c")
            if cerr:
                completed = True
                return GpuResult(status="error", error=f"icb_exec: {cerr}")

            # Step 3: encode & run executeCommandsInBuffer on target_icb
            cb_desc = Metal.MTLCommandBufferDescriptor.new()
            cb_desc.setErrorOptions_(Metal.MTLCommandBufferErrorOptionEncoderExecutionStatus)
            cb_e = _queue(st).commandBufferWithDescriptor_(cb_desc)
            enc_e = cb_e.computeCommandEncoder()
            if inherited_pso is not None:
                enc_e.setComputePipelineState_(inherited_pso)
            c_bound: set[str] = set()
            if spec.descriptor.inherit_buffers:
                for b in consumer.buffers:
                    if b.index < 0:
                        continue
                    k = b.buffer_id or f"__c_idx{b.index}"
                    c_bound.add(k)
                    stride = (b.extra or {}).get("attribute_stride")
                    if stride is not None and hasattr(enc_e, "setBuffer_offset_attributeStride_atIndex_"):
                        enc_e.setBuffer_offset_attributeStride_atIndex_(mtlbufs[k][0], b.offset, int(stride), b.index)
                    else:
                        enc_e.setBuffer_offset_atIndex_(mtlbufs[k][0], b.offset, b.index)
                for idx, data in c_bytes.items():
                    stride = c_strides.get(idx)
                    if stride is not None and hasattr(enc_e, "setBytes_length_attributeStride_atIndex_"):
                        enc_e.setBytes_length_attributeStride_atIndex_(bytes(data), len(data), int(stride), idx)
                    else:
                        enc_e.setBytes_length_atIndex_(bytes(data), len(data), idx)
                for idx, ln in (consumer.threadgroup_memory or {}).items():
                    enc_e.setThreadgroupMemoryLength_atIndex_(int(ln), int(idx))
            res_marked: set[str] = set()
            for r in getattr(consumer, "resources", []) or ():
                rk = r.buffer_id or f"__c_idx{r.index}"
                if rk in mtlbufs and rk not in res_marked:
                    u = int(spec.resource_usages.get(rk, rw)) or rw
                    enc_e.useResource_usage_(mtlbufs[rk][0], u)
                    res_marked.add(rk)
            for rk, u in spec.resource_usages.items():
                if rk in mtlbufs and rk not in res_marked:
                    enc_e.useResource_usage_(mtlbufs[rk][0], int(u) or rw)
                    res_marked.add(rk)
            if spec.range is not None:
                enc_e.executeCommandsInBuffer_withRange_(target_icb, (int(spec.range[0]), int(spec.range[1])))
            elif spec.indirect_range is not None:
                ib_bid, ib_off = spec.indirect_range
                if ib_bid not in mtlbufs:
                    enc_e.endEncoding()
                    completed = True
                    return GpuResult(status="error", error=f"icb_exec indirect range buffer {ib_bid!r} not recorded")
                if ib_off + 8 > len(mtlbufs[ib_bid][1]):
                    enc_e.endEncoding()
                    completed = True
                    return GpuResult(status="error", error=f"icb_exec indirect range offset {ib_off} out of range")
                enc_e.executeCommandsInBuffer_indirectBuffer_indirectBufferOffset_(
                    target_icb, mtlbufs[ib_bid][0], int(ib_off),
                )
            enc_e.endEncoding()
            if not _wait_completed(cb_e, Metal, timeout_s):
                _reset_queue(st)
                return GpuResult(status="timeout", error=f"icb_exec command buffer timed out after {timeout_s}s")
            completed = True

            msgs = [str(lg) for lg in (cb_e.logs() or ())]
            err = cb_e.error()
            errtxt = ""
            if err is not None:
                errtxt = str(err.localizedDescription())
                ui = err.userInfo() or {}
                for info in ui.get(Metal.MTLCommandBufferEncoderInfoErrorKey, None) or []:
                    errtxt += f" [encoder {info.label()} state={info.errorState()}]"
            out: dict = {}
            out_before: dict = {}
            if want_out is None or want_out:
                for b in consumer.buffers:
                    if b.index >= 0 and (want_out is None or b.index in want_out):
                        k = b.buffer_id or f"__c_idx{b.index}"
                        mv = mtlbufs[k][1]
                        out[b.index] = bytes(mv[b.offset:b.offset + b.length])
                        if b.offset > 0:
                            out_before[b.index] = bytes(mv[0:b.offset])
            gpu_t = max(0.0, float(cb_e.GPUEndTime() - cb_e.GPUStartTime()))
            if msgs:
                status = "validation"
            elif cb_e.status() == Metal.MTLCommandBufferStatusError or err is not None:
                status = "error"
                low = errtxt.lower()
                if "timeout" in low or "timed out" in low:
                    status = "timeout"
                    _reset_queue(st)
                elif _is_validation_error(low):
                    status = "validation"
            else:
                status = "ok"
            return GpuResult(buffers_out=out, buffers_before=out_before, status=status, error=errtxt,
                             validation_messages=msgs, gpu_time_s=gpu_t)
        finally:
            if completed:
                for size, buf, mv in reversed(allocated):
                    pool.release(size, buf, mv)


def run_icb_chain_on_gpu(
    producers: list[tuple[Dispatch, str | Path | None, dict]],
    consumer: Dispatch,
    *,
    consumer_inputs: dict | None = None,
    preserve_producer_bufs: set[str] | None = None,
    validation: bool = False,
    timeout_s: float = 30,
    isolate: bool = True,
    outputs: bool | set[int] | list[int] | tuple[int, ...] = True,
) -> GpuResult:
    """Replay a GPU-written ICB chain (producer dispatches -> live MTLIndirectCommandBuffer ->
    `executeCommandsInBuffer`) on the real GPU, optionally under Metal shader validation."""
    resolved_prods = []
    for pd, pcode, pinputs in producers:
        try:
            pkind, ppayload = resolve_code(pd, pcode)
        except Exception as e:  # noqa: BLE001
            return GpuResult(status="error", error=f"producer code: {e}")
        norm_in = {
            _norm_input_key(k): (v if isinstance(v, LazyBytes) else memoryview(v))
            for k, v in (pinputs or {}).items()
        }
        resolved_prods.append((pd, pkind, ppayload, norm_in))
    norm_cons = {
        _norm_input_key(k): (v if isinstance(v, LazyBytes) else memoryview(v))
        for k, v in (consumer_inputs or {}).items()
    }
    preserve = set(preserve_producer_bufs or ())
    if not isolate and not validation:
        return _execute_icb_chain(
            _metal(), resolved_prods, consumer, norm_cons, preserve,
            timeout_s, _normalize_outputs(outputs),
        )
    env = worker_env(**(VALIDATION_ENV if validation else {}))

    def _build_req(bd: Path) -> dict:
        out_spec = outputs if isinstance(outputs, bool) else sorted(int(i) for i in outputs)
        prod_reqs = []
        for idx, (pd, pkind, ppayload, pin) in enumerate(resolved_prods):
            sub = bd / f"p{idx}"
            prod_reqs.append((
                f"p{idx}",
                _request(pd, pkind, ppayload, pin, timeout_s, validation, False, blob_dir=sub),
            ))
        cons_sub = bd / "cons"
        cons_req = _request(consumer, "icb_exec", "", norm_cons, timeout_s, validation,
                            out_spec, blob_dir=cons_sub, blob_outputs=True)
        return {
            "mode": "icb_chain",
            "producers": prod_reqs,
            "consumer": ("cons", cons_req),
            "preserve_producer_bufs": sorted(preserve),
            "timeout_s": timeout_s,
            "validation": validation,
            "outputs": out_spec,
            "blob_outputs": True,
        }

    p, res_obj = run_worker(
        "airlean.gpu.runner",
        _build_req,
        timeout_s + 15,
        env,
        on_resp=_load_blob_outputs,
    )
    if isinstance(p, subprocess.TimeoutExpired):
        se = p.stderr.decode(errors="replace") if isinstance(p.stderr, bytes) else (p.stderr or "")
        return GpuResult(status="timeout", error=f"worker killed after {timeout_s + 15}s",
                         validation_messages=_parse_stderr(se))
    if res_obj is None:
        res_obj = GpuResult(status="error", error=f"worker exit {p.returncode}: {p.stderr[-4000:]}")
    elif isinstance(res_obj, dict):
        res_obj = GpuResult.from_dict(res_obj)
    return _add_stderr(res_obj, p.stderr, validation)


# --------------------------------------------------------------------------- stderr parsing
_VALIDATION_MARKERS = ("Invalid device", "Invalid threadgroup", "Invalid store", "Invalid load",
                       "Invalid texture", "Invalid atomic", "Stack Overflow", "out of bounds",
                       "-[MTLDebug", "validateFunctionArguments", "validateComputeFunctionArguments",
                       "failed assertion", "MTLValidation", "GPU Validation Error",
                       "Shader Validation", "Metal API Validation")


def _parse_stderr(text: str) -> list:
    """The validation layer's messages in `text`, and the frames of their GPU stack traces
    ("* frame #0: kernel() - file.metal:12:5", after the message they belong to). A Python
    traceback (a crashed worker's) is not read: its indented lines and the exception line that
    ends it are the program's text, whatever they say."""
    msgs = []
    traceback = False
    for line in text.splitlines():
        s = line.strip()
        if s == "Traceback (most recent call last):":
            traceback = True
        elif traceback:
            traceback = not s or line[0] in " \t"
        elif (any(m in s for m in _VALIDATION_MARKERS) and "Validation Enabled" not in s) \
                or s.startswith("* frame #"):
            msgs.append(s)
    return msgs


def _add_stderr(r: GpuResult, text: str, validation: bool = True) -> GpuResult:
    """`r` with the validation messages of the worker's stderr `text` added. A validation run
    that reported any is a 'validation' run, also when its command buffer failed (the layer's
    report may reach stderr only); a timeout stays one."""
    for m in _parse_stderr(text):
        if m not in r.validation_messages:
            r.validation_messages.append(m)
    if validation and r.status in ("ok", "error") and r.validation_messages:
        r.status = "validation"
    return r


def _load_blob_outputs(resp: dict | None, blob_dir: Path) -> GpuResult | None:
    if resp is None:
        return None
    out_files = resp.pop("buffers_out_files", None)
    before_files = resp.pop("buffers_before_files", None)
    r = GpuResult.from_dict(resp)
    if out_files:
        for k, name in out_files.items():
            r.buffers_out[int(k)] = (blob_dir / name).read_bytes()
    if before_files:
        for k, name in before_files.items():
            r.buffers_before[int(k)] = (blob_dir / name).read_bytes()
    return r


def _norm_input_key(k):
    """Normalize an input override key: int binding index, str buffer_id, or ('before', idx|id)."""
    if isinstance(k, (tuple, list)) and len(k) == 2 and k[0] == "before":
        v = k[1]
        return ("before", int(v) if isinstance(v, int) or (isinstance(v, str) and v.isdigit()) else str(v))
    if isinstance(k, int) or (isinstance(k, str) and k.isdigit()):
        return int(k)
    return str(k)


def _wire_input_key(k):
    return list(k) if isinstance(k, tuple) else k


# --------------------------------------------------------------------------- public API
def run_on_gpu(d: Dispatch, *, code: str | Path | None = None, validation: bool = False, timeout_s: float = 30, inputs: dict | None = None,
               isolate: bool = True, outputs: bool | set[int] | list[int] | tuple[int, ...] = True) -> GpuResult:
    """Execute one dispatch on the real GPU.  See module docstring.

    inputs: {binding index (int) | buffer_id (str) | ('before', idx|id): bytes} overriding the recorded snapshots.
    isolate: run in a worker subprocess (needed for timeouts and validation).
    outputs: False leaves buffers_out empty; a collection of binding indices reads back only
    those bindings (selective GPU readback); True reads back every binding."""
    try:
        kind, payload = resolve_code(d, code)
    except Exception as e:
        return GpuResult(status="error", error=f"code: {e}")
    # int keys = binding index; str keys = buffer_id; ('before', ...) = pre-offset bytes [0, offset)
    inputs = {
        _norm_input_key(k): (v if isinstance(v, LazyBytes) else memoryview(v))
        for k, v in (inputs or {}).items()
    }
    if not isolate and not validation:
        return _execute(d, kind, payload, inputs, timeout_s, outputs)

    env = worker_env(**(VALIDATION_ENV if validation else {}))
    p, res_obj = run_worker(
        "airlean.gpu.runner",
        lambda bd: _request(d, kind, payload, inputs, timeout_s, validation, outputs,
                            blob_dir=bd, blob_outputs=True),
        timeout_s + 15,
        env,
        on_resp=_load_blob_outputs,
    )
    if isinstance(p, subprocess.TimeoutExpired):
        se = p.stderr.decode(errors="replace") if isinstance(p.stderr, bytes) else (p.stderr or "")
        return GpuResult(status="timeout", error=f"worker killed after {timeout_s + 15}s",
                         validation_messages=_parse_stderr(se))
    if res_obj is None:
        # a crash (e.g. a debug layer assertion abort): a validation run if the layer reported
        res_obj = GpuResult(status="error", error=f"worker exit {p.returncode}: {p.stderr[-4000:]}")
    elif isinstance(res_obj, dict):
        res_obj = GpuResult.from_dict(res_obj)
    return _add_stderr(res_obj, p.stderr, validation)


# --------------------------------------------------------------------------- worker processes
# Every GPU helper process of AIRLean starts the same way: `python -m <module> REQ RESP` with
# worker_env(), the request as JSON in the file REQ, the answer as JSON in the file RESP
# (run_worker; users: run_on_gpu here, airlean.hazard.replay, airlean.report.perf). The warm
# validation worker of airlean.gpu.check takes the same requests (_request, _execute_request) but
# many per process, one line per job on stdin, so it keeps its own loop.

VALIDATION_ENV = dict(MTL_SHADER_VALIDATION="1", MTL_DEBUG_LAYER="1",
                      MTL_DEBUG_LAYER_ERROR_MODE="nslog", MTL_SHADER_VALIDATION_REPORT_TO_STDERR="1")


def worker_env(**extra) -> dict:
    """Environment of a GPU worker process: this one's without the recorder
    (DYLD_INSERT_LIBRARIES), plus `extra`, with this checkout first on PYTHONPATH."""
    env = dict(os.environ)
    env.pop("DYLD_INSERT_LIBRARIES", None)
    env.update(extra)
    prev = env.get("PYTHONPATH", "")
    env["PYTHONPATH"] = f"{REPO}{os.pathsep}{prev}" if prev else str(REPO)
    return env


def run_worker(module: str, req, timeout_s: float, env: dict | None = None, *, on_resp=None) -> tuple:
    """Run `python -m module REQ RESP` in a fresh process.
    `req` may be a dict or a callable `req(blob_dir: Path) -> dict` for zero-copy binary IPC.
    Returns (the CompletedProcess, or the TimeoutExpired when it was killed after timeout_s; the
    worker's answer, optionally transformed by `on_resp(resp, blob_dir)`, or None)."""
    GPU_TMP.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=GPU_TMP) as td:
        td_path = Path(td)
        req_p, resp_p = td_path / "req.json", td_path / "resp.json"
        req_dict = req(td_path) if callable(req) else req
        with open(req_p, "w") as fh:   # in pieces, not one string as large as the request
            json.dump(req_dict, fh)
        try:
            p = subprocess.run([sys.executable, "-m", module, str(req_p), str(resp_p)],
                               env=env if env is not None else worker_env(), cwd=str(REPO),
                               capture_output=True, text=True, errors="replace",
                               timeout=timeout_s)
        except subprocess.TimeoutExpired as e:
            return e, None
        try:
            resp = json.loads(resp_p.read_text())
        except (OSError, ValueError):       # no answer, or one cut short by a crash
            return p, None
        return p, (on_resp(resp, td_path) if on_resp is not None else resp)


def _without_replaced(d: Dispatch, inputs: dict) -> Dispatch:
    """`d` without the snapshots an input replaces entirely (_execute writes the snapshot
    first, then the input over it)."""
    def replaced(b):
        src = inputs.get(b.index) if b.index >= 0 else None
        if src is None and b.buffer_id:
            src = inputs.get(b.buffer_id)
        data = stored(b)
        return bool(src) and data is not None and len(src) >= len(data)

    def without(bs):
        out = []
        for b in bs:
            if replaced(b):
                b = copy.copy(b)
                b.data = None
            out.append(b)
        return out
    if inputs:
        d = copy.copy(d)
        d.buffers, d.resources = without(d.buffers), without(d.resources or [])
    return d


def _request(d: Dispatch, kind: str, payload, inputs: dict, timeout_s: float, validation: bool,
             outputs: bool | set[int] | list[int] | tuple[int, ...], blob_dir: Path | None = None,
             blob_outputs: bool = False) -> dict:
    """A run_on_gpu job as JSON (the dispatch, its code, input overrides), without the snapshots
    its inputs replace. When `blob_dir` is given, snapshots and inputs are written as raw binary
    files beside req.json (hardlinking DiskBytes) instead of base64-encoded inside JSON."""
    out_spec = outputs if isinstance(outputs, bool) else sorted(int(i) for i in outputs)
    d_clean = _without_replaced(d, inputs)
    if blob_dir is None:
        return {"dispatch": d_clean.to_dict(), "kind": kind, "payload": payload,
                "inputs": [[_wire_input_key(k), base64.b64encode(v).decode()] for k, v in inputs.items()],
                "timeout_s": timeout_s, "validation": validation, "outputs": out_spec}
    import shutil

    from ..dispatch import DiskBytes, LazyBytes, active_content_store
    blob_dir.mkdir(parents=True, exist_ok=True)
    d_bare = copy.copy(d_clean)
    snaps = []
    for attr_kind in ("buffers", "resources"):
        stripped = []
        for i, b in enumerate(getattr(d_clean, attr_kind) or ()):
            b2 = copy.copy(b)
            for attr in ("data", "data_before"):
                v = stored(b, attr)
                if v is not None:
                    name = f"{attr_kind[0]}{i}_{attr}.bin"
                    dst = blob_dir / name
                    if isinstance(v, DiskBytes):
                        try:
                            os.link(v.path, dst)
                        except OSError:
                            shutil.copyfile(v.path, dst)
                    elif isinstance(getattr(v, "src", None), tuple) and v.src and v.src[0] == "pack":
                        ref = active_content_store().put_blob(v)
                        try:
                            os.link(ref.path, dst)
                        except OSError:
                            shutil.copyfile(ref.path, dst)
                    else:
                        dst.write_bytes(v.get() if isinstance(v, LazyBytes) else v)
                    snaps.append([attr_kind, i, attr, name])
                setattr(b2, attr, None)
            stripped.append(b2)
        setattr(d_bare, attr_kind, stripped)
    in_files = []
    for j, (k, v) in enumerate(inputs.items()):
        name = f"in_{j}.bin"
        dst = blob_dir / name
        if isinstance(v, DiskBytes):
            try:
                os.link(v.path, dst)
            except OSError:
                shutil.copyfile(v.path, dst)
        else:
            with open(dst, "wb") as fh:
                fh.write(v.get() if isinstance(v, LazyBytes) else v)
        in_files.append([_wire_input_key(k), name])
    req = {"dispatch": d_bare.to_dict(), "kind": kind, "payload": payload,
           "inputs": [], "input_files": in_files, "snapshot_files": snaps,
           "timeout_s": timeout_s, "validation": validation, "outputs": out_spec}
    if blob_outputs:
        req["blob_outputs"] = True
    return req


def _load_dispatch_req(req: dict, blob_dir: Path | None) -> tuple[Dispatch, dict]:
    from ..dispatch import DiskBytes
    inputs = {_norm_input_key(k): base64.b64decode(v) for k, v in req.get("inputs", [])}
    if blob_dir is not None:
        for k, name in req.get("input_files", ()):
            inputs[_norm_input_key(k)] = (blob_dir / name).read_bytes()
    d = Dispatch.from_json(req["dispatch"])
    if blob_dir is not None:
        for attr_kind, i, attr, name in req.get("snapshot_files", ()):
            p = blob_dir / name
            setattr(getattr(d, attr_kind)[i], attr, DiskBytes(str(p), p.stat().st_size))
    return d, inputs


def _execute_request(req: dict, blob_dir: Path | None = None) -> GpuResult:
    if req.get("mode") == "icb_chain":
        producers = []
        for subdir, preq in req.get("producers") or ():
            pdir = (blob_dir / subdir) if blob_dir is not None else None
            pd, pin = _load_dispatch_req(preq, pdir)
            producers.append((pd, preq["kind"], preq["payload"], pin))
        csub, creq = req["consumer"]
        cdir = (blob_dir / csub) if blob_dir is not None else None
        cons, cin = _load_dispatch_req(creq, cdir)
        return _execute_icb_chain(
            _metal(),
            producers,
            cons,
            cin,
            set(req.get("preserve_producer_bufs") or ()),
            float(req["timeout_s"]),
            _normalize_outputs(req.get("outputs", True)),
        )
    d, inputs = _load_dispatch_req(req, blob_dir)
    return _execute(d, req["kind"], req["payload"], inputs,
                    float(req["timeout_s"]), req.get("outputs", True))


def _write_result(r: GpuResult, resp_path: Path, *, blob_outputs: bool = False) -> None:
    if not blob_outputs or (not r.buffers_out and not r.buffers_before):
        resp_path.write_text(json.dumps(r.to_dict()))
        return
    blob_dir = resp_path.parent
    out_files = {}
    for k, v in r.buffers_out.items():
        name = f"out_{k}.bin"
        (blob_dir / name).write_bytes(v)
        out_files[str(k)] = name
    before_files = {}
    for k, v in r.buffers_before.items():
        name = f"out_before_{k}.bin"
        (blob_dir / name).write_bytes(v)
        before_files[str(k)] = name
    d = asdict(r)
    d["buffers_out"] = {}
    d["buffers_before"] = {}
    d["buffers_out_files"] = out_files
    d["buffers_before_files"] = before_files
    resp_path.write_text(json.dumps(d))


def _flush_validation_queues(st=None) -> None:
    """Commit an empty command buffer on active Metal 3 (and Metal 4, if initialized) queues so
    asynchronous validation-layer reports flush to stderr."""
    st = _STATE if st is None else st
    if "dev" not in st:
        return
    q3 = st.get("queue")
    if q3 is not None:
        try:
            cb = q3.commandBuffer()
            cb.commit()
            cb.waitUntilCompleted()
        except Exception:  # noqa: BLE001
            pass
    q4 = (st.get("mtl4_queue") if threading.current_thread() is threading.main_thread()
          else getattr(_THREAD_LOCAL, "mtl4_queue", None))
    if q4 is not None:
        try:
            dev = st["dev"]
            alloc = dev.newCommandAllocator()
            cb4 = dev.newCommandBuffer()
            cb4.beginCommandBufferWithAllocator_(alloc)
            cb4.endCommandBuffer()
            ev = dev.newSharedEvent()
            if hasattr(q4, "commit_count_options_"):
                opts = st["Metal"].MTL4CommitOptions.new()
                q4.commit_count_options_([cb4], 1, opts)
            elif hasattr(q4, "commit_count_"):
                q4.commit_count_([cb4], 1)
            else:
                return
            q4.signalEvent_value_(ev, 1)
            ev.waitUntilSignaledValue_timeoutMS_(1, 5000)
        except Exception:  # noqa: BLE001
            pass


def _worker(req_path: str, resp_path: str) -> int:
    req = json.loads(Path(req_path).read_text())
    r = _execute_request(req, blob_dir=Path(req_path).parent)
    _write_result(r, Path(resp_path), blob_outputs=bool(req.get("blob_outputs")))
    if r.status == "timeout":
        sys.stdout.flush()
        os._exit(3)  # do not wait for the hung GPU work
    if req.get("validation") and "dev" in _STATE:
        # the layer reports asynchronously (the command buffer's logs are often still empty
        # here): one more command buffer, as the warm workers of airlean.gpu.check do, before
        # the process exits and its stderr is read
        _flush_validation_queues(_STATE)
    return 0


if __name__ == "__main__":
    sys.exit(_worker(sys.argv[1], sys.argv[2]))
