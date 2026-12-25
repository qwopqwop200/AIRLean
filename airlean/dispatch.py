"""One recorded or synthesized compute dispatch, and the findings produced about it.

Shared contract between:
  * airlean.record   - captures Dispatch records from a live process (MLX, PyTorch MPS)
  * airlean.gpu      - replays a Dispatch on the real GPU
  * airlean.lean.stageb - replays a Dispatch in Lean's AIR finder (lean/Cmd/LeanEval.lean)
  * airlean.fuzz     - API-level differential testing
JSON form: one Dispatch per line (JSONL), produced by Dispatch.to_json().
"""
from __future__ import annotations

import atexit
import base64
import contextlib
import contextvars
import hashlib
import json
import os
import tempfile
import threading
from dataclasses import asdict, dataclass, field, fields
from pathlib import Path
from typing import Any

__all__ = [
    "BufferBinding",
    "BytesBinding",
    "CONFIRMED",
    "ContentStore",
    "DEFINITE",
    "DiskBytes",
    "Dispatch",
    "Finding",
    "KINDS",
    "LazyBytes",
    "SUSPECT",
    "SharedBytes",
    "active_content_store",
    "finding_order",
    "has_complete_function_tables",
    "load_jsonl",
    "not_interpreted",
    "pid_of_origin",
    "stored",
    "tier_rank",
    "use_content_store",
]


class LazyBytes:
    """Snapshot bytes a recording reader loads when they are first used (airlean.record.reader.Blob):
    len() without loading, get() -> bytes."""
    __slots__ = ()

    def __len__(self) -> int:
        raise NotImplementedError

    def get(self) -> bytes:
        raise NotImplementedError


class SharedBytes(LazyBytes):
    """Snapshot bytes that are a view into bytes several bindings share (stage A's reconstructed
    inputs: airlean.gpu.check.chained_inputs), so they are held once; a pickled one carries its
    own bytes and loads as bytes."""
    __slots__ = ("view",)

    def __init__(self, view: memoryview):
        self.view = view

    def __len__(self) -> int:
        return len(self.view)

    def get(self) -> bytes:
        return bytes(self.view)

    def __reduce__(self):
        return bytes, (self.get(),)


class DiskBytes(LazyBytes):
    """Snapshot bytes stored once on disk by content hash (ContentStore): holding or pickling
    across spawn workers keeps only the path and byte length, never the payload."""
    __slots__ = ("path", "size", "digest")

    def __init__(self, path: str, size: int, digest: str | None = None):
        self.path = path
        self.size = size
        self.digest = digest

    def __len__(self) -> int:
        return self.size

    def get(self) -> bytes:
        return Path(self.path).read_bytes()

    def __reduce__(self):
        return DiskBytes, (self.path, self.size, self.digest)


class ContentStore:
    """Content-addressed temporary disk store shared across signatures and spawn workers:
    identical reconstructed or snapshotted buffers are written once and referenced by DiskBytes."""

    def __init__(self, root: Path):
        self.root = Path(root)
        self.root.mkdir(parents=True, exist_ok=True)
        self._lock = threading.Lock()
        self._seen: dict[str, DiskBytes] = {}

    def put_blob(self, blob) -> DiskBytes:
        """Materialize a format-2 recording `Blob` once into this store and return a `DiskBytes`
        that all subsequent handoffs (even across spawn workers) can zero-copy hardlink."""
        file_info, bid = blob.src[1], blob.src[2]
        fh = hashlib.blake2b(f"{file_info[0]}\0{file_info[1]}".encode(), digest_size=8).hexdigest()
        key = f"pack-{fh}-{bid.hex()}-{blob.lo}-{blob.n}"
        with self._lock:
            hit = self._seen.get(key)
            if hit is not None:
                return hit
        dst = self.root / f"{key}.bin"
        if not dst.exists():
            raw = blob.get()
            tmp = self.root / f".{key}.{os.getpid()}.{threading.get_ident()}.tmp"
            try:
                with open(tmp, "wb") as out:
                    out.write(raw)
                os.replace(tmp, dst)
            except BaseException:
                try:
                    tmp.unlink(missing_ok=True)
                except OSError:
                    pass
                raise
        ref = DiskBytes(str(dst), len(blob), digest=f"pack:{bid.hex()}:{blob.lo}:{blob.n}")
        with self._lock:
            return self._seen.setdefault(key, ref)

    def put(self, data) -> DiskBytes:
        if isinstance(data, DiskBytes):
            return data
        src = getattr(data, "src", None)
        if isinstance(src, tuple) and len(src) >= 3 and src[0] == "pack":
            return self.put_blob(data)
        raw = data.get() if isinstance(data, LazyBytes) else data
        mv = memoryview(raw)
        n = mv.nbytes
        key = hashlib.blake2b(mv, digest_size=16).hexdigest()
        with self._lock:
            hit = self._seen.get(key)
            if hit is not None:
                return hit
        dst = self.root / f"{key}.bin"
        if not dst.exists():
            tmp = self.root / f".{key}.{os.getpid()}.{threading.get_ident()}.tmp"
            try:
                with open(tmp, "wb") as fh:
                    fh.write(mv)
                os.replace(tmp, dst)
            except BaseException:
                try:
                    tmp.unlink(missing_ok=True)
                except OSError:
                    pass
                raise
        ref = DiskBytes(str(dst), n, digest=f"b2b:{key}:{n}")
        with self._lock:
            return self._seen.setdefault(key, ref)


_STORE_LOCK = threading.Lock()
_ACTIVE_STORE: ContentStore | None = None
_ACTIVE_STACK: list[tuple[object, ContentStore]] = []
_BASE_ENV: str | None = None
_THREAD_STORE: contextvars.ContextVar[ContentStore | None] = contextvars.ContextVar(
    "airlean_content_store", default=None
)
_ENV_STORE: tuple[str, ContentStore] | None = None
_DEFAULT_TMP: tempfile.TemporaryDirectory | None = None
_DEFAULT_STORE: ContentStore | None = None


def _cleanup_default_store() -> None:
    global _DEFAULT_TMP, _DEFAULT_STORE
    if _DEFAULT_TMP is not None:
        try:
            _DEFAULT_TMP.cleanup()
        except OSError:
            pass
        _DEFAULT_TMP = None
        _DEFAULT_STORE = None


atexit.register(_cleanup_default_store)


def active_content_store() -> ContentStore:
    """Return the active run's `ContentStore` (explicit, inherited via AIRLEAN_CONTENT_STORE in
    spawn workers, or a process-scoped temporary store)."""
    global _ENV_STORE, _DEFAULT_TMP, _DEFAULT_STORE
    local = _THREAD_STORE.get()
    if local is not None:
        return local
    with _STORE_LOCK:
        if _ACTIVE_STORE is not None:
            return _ACTIVE_STORE
        env_dir = os.environ.get("AIRLEAN_CONTENT_STORE")
        if env_dir:
            if _ENV_STORE is None or _ENV_STORE[0] != env_dir:
                _ENV_STORE = (env_dir, ContentStore(Path(env_dir)))
            return _ENV_STORE[1]
        if _DEFAULT_STORE is None:
            _DEFAULT_TMP = tempfile.TemporaryDirectory(prefix="airlean-blobs-")
            _DEFAULT_STORE = ContentStore(Path(_DEFAULT_TMP.name))
        return _DEFAULT_STORE


@contextlib.contextmanager
def use_content_store(store: ContentStore):
    """Bind `store` as the active `ContentStore` for this process and any spawned child workers."""
    global _ACTIVE_STORE, _BASE_ENV
    entry_token = object()
    ctx_token = _THREAD_STORE.set(store)
    with _STORE_LOCK:
        if not _ACTIVE_STACK:
            _BASE_ENV = os.environ.get("AIRLEAN_CONTENT_STORE")
        _ACTIVE_STACK.append((entry_token, store))
        _ACTIVE_STORE = store
        os.environ["AIRLEAN_CONTENT_STORE"] = str(store.root)
    try:
        yield store
    finally:
        _THREAD_STORE.reset(ctx_token)
        with _STORE_LOCK:
            for i in range(len(_ACTIVE_STACK) - 1, -1, -1):
                if _ACTIVE_STACK[i][0] is entry_token:
                    _ACTIVE_STACK.pop(i)
                    break
            if _ACTIVE_STACK:
                top = _ACTIVE_STACK[-1][1]
                _ACTIVE_STORE = top
                os.environ["AIRLEAN_CONTENT_STORE"] = str(top.root)
            else:
                _ACTIVE_STORE = None
                if _BASE_ENV is None:
                    os.environ.pop("AIRLEAN_CONTENT_STORE", None)
                else:
                    os.environ["AIRLEAN_CONTENT_STORE"] = _BASE_ENV
                _BASE_ENV = None


class _Snapshot:
    """A BufferBinding field holding bytes, None or LazyBytes; reading it gives bytes or None
    (a LazyBytes is loaded), so a dispatch list holds no snapshot bytes until they are used."""
    def __set_name__(self, owner, name):
        self.attr = "_" + name

    def __get__(self, obj, owner=None):
        if obj is None:
            return None                     # the dataclass default
        v = obj.__dict__.get(self.attr)
        return v.get() if isinstance(v, LazyBytes) else v

    def __set__(self, obj, v):
        obj.__dict__[self.attr] = v


def stored(b, name: str = "data"):
    """What binding b holds for snapshot field `name` without loading it: bytes, None or LazyBytes."""
    return b.__dict__.get("_" + name)


@dataclass
class BufferBinding:
    index: int                      # [[buffer(index)]]
    length: int                     # bytes visible to the kernel = MTLBuffer.length - offset
    offset: int = 0                 # setBuffer offset (bytes)
    buffer_id: str = ""             # stable id of the underlying MTLBuffer within a recording
    alloc_length: int | None = None  # MTLBuffer.length (allocation size)
    data: bytes | None = _Snapshot()  # type: ignore[assignment]  # snapshot of the visible bytes (None = not captured)
    data_valid: bool = False        # True if `data` reflects the bytes the kernel will see
                                    # (False e.g. when an earlier dispatch in the same command
                                    #  buffer wrote this buffer).
    logical_length: int | None = None  # bytes the host *means* to expose (from a spec);
                                    # if set, accesses beyond it are OOB even if < length.
    gpu_address: int | None = None   # [record] MTLBuffer.gpuAddress + offset at record time
                                    # (what a GPU pointer to the first visible byte looked like)
    data_before: bytes | None = _Snapshot()  # type: ignore[assignment]  # [record] snapshot of MTLBuffer bytes [0, offset), taken
                                    # with `data` (same validity). Negative-stride kernels bind
                                    # the last element and read backwards into this range.
                                    # None = not captured (offset 0, or over the snapshot cap).
    extent: list[int] | None = None  # [record] [start, end) bytes of the MTLBuffer that hold the
                                    # host-side tensor bound here (PyTorch: its storage), when the
                                    # host told the recorder; None = unknown. Not the view: a view
                                    # may legitimately address any byte of its storage.
    extent_src: str | None = None  # where `extent` came from: "torch-input" (storage of a
                                    # read-only input of the running aten op: exact while the op
                                    # runs), "torch-output" (storage of the op's result, known
                                    # only after the op returned; used for destinations only),
                                    # "kernel-arg" (an mx.fast.metal_kernel array) or "annotation"
                                    # (a range the program declared, airlean.client.extent)
    extra: dict[str, Any] = field(default_factory=dict)  # keys of the recording this version does not
                                    # know: kept, and written back by Dispatch.to_json

    def exact(self) -> bool:
        """The snapshot holds every visible byte as the kernel saw it. False for a window
        (the recorder copies only [offset, offset + cap) of a binding larger than its cap:
        len(data) < length), which the interpreter still treats as exact inside the window."""
        data = stored(self)
        return data is not None and self.data_valid and len(data) >= self.length


@dataclass
class BytesBinding:
    index: int                      # setBytes index (lands in constant address space)
    data: bytes
    attribute_stride: int | None = None


def pid_of_origin(origin: str) -> int:
    """The recorder writes 'rec:pid=N ...' as the origin of every dispatch."""
    for w in (origin or "").split():
        if w.startswith("rec:pid="):
            try:
                return int(w[8:])
            except ValueError:
                return 0
    return 0


def has_complete_function_tables(d: Dispatch | None) -> bool:
    """True when `d` carries complete, non-invalidated `function_tables` metadata
    (`[{index, size, entries}]` with valid entry names/nulls and no `table_changed` flag)."""
    if d is None:
        return False
    ex = d.extra or {}
    if ex.get("table_changed"):
        return False
    tables = ex.get("function_tables")
    if not isinstance(tables, list) or not tables:
        return False
    for t in tables:
        if not isinstance(t, dict) or t.get("changed"):
            return False
        idx, sz, entries = t.get("index"), t.get("size"), t.get("entries")
        if type(idx) is not int or idx < 0 or type(sz) is not int or sz < 0:
            return False
        if not isinstance(entries, list) or len(entries) != sz:
            return False
        if any(e is not None and not isinstance(e, str) for e in entries):
            return False
    return True


def not_interpreted(origin: str, dispatch: Dispatch | None = None) -> list[str]:
    """The words of a dispatch origin for what the recorder could not capture ("...(unsupported)")
    that also stop stage B. Bound textures ("textures-bound") and raytracing acceleration
    structures ("raytracing") do not: stage B's Lean finder models them
    (lean/AIRLean/Sem/Texture.lean, lean/AIRLean/Sem/Raytracing.lean). Launches with complete
    recorded visible function tables (`function_tables`) do not stop on
    "function-table(unsupported)" either."""
    skip = {"textures-bound(unsupported)", "raytracing(unsupported)"}
    if has_complete_function_tables(dispatch):
        skip.add("function-table(unsupported)")
    return [w for w in (origin or "").split()
            if w.endswith("(unsupported)") and w not in skip]


@dataclass
class Dispatch:
    kernel: str                     # MTLFunction name (entry point)
    # how to obtain the code:
    library_kind: str = "unknown"   # 'metallib' | 'source' | 'unknown'
    library_path: str | None = None     # .metallib path when known
    source: str | None = None           # MSL source when compiled at runtime
    compile_options: dict[str, Any] = field(default_factory=dict)  # languageVersion, mathMode, macros...
    function_constants: dict[str, Any] = field(default_factory=dict)  # index(str) -> {"type": .., "value": ..,
                                    # "raw": base64 bytes}; non-finite float values: inf / nan
    # launch configuration:
    dispatch_kind: str = "threadgroups"    # 'threadgroups' (dispatchThreadgroups) | 'threads' (dispatchThreads)
    grid: tuple[int, int, int] = (1, 1, 1)  # threadgroups_per_grid if kind=='threadgroups', else threads_per_grid
    threads_per_threadgroup: tuple[int, int, int] = (1, 1, 1)
    threadgroup_memory: dict[str, int] = field(default_factory=dict)  # index(str) -> length (bytes)
    buffers: list[BufferBinding] = field(default_factory=list)        # list[BufferBinding]
    bytes_args: list[BytesBinding] = field(default_factory=list)      # list[BytesBinding]
    # provenance:
    origin: str = ""                # e.g. 'mlx:softmax shape=(3,4097)'
    seq: int = 0                    # order within the process image (restarts at every exec)
    command_buffer: int = 0         # which command buffer it was encoded into (per image)
    pid: int = 0                    # recording process
    epoch: int = 0                  # [record] the process image (new at every fork and exec;
                                    # record/interpose.m). seq and command_buffer are only unique
                                    # per (pid, epoch), so per-dispatch maps use key(). 0: a
                                    # recording older than the field (format 1.0)
    # GPU pointers passed by value (argument-buffer style, e.g. PyTorch's IndexAB):
    resources: list[BufferBinding] = field(default_factory=list)      # list[BufferBinding], index=-1: buffers not
                                    # bound at any [[buffer(i)]] but reachable through a pointer
    pointer_fixups: list[dict[str, Any]] = field(default_factory=list)  # list[dict]: {"in": "bytes"|"buffer",
                                    # "index": i, "offset": byte offset of the 8-byte pointer
                                    # inside bytes_args[i] / the visible bytes of buffer i,
                                    # "target": buffer_id, "target_offset": bytes from the
                                    # target's allocation start}. Replay rewrites these.
    nil_buffers: list = field(default_factory=list)  # [record] indices bound with setBuffer:nil
                                    # (the kernel sees a null pointer there); an index neither
                                    # here nor in `buffers` / `bytes_args` was never bound
    extra: dict = field(default_factory=dict)  # keys this version does not know (see BufferBinding)

    # ------------------------------------------------------------------ helpers
    def key(self) -> tuple:
        """Identity of this dispatch in a recording that may hold several processes (a
        program, its multiprocessing workers, a fork child, an exec'd image): (pid, epoch, seq)."""
        return (self.pid, self.epoch, self.seq)

    def threadgroups_per_grid(self) -> tuple:
        if self.dispatch_kind == "threadgroups":
            return tuple(self.grid)
        t = self.threads_per_threadgroup
        return tuple((g + tt - 1) // tt if tt else 0 for g, tt in zip(self.grid, t))

    def threads_per_grid(self) -> tuple:
        if self.dispatch_kind == "threads":
            return tuple(self.grid)
        return tuple(g * t for g, t in zip(self.grid, self.threads_per_threadgroup))

    def buffer(self, index: int) -> BufferBinding | None:
        for b in self.buffers:
            if b.index == index:
                return b
        return None

    def pointer_targets(self) -> list:
        """The `resources` a stored pointer of this dispatch points into (pointer_fixups).
        Other resources (made resident with useResource(s) for some other command, e.g. every
        buffer of a tinygrad graph) are unreachable for the kernel as recorded: a pointer the
        recorder did not resolve is an unresolved GPU address (SUSPECT), never one of them."""
        tg = {f.get("target") for f in (self.pointer_fixups or ())}
        return [r for r in (self.resources or ()) if r.buffer_id in tg]

    def bytes_at(self, index: int) -> bytes | None:
        for b in self.bytes_args:
            if b.index == index:
                return b.data
        return None

    # ------------------------------------------------------------------ JSON
    def to_json(self) -> str:
        return json.dumps(self.to_dict())

    def to_dict(self) -> dict:
        """The JSON object of to_json (snapshots in base64)."""
        d = asdict(self)
        d.update(d.pop("extra"))
        for b in d["buffers"] + d["resources"]:
            b.update(b.pop("extra"))
            for k in ("data", "data_before"):
                if b[k] is not None:
                    b[k] = base64.b64encode(b[k]).decode()
        for b in d["bytes_args"]:
            b["data"] = base64.b64encode(b["data"]).decode()
            if b.get("attribute_stride") is None:
                b.pop("attribute_stride", None)
        d["function_constants"] = {k: _nonfinite(e) for k, e in d["function_constants"].items()}
        return d

    @staticmethod
    def from_json(s) -> Dispatch:
        """From a JSON line or its decoded dict (not modified). Unknown keys go to `extra`. A line
        that is not a dispatch raises KeyError, TypeError or ValueError."""
        d = json.loads(s) if isinstance(s, str) else s
        if not isinstance(d, dict):
            raise TypeError(f"a dispatch is a JSON object, not {type(d).__name__}")
        d = dict(d)
        for k, ty in _FIELD_TYPES.items():
            if k in d and (not isinstance(d[k], ty) or (ty is int and isinstance(d[k], bool))):  # type: ignore[arg-type]
                raise TypeError(f"{k} is {type(d[k]).__name__}")
        def _bb(lst):
            out = []
            for b in lst:
                b = dict(b)
                for k in ("data", "data_before"):
                    if b.get(k) is not None and not isinstance(b[k], LazyBytes):
                        b[k] = base64.b64decode(b[k])
                for k, ty in _BINDING_TYPES.items():
                    if k in b and (not isinstance(b[k], ty) or (isinstance(b[k], bool) and (ty is int or int in (ty if isinstance(ty, tuple) else ())))):
                        raise TypeError(f"binding {k} is {type(b[k]).__name__}")
                if not b.keys() <= _BINDING_KEYS:
                    b["extra"] = {k: b.pop(k) for k in b.keys() - _BINDING_KEYS}
                out.append(BufferBinding(**b))
            return out
        bufs = _bb(d.get("buffers", []))
        byts = [BytesBinding(index=b["index"], data=base64.b64decode(b["data"]),
                             attribute_stride=b.get("attribute_stride"))
                for b in d.get("bytes_args", [])]
        d["buffers"], d["bytes_args"] = bufs, byts
        d["resources"] = _bb(d.get("resources", []))
        if d.get("function_constants"):
            d["function_constants"] = {k: _finite_or_not(e) for k, e in d["function_constants"].items()}
        for gk in ("grid", "threads_per_threadgroup"):
            raw = d.get(gk, (1, 1, 1))
            if not isinstance(raw, (list, tuple)):
                raise ValueError(f"{gk} must be a sequence of non-negative ints, got {raw!r}")
            val = tuple(raw)
            if len(val) > 3 or any(not isinstance(x, int) or isinstance(x, bool) or x < 0 for x in val):
                raise ValueError(f"{gk} must be up to 3 non-negative ints, got {val!r}")
            d[gk] = val
        if "pid" not in d:
            d["pid"] = pid_of_origin(d.get("origin", ""))
        if not d.keys() <= _DISPATCH_KEYS:
            d["extra"] = {k: d.pop(k) for k in d.keys() - _DISPATCH_KEYS}
        return Dispatch(**d)


_NONFINITE = {"inf": float("inf"), "-inf": float("-inf"), "nan": float("nan")}


def _nonfinite(e):
    """A function-constant entry with inf and NaN as the recorder's strings (JSON has none): the
    inverse of _finite_or_not."""
    def f(v):
        if isinstance(v, float) and (v != v or v in (float("inf"), float("-inf"))):
            return "nan" if v != v else ("inf" if v > 0 else "-inf")
        return v
    if isinstance(e, dict) and "value" in e:
        v = e["value"]
        return {**e, "value": [f(x) for x in v] if isinstance(v, list) else f(v)}
    return e


def _finite_or_not(e):
    """A function-constant entry with the recorder's "inf", "-inf" and "nan" strings (JSON has no
    such numbers) decoded to floats; a new dict when one is decoded, never the line's own."""
    if not isinstance(e, dict):
        return e
    v = e.get("value")
    if isinstance(v, str) and v in _NONFINITE:
        return {**e, "value": _NONFINITE[v]}
    if isinstance(v, list) and any(isinstance(x, str) and x in _NONFINITE for x in v):
        return {**e, "value": [_NONFINITE.get(x, x) if isinstance(x, str) else x for x in v]}
    return e


_FIELD_TYPES = {"kernel": str, "origin": str, "seq": int, "pid": int, "epoch": int, "command_buffer": int,
                "function_constants": dict, "buffers": list, "bytes_args": list, "resources": list,
                "nil_buffers": list,
                "grid": (list, tuple), "threads_per_threadgroup": (list, tuple)}
_BINDING_TYPES = {"index": int, "length": int, "offset": int, "buffer_id": str,
                  "alloc_length": (int, type(None))}
_BINDING_KEYS = frozenset(f.name for f in fields(BufferBinding)) - {"extra"}
_DISPATCH_KEYS = frozenset(f.name for f in fields(Dispatch)) - {"extra"}


def load_jsonl(path: str, notes: list | None = None) -> list:
    """Load `Dispatch` objects from a recording JSONL file."""
    p = Path(path)
    if not p.is_file():
        return []
    out: list[Dispatch] = []
    with p.open("r", encoding="utf-8", errors="replace") as fh:
        for lineno, line in enumerate(fh, 1):
            s = line.strip()
            if not s:
                continue
            try:
                raw = json.loads(s)
            except ValueError as exc:
                if notes is not None:
                    notes.append(f"{p.name}:{lineno}: invalid JSON ({exc})")
                continue
            if not isinstance(raw, dict) or "kernel" not in raw:
                continue
            try:
                out.append(Dispatch.from_json(s))
            except (TypeError, ValueError) as exc:
                if notes is not None:
                    notes.append(f"{p.name}:{lineno}: skipped dispatch ({exc})")
    return out


# --------------------------------------------------------------------------- findings

# Finding kinds (stable identifiers):
KINDS = frozenset({
    "oob-read", "oob-write",              # access outside the bound buffer / alloca / tg memory
    "oob-tensor",                          # value read outside the bound tensor's storage but inside
                                           # its (larger) MTLBuffer reaches an observable use
    "oob-annotated",                       # the same outside a byte range the program declared
                                           # (airlean.client.extent); never CONFIRMED, preview-gated
    "uninit-read",                         # read of thread/threadgroup memory never written
    "race",                                # conflicting accesses not ordered by a barrier
    "barrier-divergence",                  # threads of a threadgroup wait at different barriers
    "int-overflow",                        # nsw/nuw/exact violated (LLVM poison) and the value is used
    "div-by-zero",                         # integer division/remainder by zero
    "misaligned",                          # access violates the alignment the IR claims
    "inactive-lane-read",                  # simd_shuffle/broadcast from a lane that is not active
    "undef-use",                           # undef/poison flows into address/branch/store
    "memcpy-overlap",                      # overlapping llvm.memcpy source and destination ranges
    "nonterminating",                      # step budget exhausted in a loop (suspected hang)
    "output-not-written",                  # spec'd output element never written
    "unwritten-output",                    # output buffer byte range left untouched under A/B/A/B differential
    "numeric",                             # result outside tolerance vs reference
    "nan-introduced",                      # NaN/Inf produced from finite inputs where the spec forbids
    "launch-limit",                        # launch exceeds a hardware limit (e.g. >2^32 threads per grid dimension)
    "occupancy-hang",                      # spin-wait on a threadgroup that may never be co-resident
    "atomic64-emulation",                  # 64-bit atomic emulated with two 32-bit words (torn updates)
    "float-cas-compare",                   # atomic<float> CAS loop decides success with a float compare (lost updates)
    "lint-lead",                           # static lead, never a bug by itself: a barrier in thread-dependent
                                           # control flow (airlean/air/lint.py; SUSPECT only)
    "stack-overflow",                      # recursion deeper than the pipeline's maxCallStackDepth (GPU validation)
    "gpu-validation",                      # GPU validation report the parser does not classify
    "unresolved-pointer",                  # access through a GPU address stored in memory that the
                                           # recording could not map to an MTLBuffer (SUSPECT only)
    "gpu-interp-mismatch",                 # GPU result differs from the AIR interpreter's exact
                                           # result for the same AIR (compiler/driver miscompile)
    "dispatch-race",                       # two GPU operations (dispatches, blits) conflict on a buffer
                                           # and no barrier / fence / event / host sync orders them
                                           # (airlean/hazard/)
    "gpu-error",                           # a command buffer failed on the GPU (status Error)
    "host-race",                           # the CPU touched a buffer of a command buffer still in
                                           # flight (guard mode, airlean/hazard/host.py)
    "unwritten-read",                      # a dispatch uses bytes of an MLX custom kernel's output
                                           # that the kernel never wrote (airlean/hazard/unwritten.py)
    "use-after-free",                      # a buffer freed while a pending command buffer uses it
                                           # (airlean/hazard/apicheck.py)
    "api-concurrent-use",                  # two threads inside one encoder's methods at once
    "precision-loss",                      # an operation loses significand bits on the recorded inputs
                                           # (shadow-precision mode, airlean/checks/precision.py; SUSPECT only)
    "infinite-loop",                       # a thread's state repeats in a loop: it never terminates
    "non-resident",                        # a buffer reached through a GPU address was not made resident
    "outside-view-read",                   # refilling bytes outside a tensor's view changed the output
    "layout-mismatch",                     # non-contiguous and contiguous inputs disagree on an exact op
    "kernel-build-failed",                 # Metal library/pipeline compilation failed and exited the program
    "kernel-identity-mismatch",            # dispatched pipeline source does not match custom/JIT kernel call
    "unsupported",                         # construct outside the modelled subset (not a bug)
})

# Confidence tiers. Only CONFIRMED and DEFINITE are reported as bugs by default.
CONFIRMED = "confirmed"   # observed on the real GPU (wrong output, validation fault, hang)
DEFINITE = "definite"     # concrete trace in the interpreter with host-realistic inputs;
                          # every value on the path is known (no generated/unknown data taint)
SUSPECT = "suspect"       # depends on generated/unknown data or on unmodelled behaviour


@dataclass
class Finding:
    kind: str
    tier: str
    kernel: str
    message: str
    line: int = 0                   # .ll line
    src: str = ""                   # source location if debug info known ("file.metal:123")
    thread: tuple[Any, ...] | None = None  # (tg_xyz, tid_xyz) of a witness thread
    other_thread: tuple[Any, ...] | None = None
    address: str | None = None   # e.g. "buffer(2)+0x1000 (len 4096)"
    dispatch_origin: str = ""
    details: dict[str, Any] = field(default_factory=dict)
    # Dispatch.key() of the launch that showed this finding (set by pipeline.tag_code); picks the
    # witness when findings merge. Not written to reports.
    witness: tuple[Any, ...] | None = field(default=None, compare=False, repr=False)
    # what a Lean rule decides an inter-dispatch finding's tier from (airlean.hazard.lean); not
    # written to reports
    obs: dict[str, Any] | None = field(default=None, compare=False, repr=False)

    def key(self) -> tuple[Any, ...]:
        """Identity of a finding, used wherever findings merge: same kind at the same IR line in
        the same kernel (same code)."""
        return (self.kind, self.kernel, self.line, (self.details or {}).get("code"))

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        del d["witness"], d["obs"]
        return d


_TIER_RANK = {CONFIRMED: 0, DEFINITE: 1, SUSPECT: 2}


def tier_rank(tier: str) -> int:
    """0 for CONFIRMED, 1 for DEFINITE, 2 for SUSPECT, 3 for anything else."""
    return _TIER_RANK.get(tier, 3)


def finding_order(f: Finding) -> tuple[Any, ...]:
    """Report order that does not depend on the order findings arrive in (worker completion
    order): strongest tier first, then the witness with the smallest dispatch key, findings
    without a witness last, then the message."""
    return (tier_rank(f.tier), f.witness is None, f.witness or (), f.message)
