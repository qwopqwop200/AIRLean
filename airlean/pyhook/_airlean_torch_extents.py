"""Tell the recorder which bytes of each MTLBuffer hold the PyTorch tensor bound there.

PyTorch's MPS caching allocator gives every storage its own MTLBuffer, rounded up (and reused
for smaller requests), so a kernel that reads past the end of a tensor still reads inside the
MTLBuffer: neither Metal shader validation nor the interpreter's whole-buffer model sees it
(docs/bugs.md K1, `embedding_bag` accepting index == num_weights). The storage's extent is the
missing fact, and only the host knows it.

`install()` (run by sitecustomize.py in this folder right after `import torch` in a recorded
process when MTLREC_TORCH_EXTENTS=1) pushes a TorchDispatchMode that, around every aten op:

  * before the op, registers the storage [0, nbytes) of every *read-only* MPS tensor argument
    with the recorder (`mtlrec_extent_push`); bindings of that MTLBuffer encoded during the op
    carry `extent` / `extent_src = "torch-input"`. A read-only argument stays alive and keeps
    its storage for the whole op, and an alive storage owns its MTLBuffer, so the extent is
    exact. Arguments the op may write (in-place, `out=`) are skipped -- the op may resize them,
    which moves the storage to a new MTLBuffer and frees the old one for reuse -- and so is any
    read-only argument that shares a storage with them.
  * after the op, reports the storages of its MPS results (`mtlrec_extent_out`); the loader
    attaches them to the bindings of the op's dispatches as `extent_src = "torch-output"`. They
    are used only to decide where a value lands (a result's buffer may have held a freed
    temporary earlier in the op), never as the extent of data that is read.

Kernels of `torch.mps.compile_shader` are launched outside the aten dispatcher, so the mode
never sees them: `_MetalKernel.__call__` is wrapped instead, and pushes the storage of every
tensor argument for the one dispatch the call encodes. Each argument is alive for the call and a
kernel cannot resize it, so here written arguments are exact too. `compile_shader` itself writes
the meta mark `airlean:kernel {"source", "file"}` (the Python file that called it, for
sources up to 256 KiB), so the reader can show a finding's line in that file.

After an op that encoded dispatches, the mode also writes where it was called:
the `airlean:at` mark of _airlean_site.py with the op (`aten.native_group_norm.default`) and the
path of the innermost module running it (`Net.encoder.3.norm`), found on the Python stack.
A `compile_shader` kernel call writes one with `op: "compile_shader"`. Once, at install, it
writes `airlean:lib {"torch": VERSION, "mode": BOOL}`; the reader gives that version to the
sites of aten ops, so findings in PyTorch's own kernels (a metallib passed as data) name it, and
notes in the coverage block when the mode was on.

Only the storage is used, never the view: a view may address any byte of its storage.
The mode declares `ignore_compile_internals()`, so torch.compile still compiles (an ordinary
mode on the stack makes Dynamo fall back to eager). Inductor's own Metal kernels go through
`compile_shader`, so they get the kernel-call extents.
Tensors without a real MPS storage (fake / meta / functional tensors during torch.compile
tracing, sparse, nested, CPU) are ignored.

An active dispatch mode is not fully invisible: inside __torch_dispatch__ PyTorch excludes the
Conjugate, Negative and ZeroTensor keys for every op the called kernel runs, so the mode lifts
that exclusion around each op (`_view_keys`; complex `linalg.pinv` was wrong without it).
What it cannot undo: with any dispatch mode on the stack PyTorch takes its "tensor subclass"
code paths in composite ops, so a few ops give other results or warnings under the mode.
MTLREC_TORCH_MODE=0 (`--no-torch-mode`) installs everything but the mode: aten ops then get no
extents and no Python lines, and PyTorch runs exactly as without the recorder.

No less intrusive mechanism gives the same data (checked on 2.15.0 and nightly 2.17): a
TorchFunctionMode keeps those ops as they are (it does not make `isTensorSubclassLike` true),
but sees only Python-level calls (`linear`, `Tensor.backward` as one call: no backward or other
C++-issued aten op) and has no schema to tell written arguments, whose storage may move; RecordFunction observers, which see every aten
op without changing dispatch, are registered only from C++ (`at::addGlobalCallback`), and the
Python profilers that use them buffer the whole run and report after the fact.

This file runs inside the recorded program, so it uses only the standard library and torch and
never imports airlean (the program may have modules of its own with airlean's names).
"""
from __future__ import annotations

import contextlib
import ctypes
import functools
import hashlib
import json
import os
import sys
import threading
import time
import weakref
import zipfile

_installed = None
_mode_cls = None
_thread_hook_installed = False
_tls = threading.local()
_op_lock = threading.Lock()
_op_active = 0
_op_overlap_gen = 0


def _op_enter() -> tuple[int, bool]:
    """Track concurrent PyTorch/Metal calls across threads so process-wide seq brackets
    cannot attribute another thread's dispatches to this call."""
    global _op_active, _op_overlap_gen
    depth = getattr(_tls, "op_depth", 0)
    _tls.op_depth = depth + 1
    with _op_lock:
        if depth == 0:
            _op_active += 1
            if _op_active > 1:
                _op_overlap_gen += 1
        return _op_overlap_gen, _op_active > 1


def _op_exit(gen0: int, was_concurrent: bool) -> bool:
    global _op_active
    depth = getattr(_tls, "op_depth", 1) - 1
    _tls.op_depth = max(0, depth)
    with _op_lock:
        overlapped = was_concurrent or (_op_overlap_gen != gen0) or (_op_active > 1)
        if depth == 0 and _op_active > 0:
            _op_active -= 1
        return overlapped
_MAX_SOURCE_BYTES = 1 << 18      # 256 KiB inline; larger sources emit hash + prefix metadata
_MAX_MARK_STR = 1 << 19          # max serialized mark string length
_PREFIX_BYTES = 4096


def _lib():
    lib = ctypes.CDLL(None)
    push = lib.mtlrec_extent_push
    push.argtypes = [ctypes.c_ulonglong, ctypes.c_ulonglong]
    push.restype = None
    pop = lib.mtlrec_extent_pop
    pop.argtypes = [ctypes.c_ulonglong]
    pop.restype = None
    seq = lib.mtlrec_seq
    seq.argtypes = []
    seq.restype = ctypes.c_long
    out = lib.mtlrec_extent_out
    out.argtypes = [ctypes.c_ulonglong, ctypes.c_ulonglong, ctypes.c_long]
    out.restype = None
    return push, pop, seq, out


def _mark():
    mark = ctypes.CDLL(None).mtlrec_mark
    mark.argtypes = [ctypes.c_char_p]
    mark.restype = None
    return mark


def _module_path(torch):
    """path(): 'Root.child.grandchild' of the innermost nn.Module whose call is on the Python
    stack (None: none is), named as in its parent's named_modules()."""
    call = torch.nn.Module._call_impl.__code__
    names: dict = {}        # (id(parent), id(child)) -> name of child in parent (a label only:
                            # an id reused after a module is freed may give an old name)

    def name(parent, child) -> str:
        k = (id(parent), id(child))
        n = names.get(k)
        if n is None:
            n = next((q for q, m in parent.named_modules() if m is child and q), type(child).__name__)
            names[k] = n
        return n

    def path():
        mods = []
        f = sys._getframe(2)
        while f is not None:
            if f.f_code is call:
                m = f.f_locals.get("self")
                if m is not None and (not mods or m is not mods[-1]):
                    mods.append(m)
            f = f.f_back
        if not mods:
            return None
        mods.reverse()
        return ".".join([type(mods[0]).__name__] + [name(a, b) for a, b in zip(mods, mods[1:])])
    return path


def _storage(torch, t):
    """(MTLBuffer pointer, nbytes) of an MPS tensor's storage, or None."""
    if type(t) is not torch.Tensor and not isinstance(t, torch.nn.Parameter):
        return None             # subclasses: FakeTensor, FunctionalTensor, DTensor, ...
    try:
        if t.device.type != "mps" or t.is_sparse or t.is_nested:
            return None
        st = t.untyped_storage()
        p = st.data_ptr()
        n = st.nbytes()
    except Exception:  # noqa: BLE001 - no real storage (meta, functional, ...)
        return None
    if not p:
        return None
    return int(p), int(n)


def _view_desc(t, nbytes: int):
    """View descriptor dict for a non-contiguous / offset / sub-storage MPS tensor, or None."""
    try:
        nel = int(t.numel())
        if nel > (1 << 20):
            return None
        isz = int(t.element_size())
        off = int(t.storage_offset()) * isz
        contig = bool(t.is_contiguous())
        if contig and off == 0 and nel * isz >= nbytes:
            return None
        return {
            "nbytes": nbytes,
            "offset": off,
            "shape": [int(s) for s in t.shape],
            "strides": [int(s) * isz for s in t.stride()],
            "itemsize": isz,
            "dtype": str(t.dtype).replace("torch.", ""),
        }
    except Exception:  # noqa: BLE001
        return None


def _emit_views(mark, lo: int, hi: int, read_views: dict, writes: set) -> None:
    if mark is None or hi <= lo or not read_views:
        return
    for p, vlist in read_views.items():
        if p in writes or not vlist:
            continue
        if any(v is None for v in vlist):
            continue
        try:
            payload = json.dumps({"lo": lo, "hi": hi, "buffer": f"0x{p:x}", "views": vlist},
                                 separators=(",", ":")).encode()
            mark(b"airlean:view " + payload)
        except Exception:  # noqa: BLE001
            pass


def _tensors(torch, v):
    if isinstance(v, torch.Tensor):
        yield v
    elif isinstance(v, (list, tuple)):
        for x in v:
            yield from _tensors(torch, x)
    elif isinstance(v, dict):
        for x in v.values():
            yield from _tensors(torch, x)


def _view_keys(torch):
    """A context manager that lifts the exclusion of the Conjugate, Negative and ZeroTensor
    dispatch keys while the mode runs an op. PyTorch excludes them inside __torch_dispatch__
    and the exclusion holds for every op a composite kernel calls, so a conjugate view made
    inside (U.mH() in complex linalg.pinv) was read as its plain data: wrong results only
    under the recorder. Without the API: no change (contextlib.nullcontext)."""
    C = torch._C
    try:
        keys = (C.DispatchKey.Conjugate, C.DispatchKey.Negative, C.DispatchKey.ZeroTensor)
        excluded, set_excluded = C._dispatch_tls_is_dispatch_key_excluded, C._dispatch_tls_set_dispatch_key_excluded
    except AttributeError:
        return contextlib.nullcontext

    @contextlib.contextmanager
    def lifted():
        was = [k for k in keys if excluded(k)]
        for k in was:
            set_excluded(k, False)
        try:
            yield
        finally:
            for k in was:
                set_excluded(k, True)
    return lifted


def install() -> bool:
    """Push the extent-reporting dispatch mode (once). Returns False if unavailable or turned
    off (MTLREC_TORCH_MODE=0); the `compile_shader` wrappers are installed either way."""
    global _installed
    if _installed is not None:
        return True
    import torch
    from torch.utils._python_dispatch import TorchDispatchMode
    try:
        push, pop, seq, out = _lib()
    except (OSError, AttributeError):
        return False            # recorder dylib not loaded

    site = sys.modules.get("_airlean_site")
    mark = _mark() if site is not None else None

    def lib_mark(mode: bool) -> bool:
        # the reader gives aten op sites this version (the owner of PyTorch's kernels), and the
        # coverage block says whether PyTorch ran under the mode
        if mark is not None:
            try:
                mark(b"airlean:lib " + json.dumps({"torch": str(torch.__version__), "mode": mode}).encode())
            except Exception:  # noqa: BLE001 - only the labels are lost
                pass
        return mode

    if site is not None:
        site.skip(os.path.dirname(os.path.abspath(torch.__file__)))
        module_path = _module_path(torch)
    _wrap_shader_kernels(torch, push, pop, seq, mark, site)
    try:
        _wrap_compile_shader(torch)
    except Exception:  # noqa: BLE001 - only the source lines are lost
        pass
    if os.environ.get("MTLREC_TORCH_MODE") == "0":
        return lib_mark(False)  # `--no-torch-mode`: aten ops get no extents and no lines
    has_ignore_compile = hasattr(TorchDispatchMode, "ignore_compile_internals")

    HOP = getattr(getattr(torch, "_ops", None), "HigherOrderOperator", None)
    tls_keys = _view_keys(torch)
    cpu_chk = (_CpuCrossCheck(torch, mark)
               if mark is not None and os.environ.get("MTLREC_CPU_CHECK", "1") != "0"
               else None)

    class _ExtentMode(TorchDispatchMode):
        # Higher-order operators (flex_attention, cond, while_loop, ...) reach a mode only if
        # it says it supports them; otherwise calling one eagerly under the recorder raises
        # NotImplementedError ("no rule registered for HigherOrderOperator ..."), so the
        # recorder would change the program. They pass through unchanged (the mode is popped
        # while __torch_dispatch__ runs, so the aten ops inside get no extents).
        supports_higher_order_operators = True

        @classmethod
        def ignore_compile_internals(cls) -> bool:
            # off while torch.compile traces and compiles, on while the compiled code runs:
            # an ordinary mode on the stack makes Dynamo skip every frame (eager fallback),
            # which would change what Inductor programs dispatch
            return True

        def __torch_dispatch__(self, func, types, args=(), kwargs=None):
            kwargs = kwargs or {}
            if getattr(_tls, "in_cpu_check", False) or (HOP is not None and isinstance(func, HOP)) or not hasattr(func, "_schema"):
                return func(*args, **kwargs)
            pushed = []
            read_views: dict = {}
            writes: set = set()
            s0 = -1
            gen0, was_conc = _op_enter()
            try:
                schema = func._schema
                reads = []
                for i, a in enumerate(schema.arguments):
                    if i < len(args) and not a.kwarg_only:
                        v = args[i]
                    elif a.name in kwargs:
                        v = kwargs[a.name]
                    else:
                        continue
                    w = a.alias_info is not None and a.alias_info.is_write
                    for t in _tensors(torch, v):
                        s = _storage(torch, t)
                        if s is None:
                            continue
                        if w:
                            writes.add(s[0])
                        else:
                            reads.append(s)
                            vd = _view_desc(t, s[1])
                            # Always record None for full-storage reads regardless of arg order
                            # so a full-storage arg before a partial view cancels view emission.
                            read_views.setdefault(s[0], []).append(vd)
                seen = set()
                for p, n in reads:
                    if p in writes or p in seen:
                        continue
                    seen.add(p)
                    push(p, n)
                    pushed.append(p)
                s0 = seq()
            except Exception:  # noqa: BLE001 - never change the program's behaviour:
                # no extents for this op
                try:
                    for p in pushed:
                        pop(p)
                except Exception:  # noqa: BLE001
                    pass
                pushed = []
                s0 = -1
            try:
                with tls_keys():
                    res = func(*args, **kwargs)
            finally:
                try:
                    for p in pushed:
                        pop(p)
                except Exception:  # noqa: BLE001
                    pass
                overlapped = _op_exit(gen0, was_conc)
            if s0 >= 0 and not overlapped:
                s1 = -1
                try:
                    s1 = seq()
                    if mark is not None and s1 > s0:
                        site.write(mark, s0, s1, op=str(func), module=module_path())
                        _emit_views(mark, s0, s1, read_views, writes)
                except Exception:  # noqa: BLE001
                    pass
                try:
                    flat = res if isinstance(res, (list, tuple)) else (res,)
                    done = set()
                    for t in flat:
                        for x in _tensors(torch, t):
                            s = _storage(torch, x)
                            if s is not None and s[0] not in done:
                                done.add(s[0])
                                out(s[0], s[1], s0)
                except Exception:  # noqa: BLE001
                    pass
                try:
                    if mark is not None and s1 > s0 and cpu_chk is not None and not writes:
                        cpu_chk.maybe_check(func, args, kwargs, res, s0, s1)
                except Exception:  # noqa: BLE001
                    pass
            return res

    global _mode_cls, _thread_hook_installed
    _mode_cls = _ExtentMode
    m = _ExtentMode()
    m.__enter__()
    _installed = m
    if not _thread_hook_installed:
        _orig_bootstrap = threading.Thread._bootstrap_inner

        def _bootstrap_with_mode(self):
            cls = _mode_cls
            if cls is not None and _installed is not False:
                with cls():
                    return _orig_bootstrap(self)
            return _orig_bootstrap(self)

        threading.Thread._bootstrap_inner = _bootstrap_with_mode
        _thread_hook_installed = True
    if not has_ignore_compile and hasattr(torch, "compile"):
        # On PyTorch < 2.9, exit the dispatch mode before torch.compile so Dynamo still compiles.
        _orig_compile = torch.compile

        def _compile_no_mode(*cargs, **ckwargs):
            global _installed
            if _installed is m:
                try:
                    m.__exit__(None, None, None)
                except Exception:  # noqa: BLE001
                    pass
                _installed = False
            return _orig_compile(*cargs, **ckwargs)
        torch.compile = functools.wraps(_orig_compile)(_compile_no_mode)
    return lib_mark(True)


_shader_lib_src: weakref.WeakKeyDictionary = weakref.WeakKeyDictionary()
_shader_kern_info: weakref.WeakKeyDictionary = weakref.WeakKeyDictionary()
_shader_getattr_wrapped = False


def _wrap_compile_shader(torch) -> None:
    """Write the `airlean:kernel` mark of every `torch.mps.compile_shader` call and track the
    source of each returned `_mps_ShaderLibrary` / `_mps_MetalKernel` for `airlean:kcall`."""
    global _shader_getattr_wrapped
    compile_shader = getattr(getattr(torch, "mps", None), "compile_shader", None)
    if compile_shader is None:
        return
    mark = _mark()

    lib_cls = getattr(torch._C, "_mps_ShaderLibrary", None)
    if lib_cls is not None and not _shader_getattr_wrapped:
        orig_getattr = lib_cls.__getattr__

        def _lib_getattr(self, name):
            kern = orig_getattr(self, name)
            try:
                src = _shader_lib_src.get(self)
                if src is not None:
                    _shader_kern_info[kern] = (str(name), src)
            except Exception:  # noqa: BLE001
                pass
            return kern

        lib_cls.__getattr__ = _lib_getattr
        _shader_getattr_wrapped = True

    def wrapped(*args, **kwargs):
        source = args[0] if args else kwargs.get("source")
        try:
            f = sys._getframe(1).f_code.co_filename
            if isinstance(source, str) and source and os.path.isfile(f):
                abs_f = os.path.abspath(f)
                rec = None
                if len(source) <= _MAX_SOURCE_BYTES:
                    cand = json.dumps({"source": source, "file": abs_f}, separators=(",", ":"))
                    if len("airlean:kernel ") + len(cand) <= _MAX_MARK_STR:
                        rec = cand
                if rec is None:
                    rec = json.dumps({
                        "source_sha256": hashlib.sha256(source.encode("utf-8", errors="replace")).hexdigest(),
                        "source_prefix": source[:_PREFIX_BYTES],
                        "source_len": len(source),
                        "truncated": True,
                        "file": abs_f,
                    }, separators=(",", ":"))
                mark(b"airlean:kernel " + rec.encode())
        except Exception:  # noqa: BLE001 - never change the program's behaviour
            pass
        lib = compile_shader(*args, **kwargs)
        try:
            if isinstance(source, str) and source:
                src_trunc = len(source) > _MAX_SOURCE_BYTES
                _shader_lib_src[lib] = {
                    "source": source[:_PREFIX_BYTES] if src_trunc else source,
                    "truncated": src_trunc,
                    "source_sha256": (
                        hashlib.sha256(source.encode("utf-8", errors="replace")).hexdigest()
                        if src_trunc else None
                    ),
                    "source_len": len(source),
                }
        except Exception:  # noqa: BLE001
            pass
        return lib
    torch.mps.compile_shader = functools.wraps(compile_shader)(wrapped)


def _wrap_shader_kernels(torch, push, pop, seq, mark, site) -> None:
    """Push the storage of every tensor argument of a `compile_shader` kernel call; write the
    call's line."""
    cls = getattr(torch._C, "_mps_MetalKernel", None)
    if cls is None:
        return
    call = cls.__call__

    def __call__(self, *args, **kwargs):
        pushed = []
        arg_views: dict = {}
        dup_ptrs: set = set()
        s0 = -1
        gen0, was_conc = _op_enter()
        try:
            s0 = seq()
            for v in (*args, *kwargs.values()):
                for t in _tensors(torch, v):
                    s = _storage(torch, t)
                    if s is not None:
                        push(*s)
                        if s[0] in pushed:
                            dup_ptrs.add(s[0])
                        pushed.append(s[0])
                        vd = _view_desc(t, s[1])
                        arg_views.setdefault(s[0], []).append(vd)
        except Exception:  # noqa: BLE001 - no extents for this call; what was pushed is popped
            pass
        try:
            return call(self, *args, **kwargs)
        finally:
            overlapped = _op_exit(gen0, was_conc)
            try:
                for p in pushed:
                    pop(p)
                s1 = seq() if mark is not None and s0 >= 0 else s0
                if s1 > s0:
                    if not overlapped:
                        if site is not None:
                            site.write(mark, s0, s1, op="compile_shader")
                        _emit_views(mark, s0, s1, arg_views, dup_ptrs)
                    kinfo = _shader_kern_info.get(self)
                    if kinfo is not None and mark is not None:
                        kname, ksrc_meta = kinfo
                        if isinstance(ksrc_meta, dict):
                            ksrc = ksrc_meta.get("source")
                            k_trunc = bool(ksrc_meta.get("truncated"))
                            k_sha = ksrc_meta.get("source_sha256")
                            k_len = ksrc_meta.get("source_len")
                        else:
                            ksrc = ksrc_meta
                            k_trunc = False
                            k_sha = None
                            k_len = len(ksrc) if isinstance(ksrc, str) else 0
                        kpayload = {
                            "api": "compile_shader",
                            "name": kname,
                            "source": ksrc,
                            "s0": int(s0),
                            "s1": int(s1),
                            "lazy": False,
                            **({"concurrent": True} if overlapped else {}),
                        }
                        if k_trunc:
                            kpayload["truncated"] = True
                            if k_sha:
                                kpayload["source_sha256"] = k_sha
                            if k_len is not None:
                                kpayload["source_len"] = k_len
                        krec = json.dumps(kpayload, separators=(",", ":"))
                        if len("airlean:kcall ") + len(krec) > _MAX_MARK_STR and isinstance(ksrc, str):
                            kpayload["source"] = ksrc[:_PREFIX_BYTES]
                            kpayload["truncated"] = True
                            kpayload["source_sha256"] = k_sha or hashlib.sha256(
                                ksrc.encode("utf-8", errors="replace")
                            ).hexdigest()
                            kpayload["source_len"] = k_len or len(ksrc)
                            krec = json.dumps(kpayload, separators=(",", ":"))
                        mark(b"airlean:kcall " + krec.encode())
            except Exception:  # noqa: BLE001
                pass
    cls.__call__ = __call__


def _json_scalar(v):
    if v is None or isinstance(v, (bool, int, float, str)):
        return v
    if isinstance(v, (list, tuple)):
        out = [_json_scalar(x) for x in v]
        return out if all(x is not _UNSER for x in out) else _UNSER
    return _UNSER


_UNSER = object()


class _CpuCrossCheck:
    """Bounded op-level CPU cross-check inside `_ExtentMode` (`MTLREC_CPU_CHECK`, default on).

    Re-runs deterministic read-only MPS aten ops that launched GPU kernels on PyTorch's CPU
    backend and emits `airlean:opdiff` marks (with a `.zip` tensor bundle next to the recording)
    on clear mismatches. Clean ops incur zero extra MPS dispatches.
    """

    MAX_OPS = 64
    MAX_ELEMS = 1 << 18
    MAX_TIME_S = 5.0
    SKIP_PREFIXES = (
        "aten.empty", "aten.new_empty", "aten.zeros", "aten.ones", "aten.full", "aten.arange",
        "aten.rand", "aten.randn", "aten.randint", "aten.normal", "aten.uniform", "aten.bernoulli",
        "aten.multinomial", "aten.dropout", "aten._fused_dropout", "aten.native_dropout",
        "aten.alpha_dropout", "aten.feature_dropout", "aten.feature_alpha_dropout",
        "aten.poisson", "aten._standard_gamma", "aten.binomial", "aten._sample_dirichlet",
        "aten._to_copy", "aten.copy", "aten.clone", "aten.detach", "aten.alias", "aten.view",
        "aten._unsafe_view", "aten.reshape", "aten.permute", "aten.transpose", "aten.t.",
        "aten.slice", "aten.select", "aten.expand", "aten.squeeze", "aten.unsqueeze",
        "aten.as_strided", "aten.contiguous", "aten.resize", "aten.set_", "aten.fill_",
        "aten.zero_", "aten.lift_fresh", "aten.pin_memory", "aten._local_scalar_dense",
        "aten.item", "aten.is_same_size",
    )

    def __init__(self, torch, mark):
        self.torch = torch
        self.mark = mark
        self.seen: set = set()
        self.checked = 0
        self.diff_n = 0
        self.spent = 0.0
        out = os.environ.get("MTLREC_OUT", "")
        self.bundle_dir = os.path.join(os.path.dirname(os.path.abspath(out)), "opcheck") if out else None
        self.run_id = f"{os.getpid()}-{time.time_ns()}"

    def _skip_op(self, name: str) -> bool:
        if any(name.startswith(p) for p in self.SKIP_PREFIXES):
            return True
        # Skip in-place ops ending with '_' before overload dot
        base = name.split(".")[1] if "." in name else name
        return base.endswith("_")

    def _to_cpu_arg(self, v, total: list):
        torch = self.torch
        if isinstance(v, torch.Tensor):
            if v.device.type != "mps" or v.is_sparse or v.is_nested:
                return v
            if v.is_complex():
                return _UNSER
            nel = int(v.numel())
            total[0] += nel
            if total[0] > self.MAX_ELEMS:
                return _UNSER
            return v.detach().to("cpu")
        if isinstance(v, (list, tuple)):
            xs = [self._to_cpu_arg(x, total) for x in v]
            if any(x is _UNSER for x in xs):
                return _UNSER
            return type(v)(xs)
        if isinstance(v, torch.device):
            return torch.device("cpu")
        return v

    def _run_cpu(self, name: str, func, c_args, c_kwargs):
        torch = self.torch
        if name == "aten._scaled_dot_product_attention_math_for_mps.default":
            # MPS-only SDPA aten op -> cross-check with CPU F.scaled_dot_product_attention
            q, k, v = c_args[0], c_args[1], c_args[2]
            mask = c_args[3] if len(c_args) > 3 else c_kwargs.get("attn_mask")
            drop = float(c_args[4]) if len(c_args) > 4 else float(c_kwargs.get("dropout_p", 0.0))
            if drop != 0.0:
                return None
            causal = bool(c_args[5]) if len(c_args) > 5 else bool(c_kwargs.get("is_causal", False))
            scale = c_kwargs.get("scale")
            if scale is None and len(c_args) > 7:
                scale = c_args[7]
            # Broadcast batch dims if needed so CPU matches PyTorch SDPA spec cleanly
            return (torch.nn.functional.scaled_dot_product_attention(
                q, k, v, attn_mask=mask, dropout_p=0.0, is_causal=causal, scale=scale),)
        return func(*c_args, **c_kwargs)

    def _compare(self, g, c):
        torch = self.torch
        if not isinstance(g, torch.Tensor) or not isinstance(c, torch.Tensor):
            return None
        if g.is_complex() or c.is_complex():
            return None
        g_cpu = g.detach().to("cpu")
        c_cpu = c.detach().to("cpu")
        if tuple(g_cpu.shape) != tuple(c_cpu.shape):
            return {
                "kind": "shape",
                "where": [],
                "gpu_val": str(tuple(g_cpu.shape)),
                "cpu_val": str(tuple(c_cpu.shape)),
                "n_bad": int(g_cpu.numel()),
                "n_total": int(c_cpu.numel()),
                "g_cpu": g_cpu,
                "c_cpu": c_cpu,
            }
        if g_cpu.numel() == 0 or g_cpu.numel() > self.MAX_ELEMS:
            return None
        dt = str(g_cpu.dtype).replace("torch.", "")
        if dt in ("bool", "int8", "int16", "int32", "int64", "uint8", "uint16", "uint32", "uint64"):
            diff = g_cpu != c_cpu
            if not bool(diff.any()):
                return None
            flat_idx = int(diff.reshape(-1).nonzero(as_tuple=False)[0].item())
            w = self._unravel(flat_idx, tuple(g_cpu.shape))
            return {
                "kind": "exact",
                "where": list(w),
                "gpu_val": int(g_cpu[w].item()),
                "cpu_val": int(c_cpu[w].item()),
                "n_bad": int(diff.sum().item()),
                "n_total": int(g_cpu.numel()),
                "g_cpu": g_cpu,
                "c_cpu": c_cpu,
            }
        if dt not in ("float32", "float16", "bfloat16"):
            return None
        gf = g_cpu.to(torch.float64)
        cf = c_cpu.to(torch.float64)
        gn, cn = torch.isnan(gf), torch.isnan(cf)
        gi, ci = torch.isinf(gf), torch.isinf(cf)
        special_bad = (gn != cn) | (gi != ci) | (gi & ci & (torch.sign(gf) != torch.sign(cf)))
        if bool(special_bad.any()):
            flat_idx = int(special_bad.reshape(-1).nonzero(as_tuple=False)[0].item())
            w = self._unravel(flat_idx, tuple(g_cpu.shape))
            return {
                "kind": "special",
                "where": list(w),
                "gpu_val": float(gf[w].item()),
                "cpu_val": float(cf[w].item()),
                "n_bad": int(special_bad.sum().item()),
                "n_total": int(g_cpu.numel()),
                "g_cpu": g_cpu,
                "c_cpu": c_cpu,
            }
        finite = (~gn) & (~gi) & (~cn) & (~ci)
        if not bool(finite.any()):
            return None
        abs_tol, rel_tol = (1e-3, 1e-2) if dt == "float32" else (2e-2, 5e-2)
        err = torch.where(finite, (gf - cf).abs(), torch.zeros_like(gf))
        tol = abs_tol + rel_tol * torch.where(finite, cf.abs(), torch.zeros_like(cf))
        bad = finite & (err > tol)
        if not bool(bad.any()):
            return None
        ratio = torch.where(bad, err / tol, torch.zeros_like(err))
        flat_idx = int(ratio.reshape(-1).argmax().item())
        w = self._unravel(flat_idx, tuple(g_cpu.shape))
        return {
            "kind": "value",
            "where": list(w),
            "gpu_val": float(gf[w].item()),
            "cpu_val": float(cf[w].item()),
            "max_abs": float(err.max().item()),
            "n_bad": int(bad.sum().item()),
            "n_total": int(g_cpu.numel()),
            "g_cpu": g_cpu,
            "c_cpu": c_cpu,
        }

    @staticmethod
    def _unravel(flat: int, shape: tuple) -> tuple:
        if not shape:
            return ()
        out = []
        for s in reversed(shape):
            out.append(flat % s)
            flat //= s
        return tuple(reversed(out))

    def _save_bundle(self, name: str, c_args, c_kwargs, cmp_info: dict, out_idx: int, reps: int) -> str | None:
        if not self.bundle_dir:
            return None
        torch = self.torch
        try:
            os.makedirs(self.bundle_dir, exist_ok=True)
            self.diff_n += 1
            path = os.path.join(self.bundle_dir, f"op-{self.run_id}-{self.diff_n}.zip")
            tensors: dict = {}

            def pack_tensor(key: str, t):
                tc = t.detach().to("cpu")
                st = tc.untyped_storage()
                # Copy only storage bytes if reasonable; else materialize contiguous
                if st.nbytes() <= 16 * 1024 * 1024:
                    raw = bytes(st)
                    desc = {
                        "__tensor__": key,
                        "dtype": str(tc.dtype).replace("torch.", ""),
                        "shape": [int(s) for s in tc.shape],
                        "strides": [int(s) for s in tc.stride()],
                        "offset": int(tc.storage_offset()),
                    }
                else:
                    cc = tc.contiguous()
                    raw = bytes(cc.untyped_storage())
                    desc = {
                        "__tensor__": key,
                        "dtype": str(cc.dtype).replace("torch.", ""),
                        "shape": [int(s) for s in cc.shape],
                        "strides": [int(s) for s in cc.stride()],
                        "offset": 0,
                    }
                tensors[key] = raw
                return desc

            def encode(v, prefix: str):
                if isinstance(v, torch.Tensor):
                    return pack_tensor(prefix, v)
                if isinstance(v, (list, tuple)):
                    return {"__seq__": [encode(x, f"{prefix}_{j}") for j, x in enumerate(v)]}
                s = _json_scalar(v)
                return None if s is _UNSER else s

            args_enc = [encode(a, f"a{i}") for i, a in enumerate(c_args)]
            kw_enc = {k: encode(v, f"k_{k}") for k, v in c_kwargs.items()}
            g_desc = pack_tensor("gpu_out", cmp_info["g_cpu"])
            c_desc = pack_tensor("cpu_out", cmp_info["c_cpu"])
            meta = {
                "op": name,
                "args": args_enc,
                "kwargs": kw_enc,
                "out_idx": out_idx,
                "kind": cmp_info["kind"],
                "where": cmp_info["where"],
                "gpu_out": g_desc,
                "cpu_out": c_desc,
                "reps": reps,
                "python": sys.executable,
            }
            with zipfile.ZipFile(path, "w", compression=zipfile.ZIP_STORED) as zf:
                zf.writestr("meta.json", json.dumps(meta))
                for k, raw in tensors.items():
                    zf.writestr(f"{k}.bin", raw)
            return path
        except Exception:  # noqa: BLE001
            return None

    def maybe_check(self, func, args, kwargs, res, s0: int, s1: int) -> None:
        if self.checked >= self.MAX_OPS or self.spent >= self.MAX_TIME_S:
            return
        name = str(func)
        if self._skip_op(name):
            return
        try:
            if any("Generator" in str(a.type) for a in func._schema.arguments):
                return
        except Exception:  # noqa: BLE001
            pass
        torch = self.torch
        # Build signature from op name and tensor shapes/dtypes (including nested lists/tuples and kwargs)
        sig_parts = [name]
        has_mps = False
        for t in _tensors(torch, args):
            if t.device.type == "mps":
                has_mps = True
            sig_parts.append(f"{tuple(t.shape)}:{t.dtype}:{t.is_contiguous()}")
        for k in sorted(kwargs):
            for t in _tensors(torch, kwargs[k]):
                if t.device.type == "mps":
                    has_mps = True
                sig_parts.append(f"{k}={tuple(t.shape)}:{t.dtype}:{t.is_contiguous()}")
        if not has_mps:
            return
        sig = tuple(sig_parts)
        if sig in self.seen:
            return
        self.seen.add(sig)
        t0 = time.monotonic()
        _tls.in_cpu_check = True
        try:
            total = [0]
            c_args = tuple(self._to_cpu_arg(a, total) for a in args)
            if any(a is _UNSER for a in c_args):
                return
            c_kwargs = {k: self._to_cpu_arg(v, total) for k, v in kwargs.items()}
            if any(v is _UNSER for v in c_kwargs.values()):
                return
            self.checked += 1
            with torch.no_grad():
                c_res = self._run_cpu(name, func, c_args, c_kwargs)
            if c_res is None:
                return
            g_list = res if isinstance(res, (list, tuple)) else (res,)
            c_list = c_res if isinstance(c_res, (list, tuple)) else (c_res,)
            for out_idx, (gt, ct) in enumerate(zip(g_list, c_list)):
                cmp_info = self._compare(gt, ct)
                if cmp_info is None:
                    continue
                # Determinism check: 2 extra GPU runs (total 3/3) only when mismatch seen
                reps = 1
                g0_cpu = cmp_info["g_cpu"]
                for _ in range(2):
                    with torch.no_grad():
                        r_rep = func(*args, **kwargs)
                    rl = r_rep if isinstance(r_rep, (list, tuple)) else (r_rep,)
                    if out_idx < len(rl) and isinstance(rl[out_idx], torch.Tensor):
                        gr = rl[out_idx].detach().to("cpu")
                        if tuple(gr.shape) == tuple(g0_cpu.shape):
                            if gr.dtype.is_floating_point:
                                eq = bool(((gr == g0_cpu) | (torch.isnan(gr) & torch.isnan(g0_cpu))).all())
                            else:
                                eq = bool(torch.equal(gr, g0_cpu))
                            if eq:
                                reps += 1
                in_dt = next((str(a.dtype).replace("torch.", "") for a in args
                              if isinstance(a, torch.Tensor) and a.device.type == "mps"), "")
                out_dt = str(g0_cpu.dtype).replace("torch.", "")
                bundle = self._save_bundle(name, c_args, c_kwargs, cmp_info, out_idx, reps)
                rec = {
                    "op": name,
                    "lo": s0,
                    "hi": s1,
                    "out_idx": out_idx,
                    "kind": cmp_info["kind"],
                    "dtype": in_dt,
                    "out_dtype": out_dt,
                    "where": cmp_info["where"],
                    "gpu_val": cmp_info["gpu_val"],
                    "cpu_val": cmp_info["cpu_val"],
                    "n_bad": cmp_info["n_bad"],
                    "n_total": cmp_info["n_total"],
                    "reps": reps,
                    "bundle": bundle,
                }
                if "max_abs" in cmp_info:
                    rec["max_abs"] = cmp_info["max_abs"]
                self.mark(b"airlean:opdiff " + json.dumps(rec, separators=(",", ":")).encode())
                break
        except Exception:  # noqa: BLE001 - CPU unsupported or error: never affect program
            pass
        finally:
            _tls.in_cpu_check = False
            self.spent += time.monotonic() - t0


def install_safely() -> None:
    try:
        install()
    except Exception as e:  # noqa: BLE001
        sys.stderr.write(f"[mtlrec] torch extents disabled: {type(e).__name__}: {e}\n")
