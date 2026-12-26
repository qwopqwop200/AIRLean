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
import math
import os
import sys
import threading
import time
import weakref
import zipfile

_installed = None
_install_lock = threading.Lock()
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
    with _op_lock:
        if depth == 0:
            _op_active += 1
            if _op_active > 1:
                _op_overlap_gen += 1
        _tls.op_depth = depth + 1
        return _op_overlap_gen, _op_active > 1


def _op_is_overlapped(gen0: int, was_concurrent: bool) -> bool:
    with _op_lock:
        return was_concurrent or (_op_overlap_gen != gen0) or (_op_active > 1)


def _op_exit(gen0: int, was_concurrent: bool) -> bool:
    global _op_active
    with _op_lock:
        depth = getattr(_tls, "op_depth", 1) - 1
        _tls.op_depth = max(0, depth)
        overlapped = was_concurrent or (_op_overlap_gen != gen0) or (_op_active > 1)
        if depth == 0 and _op_active > 0:
            _op_active -= 1
        return overlapped


def _pause_resume():
    try:
        lib = ctypes.CDLL(None)
        for fn in (lib.mtlrec_pause, lib.mtlrec_resume):
            fn.argtypes, fn.restype = [], None
        return lib.mtlrec_pause, lib.mtlrec_resume
    except (OSError, AttributeError):
        return (lambda: None), (lambda: None)


def _pop_all(pop, pushed) -> None:
    with contextlib.suppress(Exception):
        for p in pushed:
            pop(p)


def _unwind_mode(pd, tm, *, use_pop: bool = True) -> bool:
    get_m, pop_m = pd._get_current_dispatch_mode, getattr(pd, "_pop_mode", None)
    push_m = getattr(pd, "_push_mode", None)
    saved, found = [], False
    try:
        while (cur := get_m()) is not None:
            if cur is tm:
                pop_m() if (pop_m is not None and use_pop) else cur.__exit__(None, None, None)
                found = True
                break
            pop_m() if pop_m is not None else cur.__exit__(None, None, None)
            saved.append(cur)
    finally:
        for cur in reversed(saved):
            push_m(cur) if push_m is not None else cur.__enter__()
    return found


_MAX_SOURCE_BYTES, _MAX_MARK_STR, _PREFIX_BYTES = 1 << 18, 1 << 19, 4096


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
        try:
            f = sys._getframe(2)
        except ValueError:
            return None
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
    if type(t) not in (torch.Tensor, torch.nn.Parameter):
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
    global _installed, _mode_cls, _thread_hook_installed
    with _install_lock:
        if _installed is not None:
            return bool(_installed)
        import torch
        from torch.utils._python_dispatch import TorchDispatchMode
        if (prev := getattr(torch, "_airlean_torch_installed", None)) is not None:
            _installed = prev
            return bool(prev)
        try:
            push, pop, seq, out = _lib()
        except (OSError, AttributeError):
            return False            # recorder dylib not loaded

        site = sys.modules.get("_airlean_site")
        mark = _mark() if site is not None else None

        def lib_mark(mode: bool) -> bool:
            if mark is not None:
                with contextlib.suppress(Exception):
                    mark(b"airlean:lib " + json.dumps({"torch": str(torch.__version__), "mode": mode}).encode())
            return mode

        if site is not None:
            site.skip(os.path.dirname(os.path.abspath(torch.__file__)))
            module_path = _module_path(torch)
        _wrap_shader_kernels(torch, push, pop, seq, mark, site)
        with contextlib.suppress(Exception):
            _wrap_compile_shader(torch)
        if os.environ.get("MTLREC_TORCH_MODE") == "0":
            _installed = False
            with contextlib.suppress(Exception):
                torch._airlean_torch_installed = False
            return lib_mark(False)
        has_ignore_compile = hasattr(TorchDispatchMode, "ignore_compile_internals")
        HOP = getattr(getattr(torch, "_ops", None), "HigherOrderOperator", None)
        tls_keys = _view_keys(torch)
        cpu_chk = (
            _CpuCrossCheck(torch, mark)
            if mark is not None and os.environ.get("MTLREC_CPU_CHECK", "1") != "0" else None
        )

        class _ExtentMode(TorchDispatchMode):
            supports_higher_order_operators = True

            @classmethod
            def ignore_compile_internals(cls) -> bool:
                return True

            def __torch_dispatch__(self, func, types, args=(), kwargs=None):
                kwargs = kwargs or {}
                if (
                    getattr(_tls, "in_cpu_check", False)
                    or (HOP is not None and isinstance(func, HOP))
                    or not hasattr(func, "_schema")
                ):
                    gen0, was_conc = _op_enter()
                    try:
                        with tls_keys():
                            return func(*args, **kwargs)
                    finally:
                        _op_exit(gen0, was_conc)
                pushed, read_views, writes = [], {}, set()
                has_write, s0, s1, ok, overlapped, res = False, -1, -1, False, True, None
                gen0, was_conc = _op_enter()
                try:
                    try:
                        reads = []
                        for i, a in enumerate(func._schema.arguments):
                            if i < len(args) and not a.kwarg_only:
                                v = args[i]
                            elif a.name in kwargs:
                                v = kwargs[a.name]
                            else:
                                continue
                            w = a.alias_info is not None and a.alias_info.is_write
                            has_write |= w
                            for t in _tensors(torch, v):
                                if (s := _storage(torch, t)) is None:
                                    continue
                                if w:
                                    writes.add(s[0])
                                else:
                                    reads.append(s)
                                    read_views.setdefault(s[0], []).append(_view_desc(t, s[1]))
                        max_reads: dict[int, int] = {}
                        for p, n in reads:
                            if p not in writes and n > max_reads.get(p, -1):
                                max_reads[p] = n
                        for p, n in max_reads.items():
                            push(p, n)
                            pushed.append(p)
                        s0 = seq()
                    except Exception:  # noqa: BLE001
                        _pop_all(pop, pushed)
                        pushed, read_views, s0 = [], {}, -1
                    with tls_keys():
                        res = func(*args, **kwargs)
                        ok = True
                finally:
                    _pop_all(pop, pushed)
                    if ok and s0 >= 0:
                        with contextlib.suppress(Exception):
                            s1 = seq()
                            if s1 > s0 and not _op_is_overlapped(gen0, was_conc):
                                max_out: dict[int, int] = {}
                                for t in (res if isinstance(res, (list, tuple)) else (res,)):
                                    for x in _tensors(torch, t):
                                        if (s := _storage(torch, x)) is not None and s[1] > max_out.get(s[0], -1):
                                            max_out[s[0]] = s[1]
                                for p, n in max_out.items():
                                    out(p, n, s0)
                    overlapped = _op_exit(gen0, was_conc)
                if ok and s1 > s0 >= 0 and not overlapped and mark is not None:
                    with contextlib.suppress(Exception):
                        site.write(mark, s0, s1, op=str(func), module=module_path())
                        _emit_views(mark, s0, s1, read_views, writes)
                    if cpu_chk is not None and not has_write and not writes:
                        with contextlib.suppress(Exception):
                            cpu_chk.maybe_check(func, args, kwargs, res, s0, s1)
                return res

        _mode_cls = _ExtentMode
        m = _ExtentMode()
        m.__enter__()
        _tls.mode = _installed = m
        with contextlib.suppress(Exception):
            torch._airlean_torch_installed = m
        if not _thread_hook_installed:
            import torch.utils._python_dispatch as _pd

            _push_mode, _pop_mode = getattr(_pd, "_push_mode", None), getattr(_pd, "_pop_mode", None)
            _use_tls = None not in (_push_mode, _pop_mode, getattr(_pd, "_get_current_dispatch_mode", None))
            _orig_bootstrap = threading.Thread._bootstrap_inner

            def _bootstrap_with_mode(self):
                cls = _mode_cls
                with _install_lock:
                    active = _installed is not False
                if cls is not None and active:
                    tm = cls()
                    _push_mode(tm) if _use_tls else tm.__enter__()
                    _tls.mode = tm
                    try:
                        return _orig_bootstrap(self)
                    finally:
                        if getattr(_tls, "mode", None) is tm:
                            _tls.mode = None
                            with contextlib.suppress(Exception):
                                _unwind_mode(_pd, tm, use_pop=True) if _use_tls else tm.__exit__(None, None, None)
                return _orig_bootstrap(self)

            threading.Thread._bootstrap_inner = _bootstrap_with_mode
            _thread_hook_installed = True
        if not has_ignore_compile and hasattr(torch, "compile"):
            _orig_compile = torch.compile

            def _compile_no_mode(*cargs, **ckwargs):
                global _installed
                with _install_lock:
                    _installed = False
                if (tm := getattr(_tls, "mode", None)) is not None:
                    with contextlib.suppress(Exception):
                        import torch.utils._python_dispatch as _pd
                        if _unwind_mode(_pd, tm, use_pop=threading.current_thread() is not threading.main_thread()):
                            _tls.mode = None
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
    if compile_shader is None or getattr(compile_shader, "_airlean_wrapped", False):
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
    wrapped_fn = functools.wraps(compile_shader)(wrapped)
    wrapped_fn._airlean_wrapped = True  # type: ignore[attr-defined]
    torch.mps.compile_shader = wrapped_fn


def _wrap_shader_kernels(torch, push, pop, seq, mark, site) -> None:
    """Push the storage of every tensor argument of a `compile_shader` kernel call; write the
    call's line."""
    cls = getattr(torch._C, "_mps_MetalKernel", None)
    if cls is None:
        return
    call = cls.__call__
    if getattr(call, "_airlean_wrapped", False):
        return

    def __call__(self, *args, **kwargs):
        pushed, arg_views, dup_ptrs, s0, s1, overlapped = [], {}, set(), -1, -1, True
        gen0, was_conc = _op_enter()
        try:
            try:
                s0 = seq()
                for v in (*args, *kwargs.values()):
                    for t in _tensors(torch, v):
                        if (s := _storage(torch, t)) is not None:
                            push(*s)
                            if s[0] in pushed:
                                dup_ptrs.add(s[0])
                            pushed.append(s[0])
                            arg_views.setdefault(s[0], []).append(_view_desc(t, s[1]))
            except Exception:  # noqa: BLE001
                _pop_all(pop, pushed)
                pushed, arg_views, dup_ptrs, s0 = [], {}, set(), -1
            return call(self, *args, **kwargs)
        finally:
            _pop_all(pop, pushed)
            try:
                s1 = seq() if mark is not None and s0 >= 0 else s0
            except Exception:  # noqa: BLE001
                s1 = s0
            overlapped = _op_exit(gen0, was_conc)
            with contextlib.suppress(Exception):
                if s1 > s0 >= 0:
                    if not overlapped:
                        if site is not None:
                            site.write(mark, s0, s1, op="compile_shader")
                        _emit_views(mark, s0, s1, arg_views, dup_ptrs)
                    if (kinfo := _shader_kern_info.get(self)) is not None and mark is not None:
                        kname, km = kinfo
                        is_d = isinstance(km, dict)
                        ksrc, k_trunc = (km.get("source"), bool(km.get("truncated"))) if is_d else (km, False)
                        k_sha = km.get("source_sha256") if is_d else None
                        k_len = km.get("source_len") if is_d else (len(ksrc) if isinstance(ksrc, str) else 0)
                        kpayload = {
                            "api": "compile_shader", "name": kname, "source": ksrc,
                            "s0": int(s0), "s1": int(s1), "lazy": False,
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
                            sha = k_sha or hashlib.sha256(ksrc.encode("utf-8", errors="replace")).hexdigest()
                            kpayload.update(
                                source=ksrc[:_PREFIX_BYTES], truncated=True,
                                source_sha256=sha, source_len=k_len or len(ksrc),
                            )
                            krec = json.dumps(kpayload, separators=(",", ":"))
                        mark(b"airlean:kcall " + krec.encode())
    __call__._airlean_wrapped = True  # type: ignore[attr-defined]
    cls.__call__ = __call__


def _json_scalar(v):
    if isinstance(v, float) and not math.isfinite(v):
        return "nan" if math.isnan(v) else ("inf" if v > 0 else "-inf")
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
        "aten.item", "aten.is_same_size", "aten.scatter.", "aten.scatter_reduce.",
    )
    TIE_INDEX_PREFIXES = (
        "aten.topk.", "aten.kthvalue.", "aten.mode.", "aten.median.", "aten.nanmedian.",
    )

    def __init__(self, torch, mark):
        self.torch = torch
        self.mark = mark
        self._pause, self._resume = _pause_resume()
        self.tls_keys = _view_keys(torch)
        self._lock = threading.Lock()
        self.seen: set = set()
        self.checked = 0
        self.diff_n = 0
        self.spent = 0.0
        out = os.environ.get("MTLREC_OUT", "")
        self.bundle_dir = os.path.join(os.path.dirname(os.path.abspath(out)), "opcheck") if out else None
        self.run_id = f"{os.getpid()}-{time.time_ns()}"

    @staticmethod
    def _arg_val(func, args, kwargs, arg_name: str, default=None):
        if arg_name in kwargs:
            return kwargs[arg_name]
        with contextlib.suppress(Exception):
            for i, a in enumerate(func._schema.arguments):
                if a.name == arg_name:
                    return args[i] if i < len(args) and not a.kwarg_only else default
        return default

    def _skip_op(self, name: str, func=None, args=(), kwargs=None) -> bool:
        base = name.split(".")[1] if "." in name else name
        if any(name.startswith(p) for p in self.SKIP_PREFIXES) or base.endswith("_"):
            return True
        if func is None:
            return False
        kw = kwargs or {}
        return (
            (name.startswith("aten.index_put.") and not bool(self._arg_val(func, args, kw, "accumulate", False)))
            or (
                name.startswith(("aten._unique", "aten.unique_consecutive"))
                and not bool(self._arg_val(func, args, kw, "sorted", True))
            )
            or (name.startswith("aten.argsort.") and not bool(self._arg_val(func, args, kw, "stable", False)))
        )

    def _skip_output_idx(self, name: str, func, args, kwargs, out_idx: int) -> bool:
        return out_idx == 1 and (
            name.startswith(self.TIE_INDEX_PREFIXES)
            or (name.startswith("aten.sort.") and not bool(self._arg_val(func, args, kwargs, "stable", False)))
        )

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
        if g_cpu.dtype != c_cpu.dtype:
            return {
                "kind": "dtype", "where": [], "gpu_val": str(g_cpu.dtype).replace("torch.", ""),
                "cpu_val": str(c_cpu.dtype).replace("torch.", ""), "n_bad": int(g_cpu.numel()),
                "n_total": int(c_cpu.numel()), "g_cpu": g_cpu, "c_cpu": c_cpu,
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

    @staticmethod
    def _storage_bytes(st) -> bytes:
        return ctypes.string_at(st.data_ptr(), n) if (n := int(st.nbytes())) else b""

    def _save_bundle(self, name: str, raw_args, raw_kwargs, cmp_info: dict, out_idx: int, reps: int) -> str | None:
        out = os.environ.get("MTLREC_OUT", "")
        bdir = os.path.join(os.path.dirname(os.path.abspath(out)), "opcheck") if out else self.bundle_dir
        if not bdir:
            return None
        torch, tmp_path = self.torch, None
        try:
            os.makedirs(bdir, exist_ok=True)
            with self._lock:
                self.diff_n += 1
                diff_idx = self.diff_n
            pid = os.getpid()
            path = os.path.join(bdir, f"op-{pid}-{self.run_id}-{diff_idx}.zip")
            tmp_path = f"{path}.{pid}.{threading.get_ident()}.tmp"
            tensors: dict[str, bytes] = {}
            t_counter = [0]

            def pack_tensor(key: str | None, t):
                if key is None:
                    key, t_counter[0] = f"t{t_counter[0]}", t_counter[0] + 1
                td = t.detach()
                if getattr(td, "_is_zerotensor", lambda: False)():
                    td = td.clone()
                st, isz = td.untyped_storage(), int(td.element_size())
                nbytes = int(st.nbytes())
                can_raw = (
                    nbytes <= 16 * 1024 * 1024 and not td.is_neg() and not td.is_conj()
                    and (isz <= 1 or nbytes % isz == 0)
                )
                if can_raw:
                    src, raw = td, self._storage_bytes(st.cpu())
                else:
                    src = td.to("cpu").clone(memory_format=torch.contiguous_format)
                    raw = self._storage_bytes(src.untyped_storage())
                tensors[key] = raw
                return {
                    "__tensor__": key, "dtype": str(src.dtype).replace("torch.", ""),
                    "shape": [int(s) for s in src.shape], "strides": [int(s) for s in src.stride()],
                    "offset": int(src.storage_offset()),
                }

            def encode(v):
                if isinstance(v, torch.Tensor):
                    return pack_tensor(None, v)
                for cls, tag, strip in (
                    (torch.dtype, "__dtype__", True), (torch.device, "__device__", False),
                    (torch.memory_format, "__memory_format__", True), (torch.layout, "__layout__", True),
                ):
                    if isinstance(v, cls):
                        return {tag: str(v).replace("torch.", "") if strip else str(v)}
                if isinstance(v, float) and not math.isfinite(v):
                    return {"__float__": "nan" if math.isnan(v) else ("inf" if v > 0 else "-inf")}
                if isinstance(v, (list, tuple)):
                    xs = [encode(x) for x in v]
                    return _UNSER if any(x is _UNSER for x in xs) else {"__seq__": xs}
                return _json_scalar(v)

            args_enc = [encode(a) for a in raw_args]
            kw_enc = {k: encode(v) for k, v in raw_kwargs.items()}
            if any(a is _UNSER for a in args_enc) or any(v is _UNSER for v in kw_enc.values()):
                return None
            meta = {
                "op": name, "args": args_enc, "kwargs": kw_enc, "out_idx": out_idx,
                "kind": cmp_info["kind"], "where": cmp_info["where"],
                "gpu_out": pack_tensor("gpu_out", cmp_info["g_cpu"]),
                "cpu_out": pack_tensor("cpu_out", cmp_info["c_cpu"]),
                "reps": reps, "python": sys.executable,
            }
            with zipfile.ZipFile(tmp_path, "w", compression=zipfile.ZIP_STORED) as zf:
                zf.writestr("meta.json", json.dumps(meta, allow_nan=False))
                for k, raw in tensors.items():
                    zf.writestr(f"{k}.bin", raw)
            os.replace(tmp_path, path)
            tmp_path = None
            return path
        except Exception:  # noqa: BLE001
            if tmp_path is not None:
                with contextlib.suppress(OSError):
                    os.unlink(tmp_path)
            return None

    def maybe_check(self, func, args, kwargs, res, s0: int, s1: int) -> None:
        with self._lock:
            if self.checked >= self.MAX_OPS or self.spent >= self.MAX_TIME_S:
                return
        name = str(func)
        if self._skip_op(name, func, args, kwargs):
            return
        with contextlib.suppress(Exception):
            if any(
                "Generator" in str(a.type) or (a.alias_info is not None and a.alias_info.is_write)
                for a in func._schema.arguments
            ):
                return
        torch = self.torch
        sig_parts, has_mps = [name], False
        for t in _tensors(torch, args):
            has_mps |= t.device.type == "mps"
            sig_parts.append(f"{tuple(t.shape)}:{t.dtype}:{t.is_contiguous()}")
        for k in sorted(kwargs):
            for t in _tensors(torch, kwargs[k]):
                has_mps |= t.device.type == "mps"
                sig_parts.append(f"{k}={tuple(t.shape)}:{t.dtype}:{t.is_contiguous()}")
        if not has_mps:
            return
        sig = tuple(sig_parts)
        with self._lock:
            if self.checked >= self.MAX_OPS or self.spent >= self.MAX_TIME_S or sig in self.seen:
                return
            self.seen.add(sig)
        t0, pending_mark = time.monotonic(), None
        _tls.in_cpu_check = True
        try:
            with contextlib.suppress(Exception):
                torch.mps.synchronize()
            g_chk, c_chk = _op_enter()
            self._pause()
            try:
                with self.tls_keys():
                    total = [0]
                    c_args = tuple(self._to_cpu_arg(a, total) for a in args)
                    c_kwargs = {k: self._to_cpu_arg(v, total) for k, v in kwargs.items()}
                    if any(a is _UNSER for a in c_args) or any(v is _UNSER for v in c_kwargs.values()):
                        return
                    with self._lock:
                        if self.checked >= self.MAX_OPS:
                            return
                        self.checked += 1
                    with torch.no_grad():
                        c_res = self._run_cpu(name, func, c_args, c_kwargs)
                    if c_res is None:
                        return
                    g_list = res if isinstance(res, (list, tuple)) else (res,)
                    c_list = c_res if isinstance(c_res, (list, tuple)) else (c_res,)
                    for out_idx, (gt, ct) in enumerate(zip(g_list, c_list)):
                        if self._skip_output_idx(name, func, args, kwargs, out_idx):
                            continue
                        if (cmp_info := self._compare(gt, ct)) is None:
                            continue
                        reps, g0_cpu = 1, cmp_info["g_cpu"]
                        for _ in range(2):
                            with torch.no_grad():
                                r_rep = func(*args, **kwargs)
                            rl = r_rep if isinstance(r_rep, (list, tuple)) else (r_rep,)
                            if out_idx < len(rl) and isinstance(rl[out_idx], torch.Tensor):
                                gr = rl[out_idx].detach().to("cpu")
                                if tuple(gr.shape) == tuple(g0_cpu.shape) and gr.dtype == g0_cpu.dtype:
                                    eq = (
                                        ((gr == g0_cpu) | (torch.isnan(gr) & torch.isnan(g0_cpu))).all()
                                        if gr.dtype.is_floating_point else torch.equal(gr, g0_cpu)
                                    )
                                    reps += int(bool(eq))
                        in_dt = next(
                            (str(t.dtype).replace("torch.", "") for t in _tensors(torch, (args, kwargs))
                             if t.device.type == "mps"),
                            "",
                        )
                        rec = {
                            "op": name, "lo": s0, "hi": s1, "out_idx": out_idx, "kind": cmp_info["kind"],
                            "dtype": in_dt, "out_dtype": str(g0_cpu.dtype).replace("torch.", ""),
                            "where": cmp_info["where"], "gpu_val": _json_scalar(cmp_info["gpu_val"]),
                            "cpu_val": _json_scalar(cmp_info["cpu_val"]), "n_bad": cmp_info["n_bad"],
                            "n_total": cmp_info["n_total"], "reps": reps,
                            "bundle": self._save_bundle(name, args, kwargs, cmp_info, out_idx, reps),
                            **({"max_abs": _json_scalar(cmp_info["max_abs"])} if "max_abs" in cmp_info else {}),
                        }
                        payload = json.dumps(rec, separators=(",", ":"), allow_nan=False).encode()
                        pending_mark = b"airlean:opdiff " + payload
                        break
            finally:
                with contextlib.suppress(Exception):
                    torch.mps.synchronize()
                self._resume()
                _op_exit(g_chk, c_chk)
            if pending_mark is not None:
                self.mark(pending_mark)
        except Exception:  # noqa: BLE001
            pass
        finally:
            _tls.in_cpu_check = False
            with self._lock:
                self.spent += time.monotonic() - t0


def install_safely() -> None:
    try:
        install()
    except Exception as e:  # noqa: BLE001
        sys.stderr.write(f"[mtlrec] torch extents disabled: {type(e).__name__}: {e}\n")
