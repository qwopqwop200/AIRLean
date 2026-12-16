"""Tell the recorder which bytes of each MTLBuffer hold the PyTorch tensor bound there.

PyTorch's MPS caching allocator gives every storage its own MTLBuffer, rounded up (and reused
for smaller requests), so a kernel that reads past the end of a tensor still reads inside the
MTLBuffer: neither Metal shader validation nor the interpreter's whole-buffer model sees it
(BUGS.md K1, `embedding_bag` accepting index == num_weights). The storage's extent is the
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
sources up to 16 KiB), so the reader can show a finding's line in that file.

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
import json
import os
import sys

_installed = None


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
            if isinstance(x, torch.Tensor):
                yield x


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
            if (HOP is not None and isinstance(func, HOP)) or not hasattr(func, "_schema"):
                return func(*args, **kwargs)
            pushed = []
            read_views: dict = {}
            writes: set = set()
            s0 = -1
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
                            if vd is not None:
                                read_views.setdefault(s[0], []).append(vd)
                            elif s[0] in read_views:
                                read_views[s[0]].append(None)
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
            if s0 >= 0:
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
            return res

    m = _ExtentMode()
    m.__enter__()
    _installed = m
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


def _wrap_compile_shader(torch) -> None:
    """Write the `airlean:kernel` mark of every `torch.mps.compile_shader` call."""
    compile_shader = getattr(getattr(torch, "mps", None), "compile_shader", None)
    if compile_shader is None:
        return
    mark = _mark()

    def wrapped(*args, **kwargs):
        try:
            source = args[0] if args else kwargs.get("source")
            f = sys._getframe(1).f_code.co_filename
            if isinstance(source, str) and len(source) <= 1 << 14 and os.path.isfile(f):
                rec = json.dumps({"source": source, "file": os.path.abspath(f)}, separators=(",", ":"))
                mark(b"airlean:kernel " + rec.encode())
        except Exception:  # noqa: BLE001 - never change the program's behaviour
            pass
        return compile_shader(*args, **kwargs)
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
        try:
            s0 = seq()
            for v in args:
                for t in _tensors(torch, v):
                    s = _storage(torch, t)
                    if s is not None:
                        push(*s)
                        if s[0] in pushed:
                            dup_ptrs.add(s[0])
                        pushed.append(s[0])
                        vd = _view_desc(t, s[1])
                        if vd is not None:
                            arg_views.setdefault(s[0], []).append(vd)
                        elif s[0] in arg_views:
                            arg_views[s[0]].append(None)
        except Exception:  # noqa: BLE001 - no extents for this call; what was pushed is popped
            pass
        try:
            return call(self, *args, **kwargs)
        finally:
            try:
                for p in pushed:
                    pop(p)
                s1 = seq() if mark is not None and s0 >= 0 else s0
                if s1 > s0:
                    if site is not None:
                        site.write(mark, s0, s1, op="compile_shader")
                    _emit_views(mark, s0, s1, arg_views, dup_ptrs)
            except Exception:  # noqa: BLE001
                pass
    cls.__call__ = __call__


def install_safely() -> None:
    try:
        install()
    except Exception as e:  # noqa: BLE001
        sys.stderr.write(f"[mtlrec] torch extents disabled: {type(e).__name__}: {e}\n")
