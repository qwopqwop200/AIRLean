"""Tell the recorder how many bytes of each array an `mx.fast.metal_kernel` kernel may touch.

MLX rounds and reuses its MTLBuffers, so a custom kernel that reads past the end of an array
usually still reads inside the MTLBuffer: neither Metal shader validation nor the interpreter's
whole-buffer model sees it. The array's size is the missing fact, and only the host knows it.

`install()` (run by sitecustomize.py in this folder right after `import mlx.core` in a recorded
process when MTLREC_TORCH_EXTENTS=1) wraps `mx.fast.metal_kernel`. Each call of a kernel it
made writes, before MLX runs anything, a meta `mark` line through `mtlrec_mark` (so its `seq`
is that of the next dispatch, and it carries the process image):

    airlean:args {"name": NAME, "grid": [x, y, z], "args": {PARAM: NBYTES or null}}

MLX evaluates lazily, so the call's dispatch comes at that `seq` or later; the Lean recording
reader (`AIRLean.Rec.Recording` / `AIRLean.Native.RecReader`) gives a dispatch of
`custom_kernel_NAME...` with that grid the extents
only when every such call before it agrees and the image has as many launches of NAME as
calls. NBYTES is what the kernel may address from its binding's offset: an output is a new row-contiguous array; an input is row-contiguous when the
kernel was made with `ensure_row_contiguous=True` (MLX copies it otherwise), and null with
`ensure_row_contiguous=False` (its strides are not visible from Python) or when it is not an
`mx.array`. A call made while `mx.compile`, `mx.export_function` or `mx.exporter` traces a
function writes `"grid": null, "args": null`: the traced graph may later run with other shapes
and no Python call, so no later dispatch of that kernel gets extents. Each call of a function
`mx.import_function` loaded writes `{"name": null, "grid": null, "args": null}` (any kernel).

Making a kernel writes `airlean:kernel {"source": SOURCE, "file": PATH}`: the Python file that
called `mx.fast.metal_kernel` (sources up to 256 KiB), so the reader can show a finding's line
in that file when the source text is there verbatim.

MLX encodes GPU work when an array is evaluated, not where it is computed. `mx.eval`,
`mx.async_eval`, `array.item` and `array.tolist` are wrapped: a call that encoded dispatches
writes the `airlean:at` mark of _airlean_site.py ("evaluated at" that line, `via` the API).
Evaluations through other paths (printing, NumPy conversion) get no line.

This file runs inside the recorded program, so it uses only the standard library and mlx and
never imports airlean. Any failure leaves the program unchanged.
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

PREFIX = b"airlean:"
_tracing = threading.local()
_installed = False
_install_lock = threading.Lock()
_MAX_SOURCE_BYTES, _MAX_MARK_STR, _PREFIX_BYTES = 1 << 18, 1 << 19, 4096


class _CallableWrapper:
    """Non-descriptor callable wrapper matching nanobind.nb_func."""

    def __init__(self, wrapped, orig=None):
        self._wrapped = wrapped
        for attr in ("__name__", "__qualname__", "__doc__", "__module__"):
            if (val := getattr(orig, attr, None)) is not None:
                with contextlib.suppress(Exception):
                    setattr(self, attr, val)

    def __call__(self, *args, **kwargs):
        return self._wrapped(*args, **kwargs)


def _mark_wrapped(orig, fn):
    w = functools.wraps(orig)(fn)
    w._airlean_wrapped = True  # type: ignore[attr-defined]
    return w

_FACTORY_ARGS = ("name", "input_names", "output_names", "source", "header", "ensure_row_contiguous")
_CALL_ARGS = ("inputs", "output_shapes", "output_dtypes", "grid", "threadgroup")


def _mark():
    f = ctypes.CDLL(None).mtlrec_mark
    f.argtypes = [ctypes.c_char_p]
    f.restype = None
    return f


def _write(mark, kind: str, obj: dict) -> None:
    try:
        mark(PREFIX + kind.encode() + b" " + json.dumps(obj, separators=(",", ":")).encode())
    except Exception:  # noqa: BLE001 - never change the program's behaviour
        pass


def _serialized_fits(kind: str, obj: dict) -> bool:
    payload = json.dumps(obj, separators=(",", ":"))
    return len(PREFIX) + len(kind) + 1 + len(payload) <= _MAX_MARK_STR


def made(mark, source) -> None:
    """Write the `airlean:kernel` mark of a kernel made from `source` by the caller's caller."""
    try:
        f = sys._getframe(2).f_code.co_filename
        if isinstance(source, str) and source and os.path.isfile(f):
            abs_f = os.path.abspath(f)
            inline = {"source": source, "file": abs_f}
            if len(source) <= _MAX_SOURCE_BYTES and _serialized_fits("kernel", inline):
                _write(mark, "kernel", inline)
            else:
                _write(mark, "kernel", {
                    "source_sha256": hashlib.sha256(source.encode("utf-8", errors="replace")).hexdigest(),
                    "source_prefix": source[:_PREFIX_BYTES],
                    "source_len": len(source),
                    "truncated": True,
                    "file": abs_f,
                })
    except Exception:  # noqa: BLE001
        pass


def _bound(names, args, kwargs) -> dict:
    a = dict(zip(names, args))
    a.update(kwargs)
    return a


def _traced(fun):
    """`fun`, counting the calls in progress on this thread: MLX calls it to trace a graph."""
    @functools.wraps(fun)
    def traced(*args, **kwargs):
        _tracing.depth = getattr(_tracing, "depth", 0) + 1
        try:
            return fun(*args, **kwargs)
        finally:
            _tracing.depth -= 1
    return traced


def _wrap_tracer(mx, attr: str, pos: int) -> None:
    """Make mx.<attr>, which traces its function argument at position `pos`, trace it through
    _traced."""
    orig = getattr(mx, attr, None)
    if orig is None or getattr(orig, "_airlean_wrapped", False):
        return

    def api(*args, **kwargs):
        if len(args) > pos and callable(args[pos]):
            args = args[:pos] + (_traced(args[pos]),) + args[pos + 1:]
        elif callable(kwargs.get("fun")):
            kwargs["fun"] = _traced(kwargs["fun"])
        return orig(*args, **kwargs)
    setattr(mx, attr, _mark_wrapped(orig, api))


def _wrap_import(mx, mark) -> None:
    """Make each call of a function mx.import_function loaded write an `airlean:args` mark
    without extents. With return_metadata=True it returns (function, metadata)."""
    load = getattr(mx, "import_function", None)
    if load is None or getattr(load, "_airlean_wrapped", False):
        return

    def import_function(*args, **kwargs):
        got = load(*args, **kwargs)
        fun = got[0] if isinstance(got, tuple) else got

        def imported(*a, **kw):
            _write(mark, "args", {"name": None, "grid": None, "args": None})
            return fun(*a, **kw)
        wrapped_fun = _CallableWrapper(imported, fun)
        return (wrapped_fun, *got[1:]) if isinstance(got, tuple) else wrapped_fun
    mx.import_function = _mark_wrapped(load, import_function)


def _call_record(mx, info, args, kwargs) -> dict:
    if info is None:
        return {"name": None, "grid": None, "args": None}
    if getattr(_tracing, "depth", 0):
        return {"name": info["name"], "grid": None, "args": None}
    a = _bound(_CALL_ARGS, args, kwargs)
    nbytes = {}
    for nm, x in zip(info["inputs"], a["inputs"]):
        nbytes[nm] = int(x.nbytes) if info["contiguous"] and isinstance(x, mx.array) else None
    for nm, shape, dt in zip(info["outputs"], a["output_shapes"], a["output_dtypes"]):
        n = int(dt.size)
        for s in shape:
            n *= int(s)
        nbytes[nm] = n
    return {"name": info["name"], "grid": [int(g) for g in a["grid"]], "args": nbytes}


def _wrap_evals(mx, mark, site) -> None:
    """Write the Python line of every evaluation through mx.eval, mx.async_eval, array.item and
    array.tolist that encoded dispatches."""
    seq = ctypes.CDLL(None).mtlrec_seq
    seq.argtypes = []
    seq.restype = ctypes.c_long
    site.skip(os.path.dirname(os.path.abspath(mx.__file__)))

    def wrap(owner, attr: str, via: str) -> None:
        orig = getattr(owner, attr, None)
        if orig is None or getattr(orig, "_airlean_wrapped", False):
            return

        def evaluated(*args, **kwargs):
            s0 = seq()
            try:
                return orig(*args, **kwargs)
            finally:
                s1 = seq()
                if s1 > s0 >= 0:
                    site.write(mark, s0, s1, via=via)
        setattr(owner, attr, _mark_wrapped(orig, evaluated))

    for owner, attr, via in (
        (mx, "eval", "mx.eval"),
        (mx, "async_eval", "mx.async_eval"),
        (mx, "synchronize", "mx.synchronize"),
        (mx, "save", "mx.save"),
        (mx, "savez", "mx.savez"),
        (mx, "save_safetensors", "mx.save_safetensors"),
        (mx.array, "item", "item"),
        (mx.array, "tolist", "tolist"),
        (mx.array, "__array__", "np.array"),
        (mx.array, "__dlpack__", "dlpack"),
    ):
        try:
            wrap(owner, attr, via)
        except (TypeError, AttributeError):
            pass


def install() -> bool:
    global _installed
    with _install_lock:
        if _installed:
            return True
        import mlx.core as mx
        if getattr(mx, "_airlean_mlx_installed", False):
            _installed = True
            return True
        mark, make = _mark(), mx.fast.metal_kernel
        if getattr(make, "_airlean_wrapped", False):
            _installed = True
            return True

        def metal_kernel(*args, **kwargs):
            kernel = make(*args, **kwargs)
            try:
                a = _bound(_FACTORY_ARGS, args, kwargs)
                src = a.get("source")
                src_trunc = isinstance(src, str) and len(src) > _MAX_SOURCE_BYTES
                info = {
                    "name": str(a["name"]), "inputs": [str(x) for x in a["input_names"]],
                    "outputs": [str(x) for x in a["output_names"]],
                    "contiguous": bool(a.get("ensure_row_contiguous", True)),
                    "source": (src[:_PREFIX_BYTES] if src_trunc else src) if isinstance(src, str) and src else None,
                    "source_sha256": (
                        hashlib.sha256(src.encode("utf-8", errors="replace")).hexdigest() if src_trunc else None
                    ),
                    "source_len": len(src) if isinstance(src, str) else 0, "truncated": src_trunc,
                }
            except Exception:  # noqa: BLE001
                info = None
            else:
                made(mark, a.get("source"))

            def call(*args, **kwargs):
                try:
                    rec = _call_record(mx, info, args, kwargs)
                except Exception:  # noqa: BLE001
                    rec = {"name": info and info["name"], "grid": None, "args": None}
                _write(mark, "args", rec)
                if info is not None and (src_full := info.get("source")):
                    kcall = {
                        "api": "metal_kernel", "name": info["name"], "source": src_full,
                        "lazy": True, "traced": bool(getattr(_tracing, "depth", 0)),
                    }
                    if info.get("truncated") or not _serialized_fits("kcall", kcall):
                        sha = info.get("source_sha256") or hashlib.sha256(
                            src_full.encode("utf-8", errors="replace")
                        ).hexdigest()
                        kcall.update(
                            source=src_full[:_PREFIX_BYTES], truncated=True, source_sha256=sha,
                            source_len=info.get("source_len") or len(src_full),
                        )
                    _write(mark, "kcall", kcall)
                return kernel(*args, **kwargs)
            return _CallableWrapper(call, kernel)

        with contextlib.suppress(Exception):
            mx._airlean_mlx_installed = True
        for attr, pos in (("compile", 0), ("export_function", 1), ("exporter", 1)):
            _wrap_tracer(mx, attr, pos)
        _wrap_import(mx, mark)
        mx.fast.metal_kernel = _mark_wrapped(make, metal_kernel)
        site = sys.modules.get("_airlean_site")
        if site is not None:
            try:
                _wrap_evals(mx, mark, site)
            except Exception as e:  # noqa: BLE001 - only the lines are lost
                sys.stderr.write(f"[mtlrec] mlx evaluation lines disabled: {type(e).__name__}: {e}\n")
        _installed = True
        return True


def install_safely() -> None:
    try:
        install()
    except Exception as e:  # noqa: BLE001
        sys.stderr.write(f"[mtlrec] mlx kernel extents disabled: {type(e).__name__}: {e}\n")
