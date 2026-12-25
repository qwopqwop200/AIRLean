"""Where in the program's Python code GPU work was launched.

The hooks in this folder call `write(mark, lo, hi, **fields)` after a Python call that encoded
the dispatches [lo, hi) of this process image (an aten op, `mx.eval`, ...). It writes the meta
mark

    airlean:at {"lo": LO, "hi": HI, "at": "FILE:LINE", ...fields}

where FILE:LINE is the innermost frame of the caller's stack outside the frameworks, the
standard library and this folder: the program's own line, or a library's that called the
framework (transformers, mlx-lm). The Lean recording reader (`AIRLean.Rec.Recording` /
`AIRLean.Native.RecReader`) consumes these `airlean:at` marks for dispatches in `[lo, hi)`;
nothing here changes a verdict.

sitecustomize.py loads this file as module `_airlean_site` before the hooks. It uses only the
standard library and never imports airlean.
"""
import json
import os
import sys
import sysconfig

PREFIX = b"airlean:at "
_skip = [os.path.dirname(os.path.abspath(__file__)) + os.sep]
for _k in ("stdlib", "platstdlib"):
    _p = sysconfig.get_paths().get(_k)
    if _p:
        _skip.append(os.path.join(os.path.realpath(_p), ""))
        _skip.append(os.path.join(_p, ""))
_skip_t = tuple(_skip)
_abs: dict = {}


def skip(path: str) -> None:
    """Never name a line in package folder `path` (the framework a hook wraps)."""
    global _skip_t
    for p in {path, os.path.realpath(path)}:
        _skip.append(os.path.join(p, ""))
    _skip_t = tuple(_skip)


def caller(depth: int = 2):
    """'FILE:LINE' of the innermost frame, from `depth` frames up, outside the skipped folders
    ('<string>' for `python -c`); None when every frame is inside them."""
    f = sys._getframe(depth)
    while f is not None:
        fn = f.f_code.co_filename
        if not fn.startswith(_skip_t) and not fn.startswith("<frozen"):
            if not fn.startswith("<"):
                a = _abs.get(fn)
                if a is None:
                    a = _abs[fn] = os.path.abspath(fn)
                fn = a
            return f"{fn}:{f.f_lineno}"
        f = f.f_back
    return None


def write(mark, lo: int, hi: int, **fields) -> None:
    """The `airlean:at` mark of dispatches [lo, hi); never raises."""
    try:
        rec = {"lo": lo, "hi": hi, "at": caller(3)}
        rec.update((k, v) for k, v in fields.items() if v is not None)
        mark(PREFIX + json.dumps(rec, separators=(",", ":")).encode())
    except Exception:  # noqa: BLE001 - never change the program's behaviour
        pass
