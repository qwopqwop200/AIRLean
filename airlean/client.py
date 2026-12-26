"""In-process recorder API (`airlean.client`, docs/usage.md); no-op when process is not recorded."""
from __future__ import annotations

import ctypes
import functools
import operator
import os
from collections.abc import Iterator
from contextlib import contextmanager
from typing import Any

END = ":end"
ROTATE_ERRORS = {
    -1: "this process image is not recording (a fork child, or no recorder) or path is empty",
    -2: "GPU work recorded before it had not completed after 5 s",
    -3: "the recording file cannot be opened",
}
__all__ = ["END", "extent", "mark", "paused", "region", "rotate", "running", "seq"]


@functools.cache
def _lib():
    try:
        lib = ctypes.CDLL(None)
        lib.mtlrec_seq.restype, lib.mtlrec_seq.argtypes = ctypes.c_long, []
    except (OSError, AttributeError):
        return None
    if lib.mtlrec_seq() < 0:
        return None
    specs = (
        ("mtlrec_mark", [ctypes.c_char_p], None),
        ("mtlrec_pause", [], None),
        ("mtlrec_resume", [], None),
        ("mtlrec_extent_range", [ctypes.c_ulonglong] * 3, None),
        ("mtlrec_extent_range_end", [ctypes.c_ulonglong] * 2, None),
        ("mtlrec_rotate", [ctypes.c_char_p], ctypes.c_int),
    )
    for name, argtypes, restype in specs:
        if (fn := getattr(lib, name, None)) is not None:
            fn.argtypes, fn.restype = argtypes, restype
    return lib


def _need(name: str):
    lib = _lib()
    if lib is None:
        return None
    fn = getattr(lib, name, None)
    if fn is None:
        raise RuntimeError(f"loaded recorder lacks {name}: restart the program under this AIRLean's recorder")
    return fn


def running() -> bool:
    return _lib() is not None


def seq() -> int | None:
    lib = _lib()
    return None if lib is None else int(lib.mtlrec_seq())


def mark(label: str) -> None:
    raw = str(label).encode()
    if b"\x00" in raw:
        raise ValueError("mark: label must not contain NUL bytes")
    if (lib := _lib()) is not None:
        lib.mtlrec_mark(raw)


@contextmanager
def region(label: str) -> Iterator[None]:
    s = str(label)
    mark(s)
    try:
        yield
    finally:
        mark(s + END)


@contextmanager
def paused() -> Iterator[None]:
    pause, resume = _need("mtlrec_pause"), _need("mtlrec_resume")
    if pause is None:
        yield
        return
    pause()
    try:
        yield
    finally:
        resume()


def _address(buffer: Any) -> int:
    if isinstance(buffer, int) and not isinstance(buffer, bool):
        return int(buffer)
    try:
        import objc
        return int(objc.pyobjc_id(buffer))
    except (ImportError, TypeError, AttributeError):
        raise TypeError("buffer: MTLBuffer address int (PyTorch: tensor.untyped_storage().data_ptr()) or PyObjC MTLBuffer") from None


def _int_arg(name: str, val: Any) -> int:
    if isinstance(val, bool):
        raise TypeError(f"{name}: expected int, got bool")
    return operator.index(val)


@contextmanager
def extent(buffer: Any, offset: int, nbytes: int) -> Iterator[None]:
    f, end = _need("mtlrec_extent_range"), _need("mtlrec_extent_range_end")
    if f is None:
        yield
        return
    addr, offset, nbytes, lim = _address(buffer), _int_arg("offset", offset), _int_arg("nbytes", nbytes), 1 << 64
    if not (0 <= addr < lim and 0 <= offset < lim and 0 <= nbytes < lim and offset + nbytes < lim):
        raise ValueError(f"extent: addr ({addr}), offset ({offset}), nbytes ({nbytes}), and offset+nbytes must fit uint64")
    f(addr, offset, nbytes)
    try:
        yield
    finally:
        end(addr, offset)


def rotate(path: str) -> None:
    """Switch recording output to `path` as a new process image (caller synchronizes GPU first)."""
    raw = os.fsencode(path)
    if not raw or b"\x00" in raw:
        raise ValueError("rotate: path must be non-empty and must not contain NUL bytes")
    f = _need("mtlrec_rotate")
    if f is None:
        raise RuntimeError("this process is not recorded")
    if (r := f(raw)) != 0:
        raise RuntimeError(f"cannot move the recording to {path}: {ROTATE_ERRORS.get(r, f'error {r}')}")
