"""Talk to AIRLean's recorder from inside a recorded program (docs/api.md).

Every function here does nothing (or returns False / None) when the process is not recorded,
so a program can call them unconditionally. The process is recorded when the recorder dylib
was loaded at its start with MTLREC_OUT set: under `airlean check` / `record`, `airlean env`,
or `pytest --airlean`. The functions call the recorder's exported C functions through ctypes
(airlean/record/interpose.m, "in-process API"); this module imports nothing else of AIRLean.

    from airlean import client
    with client.region("decode step"):          # marks "decode step" and "decode step:end"
        y = model(x)
    with client.extent(buf, offset, nbytes):     # this binding may address only these bytes
        run_kernel(buf, offset)
"""
from __future__ import annotations

import ctypes
import functools
import os
from collections.abc import Iterator
from contextlib import contextmanager
from typing import Any

END = ":end"        # suffix of the closing mark of a region

__all__ = ["END", "extent", "mark", "paused", "region", "rotate", "running", "seq"]


@functools.cache
def _lib():
    """The process's recorder (a ctypes library with argtypes set), or None."""
    try:
        lib = ctypes.CDLL(None)
        lib.mtlrec_seq.restype = ctypes.c_long
    except (OSError, AttributeError):
        return None
    lib.mtlrec_seq.argtypes = []
    if lib.mtlrec_seq() < 0:        # loaded without MTLREC_OUT: records nothing
        return None
    lib.mtlrec_mark.argtypes = [ctypes.c_char_p]
    lib.mtlrec_mark.restype = None
    for name, args in (("mtlrec_pause", []), ("mtlrec_resume", []),
                       ("mtlrec_extent_range", [ctypes.c_ulonglong] * 3),
                       ("mtlrec_extent_range_end", [ctypes.c_ulonglong] * 2)):
        f = getattr(lib, name, None)
        if f is not None:           # an older recorder lacks them (_need says so)
            f.argtypes, f.restype = args, None
    f = getattr(lib, "mtlrec_rotate", None)
    if f is not None:
        f.argtypes, f.restype = [ctypes.c_char_p], ctypes.c_int
    return lib


def _need(name: str):
    lib = _lib()
    if lib is None:
        return None
    f = getattr(lib, name, None)
    if f is None:
        raise RuntimeError(f"the loaded recorder has no {name}: it is older than this AIRLean; "
                           f"start the program again under this version's recorder")
    return f


def running() -> bool:
    """Whether this process is being recorded."""
    return _lib() is not None


def seq() -> int | None:
    """Sequence number the next dispatch of this process image gets (None: not recorded)."""
    lib = _lib()
    return None if lib is None else int(lib.mtlrec_seq())


def mark(label: str) -> None:
    """Write a mark at the current dispatch position. `airlean analyze REC --after-mark LABEL`
    (and --before-mark) choose launches by marks. Labels starting with "airlean:" are AIRLean's
    own."""
    lib = _lib()
    if lib is not None:
        lib.mtlrec_mark(str(label).encode())


@contextmanager
def region(label: str) -> Iterator[None]:
    """Mark the block's start with `label` and its end with `label` + ":end", so that
    `--after-mark LABEL --before-mark LABEL:end` analyses only the launches of the block."""
    mark(label)
    try:
        yield
    finally:
        mark(label + END)


@contextmanager
def paused() -> Iterator[None]:
    """The calling thread's Metal calls inside the block are not recorded (other threads go on
    being recorded). Its GPU work is then missing from the recording without any note: use it
    only around work that is not to be checked. AIRLean pauses around its own analysis."""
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
    if isinstance(buffer, int):
        return buffer
    try:
        import objc
        return int(objc.pyobjc_id(buffer))
    except (ImportError, TypeError, AttributeError):
        raise TypeError("buffer: an MTLBuffer's address as an int (PyTorch MPS: "
                        "tensor.untyped_storage().data_ptr()) or a PyObjC MTLBuffer") from None


@contextmanager
def extent(buffer: Any, offset: int, nbytes: int) -> Iterator[None]:
    """Declare that, for launches encoded inside the block, a binding of MTLBuffer `buffer`
    whose offset lies in [offset, offset + nbytes) may address only those bytes. For programs
    whose tensors share one MTLBuffer, where the whole-buffer bound does not see a read past a
    tensor. A read outside the range is reported as `oob-annotated`, per this annotation: it is
    never CONFIRMED, and SUSPECT without --preview. A wrong range gives wrong findings."""
    f, end = _need("mtlrec_extent_range"), _need("mtlrec_extent_range_end")
    if f is None:
        yield
        return
    addr, offset, nbytes = _address(buffer), int(offset), int(nbytes)
    limit = 1 << 64
    if not (0 <= addr < limit and 0 <= offset < limit and 0 <= nbytes < limit and offset + nbytes < limit):
        raise ValueError(
            f"extent: addr ({addr}), offset ({offset}), nbytes ({nbytes}), and offset + nbytes "
            f"must be non-negative 64-bit unsigned integers"
        )
    f(addr, offset, nbytes)
    try:
        yield
    finally:
        end(addr, offset)


ROTATE_ERRORS = {-1: "this process image is not recording (a fork child, or no recorder)",
                 -2: "GPU work recorded before it had not completed after 5 s",
                 -3: "the recording file cannot be opened"}


def rotate(path: str) -> None:
    """Go on recording into the recording `path` (and its side files), as a new process image;
    the current files end with this image's exit line. Call it only when no other thread
    encodes GPU work and the program's GPU work has completed (airlean.api synchronizes MLX
    and PyTorch first). Used by airlean.check and capture; RuntimeError when it cannot."""
    f = _need("mtlrec_rotate")
    if f is None:
        raise RuntimeError("this process is not recorded")
    r = f(os.fsencode(path))
    if r != 0:
        raise RuntimeError(f"cannot move the recording to {path}: {ROTATE_ERRORS.get(r, f'error {r}')}")
