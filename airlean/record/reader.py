"""Reading a recording: one reader, with one error policy, for all of its files.

A recording `<rec>` is a JSONL file of dispatches (Dispatch.to_json) with side files written by
the recorder (airlean/record/interpose.m): `<rec>.meta.jsonl` (a start and an exit line per
process, marks, tensor extents), `<rec>.after.jsonl` (buffer contents when each command buffer
completed) and `<rec>.events.jsonl` (the ordering trace of airlean/hazard/). Every file holds
one JSON object per line.

The policy, the same for every file:
  * A line that is not a JSON object, or that does not hold what its file needs, is corruption:
    ToolError (exit 4) naming the file and line.
  * Except the last line of a file: a process that died while writing leaves it torn. It is
    dropped with a warning, appended to the caller's `notes` list (without one, warnings.warn).
  * Keys this version does not know are kept (Dispatch.extra, BufferBinding.extra).
  * A meta start line may name the format: `format`, `format_version` ("major.minor") and
    `requires` (features a reader must implement to read the recording correctly). A newer
    major version or an unknown required feature is refused with ToolError. Without them the
    recording is version 0, which is accepted. A dispatch line may carry `fmt`, the major
    version of its writer (dispatch files travel without their meta file), checked the same way.
  * A meta "note" line {"what": "write-failed", "file", "seq" | "n"} names a line the recorder
    could not write (full disk): the recording is incomplete (write_failures).
  * Each process image writes an "exit" line when it ends (also through _exit, and on SIGTERM
    when nothing is open, with "signal") or, since format 1.2, an "exec" line when it execs ("exec-failed" when the exec returns). Meta "note"
    lines "unrecorded-child" {"path", "why"} (a child that cannot load the recorder: a
    SIP-protected shell or launcher, or an environment without it) and "late-load" (the
    recorder was dlopen'd after the program started) mark GPU work the recording lacks.
    recording.gaps turns these, lost lines, a missing end and the exit line's `unsupported`
    entries for GPU work the recorder saw but did not record (UNRECORDED) into reasons for
    exit 3. A child left out on purpose (why "excluded", MTLREC_CHILDREN) is not a gap, nor is
    a shell `sh -c CMD` whose CMD runs only programs without GPU work (_gpu_free_shell: MLX's
    CPU compile, a test's sysctl): recorder_notes names them in the coverage block.
  * A meta "library" line {"path", "size", "mtime_ns", "sha256"} (the library manifest) names a
    metallib file the recorded program loaded. Reading the dispatches refuses a file that changed
    since with ToolError naming it (check_library): its kernels would be analysed in a version
    that did not run.
  * Since format 1.1 every line carries `pid` and `epoch`, which name its process image (new at
    every fork and exec, see record/interpose.m); `seq` and the event counter `n` are unique only
    per (pid, epoch). A line without `epoch` is epoch 0; a dispatch line without `pid` takes it
    from its origin (`rec:pid=N`).
  * Lines lost without a note (a deleted or cut file part) show as gaps: `seq` counts the
    dispatches of an image and `n` its events, without holes, from 0 in an image with a meta
    start line (a fork child continues its parent's counts), to the exit line's "dispatches" in
    an image with an exit or exec line; an image with dispatches and neither may have lost its
    last ones. recording.gaps names missing dispatch lines, airlean/hazard/ missing events (it
    draws no ordering verdict across them). A gap makes the run untrusted (exit 3). The meta and
    after files carry no counter: only a torn last line is seen there.
  * Snapshot validity (format 1.2, required feature "snapshot-validity"): a meta "invalid" line
    {"seq", "buffer"} marks a snapshot the recorder found stale after writing its dispatch line;
    every binding of that buffer in that dispatch is read as inexact (data_valid false). The
    snapshots of a process image whose start line does not require the feature were taken by an
    older recorder, which missed some stale cases: all of them are read as inexact. So are those
    of recorder-written dispatch lines (with `fmt`) whose image has no start line, e.g. a dispatch
    file without its meta file. Dispatch lines without `fmt` and without a start line (format 0,
    or written back by AIRLean, e.g. test fixtures) are read as written.
  * GPU-side snapshots (format 1.3): a binding with "snap": "gpu" was copied on the GPU right
    before its dispatch ran, and `<rec>.gpu.jsonl` holds the copy, {"seq", "buffer", "start",
    "data", "status"}: bytes [start, start + len(data)) of that MTLBuffer as the dispatch read
    them (apply_gpu_snapshots). Only in an image whose start line requires snapshot-validity;
    a binding whose copy is missing (its command buffer did not complete) stays inexact. A copy
    with "unordered" (seqs of dispatches of its concurrent encoder that may have run between the
    copy and its dispatch; -1: one not recorded) is read with data_valid false and the binding
    gets extra["unordered"]. An older reader ignores the file and reads those bindings as
    inexact, so it is not required. An indirect dispatch whose arguments were not final at
    encode time (dispatch_kind "indirect", "indirect_args" {buffer, offset}) gets its grid from
    the 12-byte copy of them, when that copy is not unordered.
  * Python call sites (airlean/record/pyhook/_airlean_site.py): a meta mark "airlean:at {"lo",
    "hi", "at", ...}" says that dispatches [lo, hi) of its image were launched from Python line
    `at` (with `op`, `module` or `via`). attach_python_sites puts it in Dispatch.extra["python"];
    a dispatch inside two such ranges (two threads at once) gets none.
  * Blob store (format 2, required feature "blob-store"): snapshots and sources of 1 KiB or more
    are records of `<rec>.blobs` named by content id (Store): a binding's {"blob": {"id",
    "start", "len"}}, a dispatch line's "source_blob", a GPU line's "blob" and "len". Like the
    base64 snapshots of format 1, they are read when used (Blob).
  * Function tables and dynamic libraries (format 2.1): a launch's visible function tables
    ("function_tables", taken as recorded unless a meta "table-changed" line names one:
    apply_function_tables) and the dynamic libraries its code may call (compile options
    "libraries", "preloaded_libraries"; dynamic_library_entries), whose long sources are in the
    blob store too ("source_blob").
  * GPU-written indirect command buffer ranges and Metal 4 indirect arguments (format 2.3): the
    commands of an executeCommandsInBuffer:indirectBuffer: call are recorded as candidates
    ("icb_range_pending" {call, cmd} on their dispatch lines, "icb_pending" [lo, hi) on their
    events) and a gpu.jsonl line with "icb_call" holds the GPU copy of the range. Every reader
    keeps a candidate only when that copy proves it ran (icb_ranges, ran, icb_event_kept); when
    the copy is missing or unordered none is analysed and gaps() says why (exit 3). A Metal 4
    dispatchThreadsWithIndirectBuffer: has "indirect_args" {buffer, offset, len: 24}: its grid
    and threads per threadgroup come from the 24-byte copy (apply_gpu_snapshots). An older reader
    refuses the recording (an unknown field it would read as a command that ran): the major
    version stays 2, and the start line requires the feature "icb-range".

Files are read line by line, never as one string: recordings reach GBs.
"""
from __future__ import annotations

import atexit
import base64
import bisect
import hashlib
import json
import os
import posixpath
import shlex
import struct
import sys
import threading
import warnings
import zlib
from collections import Counter, OrderedDict
from collections.abc import Iterator
from dataclasses import replace
from pathlib import Path
from typing import NamedTuple

from airlean.dispatch import Dispatch, LazyBytes, pid_of_origin, stored
from airlean.errors import ToolError

FORMAT = "airlean-recording"
FORMAT_VERSION = "2.5"          # major.minor written by this version and the newest major it reads;
                                # the recorder's MTLREC_FORMAT_VERSION (record/interpose.m) is the same
FEATURES: frozenset = frozenset({"snapshot-validity", "blob-store", "icb-range", "mtl4-order", "aligned-chunks"})  # `requires` names this reader implements
MAX_LINE_BYTES = 128 << 20      # 128 MiB per JSONL line (prevents OOM on crafted single-line files)
MAX_BLOB_RECORD_BYTES = 64 << 20  # 64 MiB max uncompressed single blob record (chunks are 64 KiB)
MAX_MANIFEST_DEPTH = 16
MAX_MANIFEST_NODES = 65536


SIDE_FILES = ("meta.jsonl", "events.jsonl", "after.jsonl", "gpu.jsonl", "blobs")   # <rec>.<suffix>


def files(rec) -> list[Path]:
    """Every file of recording `rec`: the dispatch file and its side files (existing or not)."""
    return [Path(rec), *(Path(f"{rec}.{s}") for s in SIDE_FILES)]


class RecordingWarning(UserWarning):
    """A recording was read with a loss, e.g. a torn last line was dropped."""


def _note(notes: list | None, msg: str) -> None:
    if notes is None:
        warnings.warn(msg, RecordingWarning, stacklevel=3)
    else:
        notes.append(msg)


def _major(v) -> int:
    return int(str(v).split(".")[0])


def read_lines(path: str | Path, notes: list | None = None,
               offsets: bool = False,
               max_line_bytes: int | None = None) -> Iterator[tuple]:
    """(line number, object) of every non-blank line of a JSONL file, under the policy above;
    offsets: (line number, object, byte offset of the line), read in binary mode (slower)."""
    bad = None      # (line number, reason) of a line that does not parse: torn if it is the last
    cap = MAX_LINE_BYTES if max_line_bytes is None else int(max_line_bytes)
    if max_line_bytes is None and os.environ.get("AIRLEAN_MAX_LINE_BYTES"):
        try:
            cap = int(os.environ["AIRLEAN_MAX_LINE_BYTES"])
        except ValueError:
            pass
    # text mode reads long lines faster than bytes; surrogateescape: a multi-byte character
    # cut by a torn last line must not stop the read before that line
    how = dict(mode="rb") if offsets else dict(encoding="utf-8", errors="surrogateescape")
    pos = 0
    with open(path, **how) as f:
        no = 0
        while True:
            raw = f.readline(cap + 1)
            if not raw:
                break
            no += 1
            if len(raw) > cap and not raw.endswith(b"\n" if offsets else "\n"):
                raise ToolError(f"corrupt recording: {path}:{no}: line exceeds {cap} bytes")
            at, pos = pos, pos + len(raw)
            if raw.isspace():
                continue
            if bad:
                raise ToolError(f"corrupt recording: {path}:{bad[0]}: {bad[1]}")
            if not offsets and any(0xD800 <= ord(ch) <= 0xDFFF for ch in raw):
                bad = (no, "not UTF-8")
                continue
            try:
                obj = json.loads(raw)
            except (ValueError, RecursionError) as e:   # UnicodeDecodeError too; too deep
                bad = (no, f"not JSON ({e})")
                continue
            if not isinstance(obj, dict):
                bad = (no, "not a JSON object")
                continue
            yield (no, obj, at) if offsets else (no, obj)
    if bad:
        _note(notes, f"{path}:{bad[0]}: torn last line dropped ({bad[1]})")


CACHE_BYTES = 256 << 20         # snapshot bytes a reading process keeps loaded (Blob.get)
_cache: OrderedDict = OrderedDict()     # key -> bytes, least recently used first
_cached = [0]                   # total bytes in _cache
_lock = threading.Lock()        # stage A reads snapshots from its main and validation threads


def _remember(key, v: bytes) -> bytes:
    with _lock:
        old = _cache.pop(key, None)     # two threads that both missed load the same key
        _cached[0] += len(v) - (len(old) if old is not None else 0)
        _cache[key] = v
        while _cached[0] > CACHE_BYTES and len(_cache) > 1:
            _cached[0] -= len(_cache.popitem(last=False)[1])
    return v


def _recall(key) -> bytes | None:
    with _lock:
        v = _cache.get(key)
        if v is not None:
            _cache.move_to_end(key)
    return v


class Blob(LazyBytes):
    """Bytes [lo, lo + n) of a snapshot stored in a recording file, read when first used.
    src names the stored bytes: ("line", file, byte offset, "buffers" | "resources", position,
    field) a base64 field of a dispatch line; ("gpu", file, byte offset) the data of a GPU line;
    ("pack", file, id) a record of the blob store (format 2, Store); file is (path, _stamp(path))
    as the reader saw it. Loaded bytes stay in a cache of
    CACHE_BYTES per process; a pickled Blob carries no bytes."""
    __slots__ = ("src", "lo", "n")

    def __init__(self, src: tuple, lo: int, n: int):
        self.src, self.lo, self.n = src, lo, n

    def __len__(self) -> int:
        return self.n

    def __getstate__(self):
        return self.src, self.lo, self.n

    def __setstate__(self, s):
        self.src, self.lo, self.n = s

    def sub(self, lo: int, n: int) -> Blob:
        """Bytes [lo, lo + n) of these (cut at their end)."""
        return Blob(self.src, self.lo + lo, max(0, min(n, self.n - lo)))

    def get(self) -> bytes:
        v = _recall(self)
        if v is None:
            if self.src[0] == "pack":
                v = _remember(self, store(self.src[1]).read(self.src[2], self.lo, self.n))
            else:
                raw = _load(self.src)
                if self.lo + self.n > len(raw):
                    raise ToolError(
                        f"corrupt recording: {self.src[1][0]} (byte {self.src[2]}): "
                        f"snapshot holds {len(raw)} bytes, shorter than expected {self.lo + self.n}"
                    )
                v = _remember(self, raw if self.lo == 0 and self.n == len(raw) else raw[self.lo:self.lo + self.n])
        return v


_RECORD = struct.Struct("<16sIIBB2x")   # blob store record: id, length, stored length, kind, codec
_MAX_STORES = 64                        # cap open persistent .blobs file descriptors per process
_stores: OrderedDict = OrderedDict()    # file -> Store, in this process (LRU)
_stores_lock = threading.Lock()


def _unshuffle4(data: bytes) -> bytes:
    """Inverse of 4-byte byte-plane shuffle (blob codec 2)."""
    n = len(data)
    q, rem = divmod(n, 4)
    if q == 0:
        return data
    out = bytearray(n)
    out[0:4 * q:4] = data[0:q]
    out[1:4 * q:4] = data[q:2 * q]
    out[2:4 * q:4] = data[2 * q:3 * q]
    out[3:4 * q:4] = data[3 * q:4 * q]
    if rem:
        out[4 * q:] = data[4 * q:]
    return bytes(out)


def _decompress_lz4_raw_py(src: bytes, expected_len: int) -> bytes:
    """Pure-Python LZ4 raw block decoder (blob codec 3) with strict output cap `expected_len`."""
    if expected_len == 0:
        return b"" if not src else b"\x00"
    out = bytearray()
    i, n = 0, len(src)
    while i < n:
        token = src[i]
        i += 1
        lit_len = token >> 4
        if lit_len == 15:
            while True:
                if i >= n:
                    return b""
                extra = src[i]
                i += 1
                lit_len += extra
                if extra != 255:
                    break
        if i + lit_len > n or len(out) + lit_len > expected_len:
            return b""
        if lit_len:
            out.extend(src[i:i + lit_len])
            i += lit_len
        if i >= n:
            break
        if i + 2 > n:
            return b""
        offset = src[i] | (src[i + 1] << 8)
        i += 2
        if offset == 0 or offset > len(out):
            return b""
        match_len = (token & 0x0F) + 4
        if (token & 0x0F) == 15:
            while True:
                if i >= n:
                    return b""
                extra = src[i]
                i += 1
                match_len += extra
                if extra != 255:
                    break
        if len(out) + match_len > expected_len:
            return b""
        start = len(out) - offset
        if offset >= match_len:
            out.extend(out[start:start + match_len])
        else:
            for j in range(match_len):
                out.append(out[start + j])
    return bytes(out)


_LIBCOMPRESSION = None


def _get_libcompression():
    global _LIBCOMPRESSION
    if _LIBCOMPRESSION is not None:
        return _LIBCOMPRESSION
    if sys.platform != "darwin":
        _LIBCOMPRESSION = False
        return False
    try:
        import ctypes
        lib = ctypes.CDLL("/usr/lib/libcompression.dylib")
        lib.compression_decode_buffer.argtypes = [
            ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t,
            ctypes.c_void_p, ctypes.c_int,
        ]
        lib.compression_decode_buffer.restype = ctypes.c_size_t
        _LIBCOMPRESSION = lib
    except Exception:  # noqa: BLE001
        _LIBCOMPRESSION = False
    return _LIBCOMPRESSION


def _decompress_lz4_raw(src: bytes, expected_len: int) -> bytes:
    """Decode an LZ4 raw block (codec 3, Apple COMPRESSION_LZ4_RAW = 0x101) bounded by `expected_len`."""
    if expected_len == 0:
        return b"" if not src else b"\x00"
    lib = _get_libcompression()
    if lib:
        import ctypes
        dst = ctypes.create_string_buffer(expected_len + 1)
        got = lib.compression_decode_buffer(dst, expected_len + 1, src, len(src), None, 0x101)
        if got == expected_len:
            return dst.raw[:expected_len]
        return b""
    return _decompress_lz4_raw_py(src, expected_len)


class Store:
    """The blob store of a recording, `<rec>.blobs` (format 2, docs/recording-format.md): records
    by id, each read, decompressed and checked against its id when first used. A torn last
    record (the writer died) is left out with a note; a reference to a record that is not
    there is corruption."""

    def __init__(self, file: tuple, notes: list | None = None):
        self.file, self.index = file, {}    # id -> (offset of the content, length, stored, kind, codec)
        self._sizes: dict[bytes, int] = {}  # memoized manifest/blob sizes
        self._fd: int | None = None
        self._fd_lock = threading.Lock()
        self.max_record_bytes = MAX_BLOB_RECORD_BYTES
        if os.environ.get("AIRLEAN_MAX_BLOB_RECORD_BYTES"):
            try:
                self.max_record_bytes = int(os.environ["AIRLEAN_MAX_BLOB_RECORD_BYTES"])
            except ValueError:
                pass
        path, (_, size, _) = file[0], file[1]
        fd = os.open(path, os.O_RDONLY)
        try:
            if _stamp(fd) != file[1]:
                raise ToolError(f"{path} changed while it was read; analyse the recording again")
            pos = 0
            while pos + _RECORD.size <= size:
                hdr = self._pread_fd(fd, pos, _RECORD.size)
                if len(hdr) < _RECORD.size:
                    break
                bid, n, sn, kind, codec = _RECORD.unpack(hdr)
                if kind > 1 or codec > 3:
                    raise ToolError(f"corrupt recording: {path}: bad blob record at byte {pos}")
                if pos + _RECORD.size + sn > size:
                    break
                self.index.setdefault(bid, (pos + _RECORD.size, n, sn, kind, codec))
                pos += _RECORD.size + sn
        except BaseException:
            os.close(fd)
            raise
        self._fd = fd
        if pos != size:
            _note(notes, f"{path}: torn last blob record dropped (byte {pos})")

    @staticmethod
    def _pread_fd(fd: int, offset: int, length: int) -> bytes:
        if length == 0:
            return b""
        buf = os.pread(fd, length, offset)
        if len(buf) == length or not buf:
            return buf
        parts = [buf]
        got = len(buf)
        while got < length:
            chunk = os.pread(fd, length - got, offset + got)
            if not chunk:
                break
            parts.append(chunk)
            got += len(chunk)
        return b"".join(parts)

    def _read_bytes(self, offset: int, length: int) -> bytes:
        with self._fd_lock:
            fd = self._fd
            if fd is None:
                fd = os.open(self.file[0], os.O_RDONLY)
                self._fd = fd
            if _stamp(fd) != self.file[1]:
                raise ToolError(f"{self.file[0]} changed while it was read; analyse the recording again")
            return self._pread_fd(fd, offset, length)

    def close(self) -> None:
        with self._fd_lock:
            fd = self._fd
            self._fd = None
            if fd is not None:
                try:
                    os.close(fd)
                except OSError:
                    pass

    def __del__(self):
        try:
            self.close()
        except Exception:
            pass

    def _record(self, bid: bytes) -> tuple:
        """(kind, content) of record `bid`."""
        e = self.index.get(bid)
        if e is None:
            raise ToolError(f"corrupt recording: {self.file[0]} has no blob {bid.hex()}")
        at, n, sn, kind, codec = e
        if n > self.max_record_bytes:
            raise ToolError(
                f"corrupt recording: blob {bid.hex()} of {self.file[0]} claims {n} bytes, "
                f"above cap of {self.max_record_bytes}"
            )
        if sn > self.max_record_bytes:
            raise ToolError(
                f"corrupt recording: blob {bid.hex()} of {self.file[0]} stored length {sn} bytes, "
                f"above cap of {self.max_record_bytes}"
            )
        if codec == 0 and sn != n:
            raise ToolError(
                f"corrupt recording: uncompressed blob {bid.hex()} of {self.file[0]} has stored "
                f"length {sn} != length {n}"
            )
        v = _recall(("blob", self.file, bid))
        if v is None:
            v = self._read_bytes(at, sn)
            try:        # at most n + 1 bytes: a forged record cannot inflate beyond its length
                if codec == 1:
                    v = zlib.decompressobj().decompress(v, n + 1)
                elif codec == 2:
                    v = _unshuffle4(zlib.decompressobj().decompress(v, n + 1))
                elif codec == 3:
                    v = _decompress_lz4_raw(v, n)
            except zlib.error:
                v = b""
            if len(v) != n or hashlib.sha256(bytes([kind]) + v).digest()[:16] != bid:
                raise ToolError(f"corrupt recording: blob {bid.hex()} of {self.file[0]} does not match its id")
            _remember(("blob", self.file, bid), v)
        return kind, v

    def size(self, bid: bytes, *, _depth: int = 0, _visiting: set | None = None,
             _budget: list | None = None) -> int:
        cached = self._sizes.get(bid)
        if cached is not None:
            return cached
        if _depth > MAX_MANIFEST_DEPTH:
            raise ToolError(f"corrupt recording: manifest depth exceeds {MAX_MANIFEST_DEPTH} in {self.file[0]}")
        visiting = set() if _visiting is None else _visiting
        if bid in visiting:
            raise ToolError(f"corrupt recording: cyclic blob manifest {bid.hex()} in {self.file[0]}")
        budget = [0] if _budget is None else _budget
        budget[0] += 1
        if budget[0] > MAX_MANIFEST_NODES:
            raise ToolError(f"corrupt recording: manifest traversal exceeds {MAX_MANIFEST_NODES} nodes in {self.file[0]}")
        e = self.index.get(bid)
        if e is None:
            raise ToolError(f"corrupt recording: {self.file[0]} has no blob {bid.hex()}")
        if e[3] == 0:
            self._sizes[bid] = e[1]
            return e[1]
        visiting.add(bid)
        try:
            total = sum(
                self.size(bytes(c), _depth=_depth + 1, _visiting=visiting, _budget=budget)
                for c in _ids(self._record(bid)[1])
            )
        finally:
            visiting.discard(bid)
        self._sizes[bid] = total
        return total

    def read(self, bid: bytes, lo: int, n: int) -> bytes:
        """Bytes [lo, lo + n) of blob `bid` (of a manifest: only the chunks they span are read)."""
        kind, v = self._record(bid)
        if kind == 0:
            out = v[lo:lo + n]
        else:
            parts, pos = [], 0
            for c in _ids(v):
                cn = self.size(c)       # a chunk not in the store is corruption, even before lo
                if pos + cn > lo and pos < lo + n:
                    k, chunk = self._record(c)
                    if k != 0:
                        raise ToolError(f"corrupt recording: nested manifest chunk {c.hex()} in {self.file[0]}")
                    parts.append(chunk[max(0, lo - pos):lo + n - pos])
                pos += cn
                if pos >= lo + n:
                    break
            out = b"".join(parts)
        if len(out) != n:
            raise ToolError(f"corrupt recording: blob {bid.hex()} of {self.file[0]} is shorter than a line says")
        return out


def _ids(manifest: bytes) -> list:
    return [manifest[i:i + 16] for i in range(0, len(manifest), 16)]


def _close_stores() -> None:
    with _stores_lock:
        while _stores:
            _, st = _stores.popitem(last=False)
            st.close()


atexit.register(_close_stores)


def store(file: tuple, notes: list | None = None) -> Store:
    """The Store of blob file `file` (path, _stamp), indexed once per process with a persistent fd."""
    with _stores_lock:
        st = _stores.get(file)
        if st is not None:
            _stores.move_to_end(file)
            return st
    st = Store(file, notes)
    evicted = []
    with _stores_lock:
        existing = _stores.get(file)
        if existing is not None:
            _stores.move_to_end(file)
            st.close()
            return existing
        _stores[file] = st
        while len(_stores) > _MAX_STORES:
            _, old = _stores.popitem(last=False)
            evicted.append(old)
    for old in evicted:
        old.close()
    return st


def sub(data, lo: int, n: int):
    """Bytes [lo, lo + n) of data (bytes or LazyBytes), without loading a Blob."""
    return data.sub(lo, n) if isinstance(data, Blob) else data[lo:lo + n] if data is not None else None


def _b64(s: str, where) -> bytes:
    try:
        return base64.b64decode(s)
    except ValueError:      # binascii.Error
        raise ToolError(f"corrupt recording: {where}: a snapshot is not base64") from None


def _stamp(path) -> tuple:
    """What tells a version of a file from another: inode, size, modification time."""
    st = os.stat(path)
    return st.st_ino, st.st_size, st.st_mtime_ns


def _line_at(file: tuple, at: int) -> dict:
    path, stamp = file
    with open(path, "rb") as f:
        if _stamp(f.fileno()) != stamp:
            raise ToolError(f"{path} changed while it was read; analyse the recording again")
        f.seek(at)
        return json.loads(f.readline())


def _load(src: tuple) -> bytes:
    """The stored bytes `src` names (Blob); every snapshot of a dispatch line is decoded at once."""
    v = _recall(src)
    if v is not None:
        return v
    kind, file, at = src[:3]
    where = f"{file[0]} (byte {at})"
    try:
        obj = _line_at(file, at)
    except (OSError, ValueError) as e:
        raise ToolError(f"cannot read a snapshot of {where}: {e}") from None
    if kind == "gpu":
        data = obj.get("data")
        if not isinstance(data, str):
            raise ToolError(f"corrupt recording: {where}: a GPU snapshot line has no base64 data")
        return _remember(src, _b64(data, where))
    for k, i, field in _line_blobs(obj):
        if (k, i, field) != src[3:]:
            _remember((kind, file, at, k, i, field), _b64(obj[k][i][field], where))
    return _remember(src, _b64(obj[src[3]][src[4]][src[5]], where))


def _line_blobs(obj: dict) -> Iterator[tuple]:
    """(list, position, field) of the base64 snapshots of a dispatch line."""
    for k in ("buffers", "resources"):
        for i, b in enumerate(obj[k] if isinstance(obj.get(k), list) else ()):
            for field in ("data", "data_before"):
                if isinstance(b, dict) and isinstance(b.get(field), str):
                    yield k, i, field


def _b64_len(s: str) -> int:
    return len(s) * 3 // 4 - s[-2:].count("=")


def _blob_id(v) -> bytes:
    if not (isinstance(v, str) and len(v) == 32):
        raise ValueError(f"not a blob id: {v!r}")
    return bytes.fromhex(v)


def _lazy(obj: dict, file: tuple, at: int, blobs: Store | None) -> None:
    """Replace the snapshots of dispatch line `obj`, at byte `at` of `file` (Blob), by Blobs: its
    base64 fields, and the blob store references of format 2 (blobs: the recording's Store), a
    binding's {"blob": {"id", "start", "len"}} (bytes [start, start + len) of its MTLBuffer)."""
    for k, i, field in _line_blobs(obj):
        s = obj[k][i][field]
        obj[k][i][field] = Blob(("line", file, at, k, i, field), 0, _b64_len(s))
    for k in ("buffers", "resources"):
        for b in obj[k] if isinstance(obj.get(k), list) else ():
            if not (isinstance(b, dict) and "blob" in b):
                continue
            r = b.pop("blob")
            if not isinstance(r, dict):
                raise ValueError(f"bad blob reference {r!r}")
            if blobs is None:
                raise ValueError("a snapshot is in the blob store, which is missing")
            start, n, off, ln = r["start"], r["len"], b["offset"], b.get("length")
            if not all(type(x) is int and x >= 0 for x in (start, n, off, ln)) or not start <= off <= start + n:
                raise ValueError(f"bad blob reference {r!r}")
            src = ("pack", blobs.file, _blob_id(r["id"]))
            b["data"] = Blob(src, off - start, min(ln, start + n - off))
            b["data_before"] = Blob(src, 0, off) if start == 0 and off else None


def check_format(m: dict, where: str) -> None:
    """Refuse a recording this version cannot read correctly (fields of a meta start line)."""
    name, v, req = m.get("format"), m.get("format_version"), m.get("requires") or []
    cannot = f"AIRLean cannot use this recording: {where}"
    if name is not None and name != FORMAT:
        raise ToolError(f"{cannot}: format {name!r}, not {FORMAT!r}")
    if v is not None:
        try:
            major = _major(v)
        except ValueError:
            raise ToolError(f"{cannot}: unreadable format_version {v!r}") from None
        if major > _major(FORMAT_VERSION):
            raise ToolError(f"{cannot}: format version {v} is newer than this AIRLean reads "
                            f"({_major(FORMAT_VERSION)}.x); update AIRLean")
    if not isinstance(req, list) or not all(isinstance(r, str) for r in req):
        raise ToolError(f"{cannot}: `requires` is not a list of strings: {req!r}")
    unknown = [r for r in req if r not in FEATURES]
    if unknown:
        raise ToolError(f"{cannot}: it requires {', '.join(unknown)}, which this AIRLean does not "
                        f"implement; update AIRLean")


def iter_meta(rec: str | Path, notes: list | None = None) -> Iterator[dict]:
    """Lines of `<rec>.meta.jsonl` (none when missing); start lines are format-checked."""
    p = Path(str(rec) + ".meta.jsonl")
    if not p.exists():
        return
    for no, m in read_lines(p, notes):
        if not (isinstance(m.get("pid", 0), int) and isinstance(m.get("epoch", 0), int)):
            raise ToolError(f"corrupt recording: {p}:{no}: pid or epoch is not an integer")
        if m.get("phase") == "start":
            check_format(m, f"{p}:{no}")
        yield m


_hashed: dict = {}      # (path, size, mtime_ns, inode) -> sha256 of the files this process hashed


def file_sha256(path: str | Path) -> str:
    """sha256 of a file, hashed once per version of it (size, mtime, inode) in this process."""
    st = os.stat(path)
    k = (str(path), st.st_size, st.st_mtime_ns, st.st_ino)
    if k not in _hashed:
        h = hashlib.sha256()
        with open(path, "rb") as f:
            while b := f.read(1 << 22):
                h.update(b)
        _hashed[k] = h.hexdigest()
    return _hashed[k]


def resolve_library_path(path: str, rec: str | Path) -> str:
    """Resolve a recording-relative `libs/...` library path against `rec`'s folder."""
    if not path or os.path.isabs(path):
        return path
    cand = Path(rec).resolve().parent / path
    return str(cand.resolve()) if cand.exists() else str(cand)


def check_library(m: dict, where: str, notes: list | None = None, rec: str | Path | None = None) -> None:
    """Refuse (ToolError) the library file of a meta "library" line when its contents are not
    the recorded ones. A file that is gone is only noted: its kernels cannot be read from it."""
    try:
        raw_path, size, want = str(m["path"]), int(m["size"]), str(m["sha256"])
    except (KeyError, TypeError, ValueError) as e:
        raise ToolError(f"corrupt recording: {where}: bad library line: {e!r}") from None
    path = resolve_library_path(raw_path, rec) if rec is not None else raw_path
    import stat as _stat

    from airlean.engine import sandbox as _sandbox
    if _sandbox.untrusted():
        try:
            path = str(_sandbox.library(path))
        except FileNotFoundError:
            _note(notes, f"{raw_path}, a library of the recorded program, is gone ({where})")
            return
        except ValueError as e:
            _note(notes, f"{e} ({where})")
            return
        except OSError as e:
            raise ToolError(f"cannot read {raw_path}, a library of the recorded program: {e}") from None
    try:
        st = os.stat(path)
        if not _stat.S_ISREG(st.st_mode):
            raise ToolError(f"{raw_path} is not a regular file ({where})")
        same = st.st_size == size and file_sha256(path) == want
    except FileNotFoundError:
        _note(notes, f"{raw_path}, a library of the recorded program, is gone ({where})")
        return
    except OSError as e:
        raise ToolError(f"cannot read {raw_path}, a library of the recorded program: {e}") from None
    if not same:
        raise ToolError(f"{raw_path} changed since it was recorded ({where}): its kernels would be "
                        f"analysed in a version that did not run; record the program again")


def _read_meta(rec: str | Path, notes: list | None = None) -> tuple:
    """Read the meta file once for read_dispatches: check the recording's format and its library
    manifest (check_library). Returns (extents, starts, checked, invalid, calls, made):
      * extents: (pid, epoch, buffer_id) -> [(seq_lo, seq_hi, nbytes)] from the "extent" lines
        (storages of aten op results, see airlean/record/pyhook/_airlean_torch_extents.py);
        sequence numbers and buffer addresses mean something only within their process image.
        An image with two start lines (an exec recorded before format 1.1 had epochs) gets none;
      * starts: Counter of the start lines per (pid, epoch);
      * checked: the images whose start line requires "snapshot-validity";
      * invalid: (pid, epoch, seq, buffer_id) of the "invalid" lines, (pid, epoch, seq,
        ("table", index)) of the "table-changed" lines;
      * calls: the images with one start line that have custom-kernel call marks (Lean reads
        them: hazard.bindings.kernel_extents);
      * made: (pid, epoch) -> [{"source", "file"}] of the "airlean:kernel" marks;
      * sites: (pid, epoch) -> [(lo, hi, record)] of the "airlean:at" marks; the record of an
        aten op gets "lib": "torch VERSION" from the image's "airlean:lib" mark (pipeline.owner)."""
    res: dict = {}
    marks, made, sites, views, torch_version = [], {}, {}, {}, {}
    starts: Counter = Counter()
    checked, invalid, libs = set(), set(), set()
    commit_recheck, cb_checked = set(), set()
    for m in iter_meta(rec, notes):
        image = (m.get("pid", 0), m.get("epoch", 0))
        if m.get("phase") == "start":
            starts[image] += 1
            if "snapshot-validity" in (m.get("requires") or ()):
                checked.add(image)
            if m.get("commit_recheck") is True:
                commit_recheck.add(image)
        elif m.get("phase") == "cb-checked" and _nat(m.get("cb")):
            cb_checked.add((*image, int(m["cb"])))
        elif m.get("phase") == "invalid" and _nat(m.get("seq")) and isinstance(m.get("buffer"), str):
            invalid.add((*image, m["seq"], m["buffer"]))
        elif m.get("phase") == "table-changed" and _nat(m.get("seq")) and _nat(m.get("table")):
            invalid.add((*image, m["seq"], ("table", m["table"])))
        elif m.get("phase") == "library":
            k = (str(m.get("path")), str(m.get("sha256")))
            if k not in libs:
                libs.add(k)
                check_library(m, f"{rec}.meta.jsonl", notes, rec=rec)
        elif m.get("phase") == "mark" and str(m.get("label", "")).startswith(ARGS_MARK):
            try:
                r = json.loads(m["label"][len(ARGS_MARK):])
            except (ValueError, RecursionError):
                r = None
            seq = m.get("seq")
            marks.append((image, seq if isinstance(seq, int) else 0, r if isinstance(r, dict) else {}))
        elif m.get("phase") == "mark" and str(m.get("label", "")).startswith(KERNEL_MARK):
            try:
                r = json.loads(m["label"][len(KERNEL_MARK):])
            except (ValueError, RecursionError):
                continue
            if isinstance(r, dict) and isinstance(r.get("file"), str) and (
                    (isinstance(r.get("source"), str) and r["source"]) or
                    (isinstance(r.get("source_prefix"), str) and r["source_prefix"])):
                made.setdefault(image, []).append(r)
        elif m.get("phase") == "mark" and str(m.get("label", "")).startswith(LIB_MARK):
            try:
                v = json.loads(m["label"][len(LIB_MARK):]).get("torch")
            except (ValueError, AttributeError, RecursionError):
                continue
            if isinstance(v, str) and v:
                torch_version[image] = v
        elif m.get("phase") == "mark" and str(m.get("label", "")).startswith(AT_MARK):
            try:
                r = json.loads(m["label"][len(AT_MARK):])
                lo, hi = r.pop("lo"), r.pop("hi")
            except (ValueError, KeyError, TypeError, AttributeError, RecursionError):
                continue
            if type(lo) is int and type(hi) is int and lo < hi and isinstance(r.get("at"), str):
                sites.setdefault(image, []).append((lo, hi, r))
        elif m.get("phase") == "mark" and str(m.get("label", "")).startswith(VIEW_MARK):
            try:
                r = json.loads(m["label"][len(VIEW_MARK):])
                lo, hi, buf, vlist = r["lo"], r["hi"], r["buffer"], r["views"]
            except (ValueError, KeyError, TypeError, AttributeError, RecursionError):
                continue
            if type(lo) is int and type(hi) is int and lo < hi and isinstance(buf, str) and isinstance(vlist, list):
                views.setdefault((*image, buf), []).append((lo, hi, vlist))
        elif m.get("phase") == "extent":
            try:
                e = (int(m["seq_lo"]), int(m["seq_hi"]), int(m["nbytes"]))
                res.setdefault((m.get("pid", 0), m.get("epoch", 0), m["buffer"]), []).append(e)
            except (KeyError, TypeError, ValueError, OverflowError) as err:
                raise ToolError(f"corrupt recording: {rec}.meta.jsonl: bad extent line {m}: "
                                f"{err!r}") from None
    for image, v in torch_version.items():      # an aten op launches PyTorch's own kernels
        for _lo, _hi, r in sites.get(image, ()):
            if str(r.get("op", "")).startswith("aten."):
                r["lib"] = f"torch {v}"
    calls = {m[0] for m in marks if starts[m[0]] <= 1}
    return ({k: v for k, v in res.items() if starts[k[:2]] <= 1}, starts, checked, invalid, calls, made,
            sites, {k: v for k, v in views.items() if starts[k[:2]] <= 1}, commit_recheck, cb_checked)


ROTATED_MARK = "airlean:rotated "  # PATH: GPU work from here on went to recording PATH (airlean/api.py)
ARGS_MARK = "airlean:args "     # a custom-kernel call (airlean/record/pyhook/_airlean_mlx_kernels.py)
KERNEL_MARK = "airlean:kernel "  # a kernel made from Python source (both hooks there)
AT_MARK = "airlean:at "         # Python call site of a range of dispatches (pyhook/_airlean_site.py)
LIB_MARK = "airlean:lib "       # {"torch": VERSION, "mode": BOOL}: the torch hook's, once per process image
VIEW_MARK = "airlean:view "     # non-contiguous/offset input tensor view descriptors (noninterference.py)


def python_site(p: dict | None) -> str:
    """One line for a d.extra["python"] record: 'evaluated at FILE:LINE (mx.eval)' for a lazy
    framework, 'FILE:LINE (aten.log.default in Net.layers.2)' for an op; "" for None."""
    if not p:
        return ""
    if p.get("via"):
        return f"evaluated at {p['at']} ({p['via']})"
    what = " in ".join(str(x) for x in (p.get("op"), p.get("module")) if x)
    return f"{p['at']}" + (f" ({what})" if what else "")


def attach_python_sites(dispatches: list, sites: dict) -> None:
    """Set d.extra["python"] ({"at": "FILE:LINE", and "op", "module" or "via"}) of each
    dispatch inside exactly one range of `sites` ((pid, epoch) -> [(lo, hi, record)])."""
    table: dict = {}
    for image, rs in sites.items():
        rs = sorted(rs, key=lambda r: r[0])
        bad, top = set(), -1          # ranges that overlap another; the one reaching furthest
        for i, (lo, hi, _r) in enumerate(rs):
            if top >= 0 and lo < rs[top][1]:
                bad.update((i, top))
            if top < 0 or hi > rs[top][1]:
                top = i
        good = [r for i, r in enumerate(rs) if i not in bad]
        table[image] = ([r[0] for r in good], good)
    for d in dispatches if table else ():
        los, rs = table.get(d.key()[:2], ((), ()))
        k = bisect.bisect_right(los, d.seq) - 1
        if k >= 0 and d.seq < rs[k][1]:
            d.extra["python"] = rs[k][2]


def _origin(source: str, made: list) -> dict | None:
    """Where recorded source `source` came from: the one kernel made (made: records of the
    "airlean:kernel" marks) whose source text (or truncated prefix) occurs exactly once in
    `source` and exactly once in its Python file. {"file", "file_line", "source_line", "lines"}:
    line source_line + k of `source` is line file_line + k of the file, for k < lines."""
    hits = set()
    for m in made:
        text = m.get("source") or m.get("source_prefix") or ""
        if text and source.count(text) == 1:
            hits.add((text, m["file"], bool(m.get("truncated")), int(m.get("source_len") or 0)))
    if len(hits) != 1:
        return None
    ((text, file, truncated, _slen),) = hits
    try:
        py = Path(file).read_text()
    except (OSError, ValueError):
        return None
    if py.count(text) != 1:
        return None
    out = {"file": file, "file_line": py[:py.index(text)].count("\n") + 1,
           "source_line": source[:source.index(text)].count("\n") + 1, "lines": text.count("\n") + 1}
    if truncated:
        out["truncated"] = True
    return out


def attach_source_origins(dispatches: list, made: dict) -> None:
    """Set d.extra["source_origin"] (_origin) of the dispatches compiled from a source that a
    Python kernel API made in their process image (pipeline.place_in_source uses it)."""
    memo: dict = {}
    for d in dispatches if made else ():
        if d.source and d.key()[:2] in made:
            k = (d.key()[:2], d.source)
            if k not in memo:
                memo[k] = _origin(d.source, made[d.key()[:2]])
            if memo[k]:
                d.extra["source_origin"] = memo[k]


def validity_reasons(image: tuple, seq: int, buffer_ids: list, recorder_line: bool, starts, checked,
                     invalid) -> list:
    """Why the reader takes each binding (by buffer_id) of dispatch `seq` of `image` as inexact,
    whatever the recorder wrote (the policy above): "changed before commit" (a meta "invalid"
    line), "older recorder" (the image's start line does not require snapshot-validity), "no
    start line" (a recorder-written line, with `fmt`, whose image has none), or None: as written."""
    if image in checked:
        return ["changed before commit" if (*image, seq, b) in invalid else None for b in buffer_ids]
    why = "older recorder" if image in starts else "no start line" if recorder_line else None
    return [why] * len(buffer_ids)


def apply_validity(d: Dispatch, recorder_line: bool, starts, checked, invalid,
                   commit_recheck=None, cb_checked=None) -> None:
    """Snapshot validity of one dispatch read from a recording (validity_reasons);
    recorder_line: the line carried `fmt`."""
    image = (d.pid, d.epoch)
    uncommitted = (
        commit_recheck is not None
        and image in commit_recheck
        and d.command_buffer
        and (*image, d.command_buffer) not in (cb_checked or ())
    )
    icb_changed = image in checked and (*image, d.seq, "*icb*") in invalid
    if image in checked and not invalid and not uncommitted:
        return
    if image in checked and (*image, d.seq, "*indirect*") in invalid:
        d.dispatch_kind = "indirect"
        d.grid = (0, 0, 0)
        d.origin = f"{d.origin} indirect(changed-before-commit)".strip()
    if icb_changed:
        d.origin = f"{d.origin} icb(changed-before-commit)".strip()
    bs = d.buffers + d.resources
    render = (d.extra or {}).get("render") if isinstance(d.extra, dict) else None
    r_bufs: list[dict] = []
    if isinstance(render, dict):
        for rk in ("vertex_buffers", "fragment_buffers", "object_buffers", "mesh_buffers"):
            lst = render.get(rk)
            if isinstance(lst, list):
                for rb in lst:
                    if isinstance(rb, dict):
                        r_bufs.append(rb)
        ib = render.get("index_buffer")
        if isinstance(ib, dict):
            r_bufs.append(ib)
    if uncommitted or icb_changed:
        for b in bs:
            b.data_valid = False
        for rb in r_bufs:
            rb["data_valid"] = False
        return
    for b, why in zip(bs, validity_reasons(image, d.seq, [b.buffer_id for b in bs],
                                           recorder_line, starts, checked, invalid)):
        if why:
            b.data_valid = False
    if r_bufs:
        for rb, why in zip(r_bufs, validity_reasons(image, d.seq, [str(rb.get("buffer_id") or "") for rb in r_bufs],
                                                    recorder_line, starts, checked, invalid)):
            if why:
                rb["data_valid"] = False


def attach_views(dispatches: list, views: dict) -> int:
    """Attach recorded input tensor view descriptors (`d.extra["views"][b.index]`) from
    `airlean:view` marks to bindings whose `buffer_id` and `seq` match."""
    n = 0
    for d in dispatches if views else ():
        for b in d.buffers:
            k = (d.pid, d.epoch, b.buffer_id)
            if k not in views:
                continue
            for lo, hi, vlist in views[k]:
                if lo <= d.seq < hi:
                    d.extra.setdefault("views", {})[b.index] = vlist
                    n += 1
                    break
    return n


def attach_output_extents(dispatches: list, ext: dict) -> int:
    """Give bindings without an extent the extent of the op result that occupied their
    MTLBuffer when the dispatch was encoded ("torch-output"). Returns the number attached."""
    n = 0
    for d in dispatches if ext else ():
        for b in d.buffers:
            k = (d.pid, d.epoch, b.buffer_id)
            if b.extent is not None or k not in ext:
                continue
            for lo, hi, nb in ext[k]:
                if lo <= d.seq < hi and (b.alloc_length is None or nb <= b.alloc_length):
                    b.extent, b.extent_src = [0, nb], "torch-output"
                    n += 1
                    break
    return n


def _text(v, blobs: Store | None, texts: dict) -> str:
    """A text the recorder put in the blob store (a "source_blob" id), read once per id."""
    bid = _blob_id(v)
    if blobs is None:
        raise ValueError("the source is in the blob store, which is missing")
    if bid not in texts:
        try:
            texts[bid] = blobs.read(bid, 0, blobs.size(bid)).decode()
        except UnicodeDecodeError:
            raise ValueError("the source is not UTF-8") from None
    return texts[bid]


def _linked(v, blobs: Store | None, texts: dict) -> dict:
    """{"linked_functions", "linked_groups"} of a pipeline with linked functions, from the JSON
    the recorder stored once per pipeline ("linked_blob"), with the texts its entries keep in
    the store ("source_blob", "dag_blob") read in. Shared by the launches of the pipeline."""
    key = ("linked", _blob_id(v))
    if key not in texts:
        try:
            spec = json.loads(_text(v, blobs, texts))
        except (ValueError, RecursionError) as e:
            raise ValueError(f"linked_blob is not valid JSON: {e}") from None
        if not isinstance(spec, dict):
            raise ValueError("linked_blob is not a JSON object")
        lf = spec.get("linked_functions")
        if not isinstance(lf, list):
            raise ValueError("linked_functions is not a list")
        if "linked_groups" in spec and not isinstance(spec["linked_groups"], dict):
            raise ValueError("linked_groups is not an object")
        todo = list(lf)
        while todo:
            e = todo.pop()
            if not isinstance(e, dict):
                raise ValueError("a linked function is not an object")
            for k in ("source", "dag"):
                if k + "_blob" in e:
                    e[k] = _text(e.pop(k + "_blob"), blobs, texts)
            df = e.get("dag_functions")
            if df is not None:
                if not isinstance(df, list):
                    raise ValueError("dag_functions is not a list")
                todo += df
            st = e.get("stitched")
            if st is not None:
                if not isinstance(st, dict):
                    raise ValueError("stitched is not an object")
                sf = st.get("functions")
                if sf is not None:
                    if not isinstance(sf, list):
                        raise ValueError("stitched.functions is not a list")
                    todo += sf
        texts[key] = {k: spec[k] for k in ("linked_functions", "linked_groups") if k in spec}
    return texts[key]


def _resolve_render_blobs(obj: dict, blobs: Store | None, sources: dict) -> None:
    """Resolve `source_blob` and buffer `blob` references inside a recorded `render` dict."""
    render = obj.get("render")
    if not isinstance(render, dict):
        return
    for fnk in ("vertex_function", "fragment_function", "object_function", "mesh_function"):
        fn = render.get(fnk)
        if isinstance(fn, dict) and "source_blob" in fn:
            fn["source"] = _text(fn.pop("source_blob"), blobs, sources)
    buf_dicts = []
    for bk in ("vertex_buffers", "fragment_buffers", "object_buffers", "mesh_buffers"):
        lst = render.get(bk)
        if isinstance(lst, list):
            for b in lst:
                if isinstance(b, dict):
                    buf_dicts.append(b)
    if isinstance(render.get("index_buffer"), dict):
        buf_dicts.append(render["index_buffer"])
    for b in buf_dicts:
        if "blob" not in b:
            continue
        r = b.pop("blob")
        if not isinstance(r, dict):
            raise ValueError(f"bad blob reference {r!r}")
        if blobs is None:
            raise ValueError("a render snapshot is in the blob store, which is missing")
        start, n, off, ln = r["start"], r["len"], b["offset"], b.get("length")
        if not all(type(x) is int and x >= 0 for x in (start, n, off, ln)) or not start <= off <= start + n:
            raise ValueError(f"bad blob reference {r!r}")
        bid = _blob_id(r["id"])
        vis = blobs.read(bid, off - start, min(ln, start + n - off))
        b["data"] = base64.b64encode(vis).decode("ascii")
        if start == 0 and off:
            pre = blobs.read(bid, 0, off)
            b["data_before"] = base64.b64encode(pre).decode("ascii")
        else:
            b["data_before"] = None


def _dispatch(file: tuple, blobs: Store | None, no: int, obj: dict, at: int, meta: tuple,
              sources: dict) -> Dispatch:
    """The dispatch of line `no`, at byte `at`, of recording file `file` (Blob; blobs: its Store;
    meta: _read_meta), with its snapshot validity and its snapshots as Blobs; equal sources are
    one string (an MLX recording repeats a kernel's source on every launch; format 2 stores a
    long one once, "source_blob")."""
    rec = file[0]
    fmt = "fmt" in obj
    if fmt:
        check_format({"format_version": obj.pop("fmt")}, f"{rec}:{no}")
    try:
        _lazy(obj, file, at, blobs)
        if "source_blob" in obj:
            obj["source"] = _text(obj.pop("source_blob"), blobs, sources)
        if "linked_blob" in obj:
            obj.update(_linked(obj.pop("linked_blob"), blobs, sources))
        for lib in dynamic_library_entries(obj):
            if "source_blob" in lib:
                lib["source"] = _text(lib.pop("source_blob"), blobs, sources)
        if isinstance(obj.get("icb_pipelines"), dict):
            for spec in obj["icb_pipelines"].values():
                if not isinstance(spec, dict):
                    continue
                if "source_blob" in spec:
                    spec["source"] = _text(spec.pop("source_blob"), blobs, sources)
                if "linked_blob" in spec:
                    spec.update(_linked(spec.pop("linked_blob"), blobs, sources))
                for lib in dynamic_library_entries(spec):
                    if "source_blob" in lib:
                        lib["source"] = _text(lib.pop("source_blob"), blobs, sources)
        _resolve_render_blobs(obj, blobs, sources)
        d = Dispatch.from_json(obj)
    except (KeyError, TypeError, ValueError, RecursionError) as e:  # binascii.Error is a ValueError
        raise ToolError(f"corrupt recording: {rec}:{no}: not a dispatch: {e!r}") from None
    if d.source is not None and not isinstance(d.source, str):
        raise ToolError(f"corrupt recording: {rec}:{no}: source is not a string")
    if d.source:
        d.source = sources.setdefault(d.source, d.source)
    # strings every launch repeats are kept once (a recording has thousands of launches)
    d.kernel, d.origin, d.library_kind, d.dispatch_kind, d.library_path = map(
        _intern, (d.kernel, d.origin, d.library_kind, d.dispatch_kind, d.library_path))
    for b in d.buffers + d.resources:
        b.buffer_id = _intern(b.buffer_id)
    apply_validity(d, fmt, *meta[1:4], meta[8], meta[9])
    apply_function_tables(d, *meta[2:4])
    return d


def dynamic_library_entries(obj: dict) -> list:
    """The dynamic library entries of a dispatch line (format 2.1): its compile options'
    "libraries", "preloaded_libraries", and the "libraries" of their own compile options."""
    def listed(o: dict, key: str) -> list:
        v = o.get(key) or []
        if not isinstance(v, list):
            raise ValueError(f"{key} is not a list")
        return v

    def libraries(o: dict) -> list:
        opts = o.get("compile_options") or {}
        if not isinstance(opts, dict):
            raise ValueError("compile_options is not an object")
        return listed(opts, "libraries")

    out, todo = [], [*libraries(obj), *listed(obj, "preloaded_libraries")]
    while todo:
        lib = todo.pop()
        if not isinstance(lib, dict):
            raise ValueError("a dynamic library is not an object")
        out.append(lib)
        todo += libraries(lib)
    return out


def apply_function_tables(d: Dispatch, checked, invalid) -> None:
    """The visible function tables of a launch (format 2.1, `function_tables`) are taken as
    recorded only in an image whose start line requires snapshot-validity (its recorder writes
    the "table-changed" lines) and when no such line names one of them: then the origin word
    "function-table(unsupported)" becomes "function-table" (pipeline.link_visible makes the calls
    through them direct). Otherwise they are dropped and the launch stays unanalysed."""
    tables = d.extra.get("function_tables") if isinstance(d.extra, dict) else None
    if not tables:
        return
    image = (d.pid, d.epoch)
    index = [t.get("index") if isinstance(t, dict) else None for t in tables] if isinstance(tables, list) else [None]
    if isinstance(d.origin, str) and image in checked and all(map(_nat, index)) and \
            not any((*image, d.seq, ("table", i)) in invalid for i in index):
        d.origin = _intern(d.origin.replace("function-table(unsupported)", "function-table"))
    else:
        del d.extra["function_tables"]


def _nat(v) -> bool:
    return type(v) is int and v >= 0


def _intern(v):
    return sys.intern(v) if type(v) is str else v


COMPLETED = 4                   # MTLCommandBufferStatusCompleted


def gpu_snapshot_lines(rec: str | Path, notes: list | None = None) -> Iterator[tuple]:
    """(key, line, byte offset of the line) of each line of `<rec>.gpu.jsonl` (none when
    missing): key is the Dispatch.key() it belongs to."""
    p = Path(str(rec) + ".gpu.jsonl")
    if not p.exists():
        return
    for no, g, at in read_lines(p, notes, offsets=True):
        if "icb_call" in g:         # the range of an executeCommandsInBuffer call (icb_ranges)
            continue
        if not (isinstance(g.get("seq"), int) and isinstance(g.get("start"), int) and g["start"] >= 0
                and isinstance(g.get("buffer"), str) and isinstance(g.get("pid", 0), int)
                and isinstance(g.get("epoch", 0), int) and isinstance(g.get("data"), (str, type(None)))
                and (g.get("blob") is None or isinstance(g["blob"], str) and len(g["blob"]) == 32
                     and all(c in "0123456789abcdef" for c in g["blob"])
                     and type(g.get("len")) is int and g["len"] >= 0)
                and isinstance(g.get("unordered", []), list)
                and all(isinstance(q, int) for q in g.get("unordered", []))):
            raise ToolError(f"corrupt recording: {p}:{no}: not a GPU snapshot")
        yield (g.get("pid", 0), g.get("epoch", 0), g["seq"]), g, at


class IcbDescriptor(NamedTuple):
    """Validated MTLIndirectCommandBufferDescriptor metadata recorded for a GPU-written ICB."""
    command_types: int
    inherit_buffers: bool
    inherit_pipeline_state: bool
    max_kernel_buffer_bind_count: int
    max_kernel_tgmem_bind_count: int = 0
    support_ray_tracing: bool = False
    max_count: int = 0
    options: int = 0


class IcbExecSpec(NamedTuple):
    """Parsed `icb_exec` dispatch metadata for Stage A GPU-written ICB replay."""
    icb_id: str
    descriptor: IcbDescriptor
    range: tuple[int, int] | None            # (location, length) when direct
    indirect_range: tuple[str, int] | None   # (buffer_id, offset) when GPU indirect range
    how: str
    resource_usages: dict[str, int]
    heaps_used: bool = False
    has_cpu_commands: bool = False
    post_write_blit: bool = False
    has_icb_copy: bool = False
    producer_seqs: tuple[tuple[int, int], ...] = ()


# MTLIndirectCommandTypeConcurrentDispatch (1<<5 = 32) | ConcurrentDispatchThreads (1<<6 = 64)
ICB_COMPUTE_COMMAND_TYPES = (1 << 5) | (1 << 6)
ICB_MAX_BIND_COUNT = 31
ICB_MAX_COMMAND_COUNT = 1 << 24


def validate_icb_descriptor(raw: object) -> tuple[IcbDescriptor | None, str]:
    """Validate a recorded `MTLIndirectCommandBufferDescriptor` dict.
    Returns `(IcbDescriptor, '')` on success or `(None, reason)` if invalid/unsupported."""
    if not isinstance(raw, dict):
        return None, "missing ICB descriptor"
    ct = raw.get("command_types")
    if not _nat(ct) or ct == 0:
        return None, f"invalid ICB command_types {ct!r}"
    if (ct & ICB_COMPUTE_COMMAND_TYPES) == 0 or (ct & ~ICB_COMPUTE_COMMAND_TYPES) != 0:
        return None, f"unsupported non-compute ICB command_types {ct:#x}"
    inh_buf = raw.get("inherit_buffers")
    inh_pso = raw.get("inherit_pipeline_state")
    if type(inh_buf) is not bool or type(inh_pso) is not bool:
        return None, "ICB inherit_buffers / inherit_pipeline_state must be booleans"
    max_buf = raw.get("max_kernel_buffer_bind_count", 0)
    if not _nat(max_buf) or max_buf > ICB_MAX_BIND_COUNT:
        return None, f"invalid ICB max_kernel_buffer_bind_count {max_buf!r}"
    max_tg = raw.get("max_kernel_tgmem_bind_count", 0)
    if not _nat(max_tg) or max_tg > ICB_MAX_BIND_COUNT:
        return None, f"invalid ICB max_kernel_tgmem_bind_count {max_tg!r}"
    rt = raw.get("support_ray_tracing", False)
    if type(rt) is not bool:
        return None, f"invalid ICB support_ray_tracing {rt!r}"
    max_cnt = raw.get("max_count")
    if not _nat(max_cnt) or max_cnt == 0 or max_cnt > ICB_MAX_COMMAND_COUNT:
        return None, f"invalid ICB max_count {max_cnt!r}"
    opts = raw.get("options", 0)
    if not _nat(opts):
        return None, f"invalid ICB options {opts!r}"
    return IcbDescriptor(
        command_types=ct,
        inherit_buffers=inh_buf,
        inherit_pipeline_state=inh_pso,
        max_kernel_buffer_bind_count=max_buf,
        max_kernel_tgmem_bind_count=max_tg,
        support_ray_tracing=rt,
        max_count=max_cnt,
        options=opts,
    ), ""


def parse_icb_exec(d: Dispatch) -> tuple[IcbExecSpec | None, str]:
    """Parse and validate a GPU-written `icb_exec` dispatch record.
    Returns `(IcbExecSpec, '')` on success or `(None, reason)` on malformed/unsupported metadata."""
    if d.dispatch_kind != "icb_exec":
        return None, f"not an icb_exec dispatch ({d.dispatch_kind!r})"
    meta = (d.extra or {}).get("icb_exec")
    if not isinstance(meta, dict):
        return None, "missing icb_exec metadata"
    icb_id = meta.get("icb")
    if not isinstance(icb_id, str) or not icb_id:
        return None, "missing ICB id"
    desc, why = validate_icb_descriptor(meta.get("descriptor"))
    if desc is None:
        return None, why
    raw_rg = meta.get("range")
    raw_irg = meta.get("indirect_range")
    rg: tuple[int, int] | None = None
    irg: tuple[str, int] | None = None
    if raw_rg is not None and raw_irg is not None:
        return None, "icb_exec specifies both range and indirect_range"
    if raw_rg is not None:
        if not (isinstance(raw_rg, list) and len(raw_rg) == 2 and all(_nat(x) for x in raw_rg)):
            return None, f"invalid icb_exec range {raw_rg!r}"
        if raw_rg[0] + raw_rg[1] > desc.max_count:
            return None, f"icb_exec range [{raw_rg[0]}, {raw_rg[0] + raw_rg[1]}) exceeds max_count {desc.max_count}"
        rg = (raw_rg[0], raw_rg[1])
    elif raw_irg is not None:
        if not (isinstance(raw_irg, dict) and isinstance(raw_irg.get("buffer"), str)
                and raw_irg["buffer"] and _nat(raw_irg.get("offset"))):
            return None, f"invalid icb_exec indirect_range {raw_irg!r}"
        irg = (raw_irg["buffer"], raw_irg["offset"])
    else:
        return None, "icb_exec missing range and indirect_range"
    usages_raw = meta.get("resource_usages") or {}
    if not isinstance(usages_raw, dict):
        return None, "invalid icb_exec resource_usages"
    usages: dict[str, int] = {}
    for k, v in usages_raw.items():
        if not isinstance(k, str) or not _nat(v):
            return None, f"invalid icb_exec resource usage {k!r}: {v!r}"
        usages[k] = v
    prods_raw = meta.get("producer_seqs") or []
    prods: list[tuple[int, int]] = []
    if isinstance(prods_raw, list):
        for p in prods_raw:
            if isinstance(p, (list, tuple)) and len(p) == 2 and _nat(p[0]) and _nat(p[1]):
                prods.append((p[0], p[1]))
    return IcbExecSpec(
        icb_id=icb_id,
        descriptor=desc,
        range=rg,
        indirect_range=irg,
        how=str(meta.get("how") or "range"),
        resource_usages=usages,
        heaps_used=bool(meta.get("heaps_used", False)),
        has_cpu_commands=bool(meta.get("has_cpu_commands", False)),
        post_write_blit=bool(meta.get("post_write_blit", False)),
        has_icb_copy=bool(meta.get("has_icb_copy", False)),
        producer_seqs=tuple(prods),
    ), ""


class IcbRange(NamedTuple):
    """An executeCommandsInBuffer call whose range the GPU wrote (format 2.3, icb_ranges)."""
    range: tuple | None      # [lo, hi): the commands it ran; None: not known
    why: str                    # why not known
    cmds: tuple                 # (index, seq) of the commands recorded for it
    unseen: tuple               # runs [lo, hi) of its commands the recorder did not see encoded

    def gone(self) -> set:
        """The seqs of its recorded commands known not to have run."""
        if self.range is None:
            return set()
        return {q for i, q in self.cmds if not self.range[0] <= i < self.range[1]}


def _icb_line(g: dict) -> bool:
    """Whether a gpu.jsonl line of an executeCommandsInBuffer call has its fields."""
    def runs(v):
        return isinstance(v, list) and all(isinstance(r, list) and len(r) == 2 and all(_nat(x) for x in r)
                                           and r[0] < r[1] for r in v)
    return (_nat(g.get("icb_call")) and _nat(g.get("count")) and _nat(g.get("start"))
            and isinstance(g.get("buffer"), str) and _nat(g.get("pid", 0)) and _nat(g.get("epoch", 0))
            and runs(g.get("unseen")) and isinstance(g.get("cmds"), list)
            and all(isinstance(c, list) and len(c) == 2 and all(_nat(x) for x in c) for c in g["cmds"])
            and isinstance(g.get("unordered", []), list)
            and all(isinstance(q, int) and not isinstance(q, bool) for q in g.get("unordered", []))
            and (g.get("blob") is None or isinstance(g["blob"], str) and len(g["blob"]) == 32
                 and all(c in "0123456789abcdefABCDEF" for c in g["blob"]) and _nat(g.get("len"))))


_icb_cache: dict = {}


def icb_ranges(rec: str | Path, notes: list | None = None) -> dict:
    """(pid, epoch, call) -> IcbRange of each executeCommandsInBuffer call whose range the GPU
    wrote (format 2.3, docs/recording-format.md): its commands were recorded as candidates
    ("icb_range_pending" {call, cmd} on their dispatch lines, "icb_pending" on their events) and
    `<rec>.gpu.jsonl` has the GPU copy of its range (location, length as uint32), taken right
    before the call. The range is known only from a copy whose command buffer completed, that
    nothing ran unordered with ("unordered") and that lies within the indirect command buffer;
    else `why` says what is missing. A call without such a line (its command buffer never
    completed) is not in the result: its candidates are not known to have run either."""
    p = Path(str(rec) + ".gpu.jsonl")
    if not p.exists():
        return {}
    key = (str(p), _stamp(p))
    if key in _icb_cache:
        return _icb_cache[key]
    out, blobs = {}, None
    for no, g in read_lines(p, notes):
        if "icb_call" not in g:
            continue
        if not _icb_line(g):
            raise ToolError(f"corrupt recording: {p}:{no}: not the range copy of an indirect command buffer call")
        rng, why = None, ""
        if g.get("status") != COMPLETED or g.get("blob") is None or g.get("len") != 8:
            why = "the GPU copy of its range is missing (its command buffer did not complete)"
        elif g.get("unordered"):
            why = "dispatches that ran unordered with the GPU copy of its range may have changed it"
        else:
            blobs = blobs or open_store(rec, notes)
            if blobs is None:
                raise ToolError(f"corrupt recording: the range copy of call {g['icb_call']} is in the blob "
                                f"store, which is missing")
            lo, n = struct.unpack("<2I", blobs.read(_blob_id(g["blob"]), 0, 8))
            if lo + n > g["count"]:
                why = f"its range [{lo}, {lo + n}) is past the {g['count']} commands of the buffer"
            else:
                rng = (lo, lo + n)
        k = (g.get("pid", 0), g.get("epoch", 0), g["icb_call"])
        if k in out:
            raise ToolError(f"corrupt recording: {p}:{no}: a second range copy of call {k[2]}")
        out[k] = IcbRange(rng, why, tuple(map(tuple, g["cmds"])), tuple(map(tuple, g["unseen"])))
    if len(_icb_cache) > 8:
        _icb_cache.clear()
    _icb_cache[key] = out
    return out


def icb_ran(pending, image: tuple, ranges: dict, where: str = "") -> bool:
    """Whether a command recorded as a candidate ran: `pending` the "icb_range_pending" {call,
    cmd} of its dispatch line (None: not a candidate, it ran), `image` (pid, epoch), `ranges`:
    icb_ranges."""
    if pending is None:
        return True
    if not (isinstance(pending, dict) and _nat(pending.get("call")) and _nat(pending.get("cmd"))):
        raise ToolError(f"corrupt recording: {where}: icb_range_pending {pending!r}")
    r = ranges.get((*image, pending["call"]))
    return r is not None and r.range is not None and r.range[0] <= pending["cmd"] < r.range[1]


def icb_event_kept(e: dict, ranges: dict) -> bool:
    """Whether an event of a call whose range the GPU wrote ("icb_pending" [lo, hi), the commands
    it stands for) is kept: a dispatch when its command ran (icb_ran), a barrier unless the range
    is known and misses it (an unknown one may have run: a barrier only orders)."""
    p = e.get("icb_pending")
    if p is None:
        return True
    call = e.get("icb_call")
    if not (isinstance(p, list) and len(p) == 2 and all(_nat(x) for x in p) and p[0] < p[1] and _nat(call)):
        raise ValueError(f"icb_pending {p!r}")
    r = ranges.get((e.get("pid", 0), e.get("epoch", 0), call))
    if r is None or r.range is None:
        return e.get("ev") != "dispatch"
    return r.range[0] < r.range[1] and p[0] < r.range[1] and r.range[0] < p[1]


def _gpu_copy(g: dict, src: tuple, blobs: Store | None) -> tuple | None:
    """(buffer_id, start, its bytes as a Blob, unordered seqs) of a usable GPU snapshot line
    (its command buffer completed), else None; src: Blob.src of the line; blobs: the Store."""
    if g.get("status") != COMPLETED or g.get("data") is None and g.get("blob") is None:
        return None
    if g.get("blob") is not None:
        if blobs is None:
            raise ToolError(f"corrupt recording: the GPU snapshot of seq {g['seq']} is in the blob "
                            f"store, which is missing")
        data = Blob(("pack", blobs.file, _blob_id(g["blob"])), 0, g["len"])
    else:
        data = Blob(src, 0, _b64_len(g["data"]))
    return g["buffer"], g["start"], data, tuple(g.get("unordered", ()))


def _gpu_copies(rec, blobs: Store | None, notes: list | None = None) -> Iterator[tuple]:
    """(Dispatch.key(), _gpu_copy()) of the lines of `<rec>.gpu.jsonl`."""
    p = str(rec) + ".gpu.jsonl"
    file = (p, _stamp(p)) if os.path.exists(p) else None
    for key, g, at in gpu_snapshot_lines(rec, notes):
        yield key, _gpu_copy(g, ("gpu", file, at), blobs)


def _gpu_allowed(d: Dispatch, checked, invalid, commit_recheck=None, cb_checked=None) -> bool:
    """Whether GPU snapshots (buffer copies or indirect_args) may be applied to `d`."""
    image = (d.pid, d.epoch)
    if image not in checked:
        return False
    if (commit_recheck is not None and image in commit_recheck and d.command_buffer
            and (*image, d.command_buffer) not in (cb_checked or ())):
        return False
    return (*image, d.seq, "*icb*") not in invalid


def _gpu_marked(d: Dispatch, checked, invalid, commit_recheck=None, cb_checked=None) -> list:
    """The bindings of `d` whose snapshot is a GPU copy the reader may apply."""
    if not _gpu_allowed(d, checked, invalid, commit_recheck, cb_checked):
        return []
    image = (d.pid, d.epoch)
    return [b for b in d.buffers + d.resources
            if b.extra.get("snap") == "gpu" and (*image, d.seq, b.buffer_id) not in invalid]


def _copy_covers(b, start: int, length: int) -> int | None:
    """Bytes of binding `b` covered by a copy of `[start, start + length)`, or None when the copy
    does not touch `b` (including a 0-byte right-edge touch for a non-empty binding)."""
    k = b.offset - start
    if k < 0 or k > length or (b.length > 0 and k == length):
        return None
    return min(b.length, length - k)


def _overlay(b, start: int, data, unordered: tuple) -> bool:
    """Give binding b the GPU copy `data` (bytes or LazyBytes) of bytes [start, start + len(data))
    of its MTLBuffer; not valid when dispatches ran unordered with it. False when the copy does
    not touch `b`."""
    k = b.offset - start
    if k < 0 or k > len(data) or (b.length > 0 and k == len(data)):
        return False
    b.data = sub(data, k, b.length)
    b.data_before = sub(data, 0, k) if start == 0 and k else None
    b.data_valid = not unordered
    if unordered:
        b.extra["unordered"] = list(unordered)
    else:
        b.extra.pop("unordered", None)
    return True


def apply_gpu_snapshots(ds: list, copies, checked, invalid,
                        commit_recheck=None, cb_checked=None) -> None:
    """Apply GPU snapshots, (Dispatch.key(), _gpu_copy()) pairs, to the marked bindings of
    dispatches `ds`. A binding takes the copy whose start is closest below its offset (a window
    starts there), skipping an `indirect_args` copy only when another usable copy covers strictly
    more bytes of the binding. An indirect dispatch whose arguments were not final at encode time
    ("indirect_args" {buffer, offset[, len]}) takes its grid (len 24: and threads per
    threadgroup, Metal 4 dispatchThreadsWithIndirectBuffer:) from their copy, unless other
    dispatches may have run between the copy and it ("unordered")."""
    marked: dict = {}
    indirect: dict = {}
    for d in ds:
        bs = _gpu_marked(d, checked, invalid, commit_recheck, cb_checked)
        if bs:
            marked[d.key()] = bs
        if d.dispatch_kind == "indirect" and isinstance(d.extra.get("indirect_args"), dict) \
                and _gpu_allowed(d, checked, invalid, commit_recheck, cb_checked):
            indirect[d.key()] = d
    by_key: dict = {}
    for key, c in copies:
        if c and (key in marked or key in indirect):
            by_key.setdefault(key, []).append(c)
    for key, cs in by_key.items():
        d = indirect.get(key)
        ia = None
        if d is not None:
            a = d.extra["indirect_args"]
            n = a.get("len", 12)        # 24: a Metal 4 dispatchThreadsWithIndirectBuffer: (grid, tpt)
            if type(n) is int and n in (12, 24) and isinstance(a.get("buffer"), str) and _nat(a.get("offset")):
                ia = (a["buffer"], a["offset"], n)
                for c in cs:
                    if (c[0], c[1], len(c[2])) == ia and not c[3]:
                        raw = c[2].get()
                        if len(raw) != n:
                            raise ToolError(
                                f"corrupt recording: indirect_args GPU copy holds {len(raw)} bytes, not {n}"
                            )
                        words = struct.unpack(f"<{n // 4}I", raw)
                        d.grid = words[:3]
                        if n == 24:
                            d.threads_per_threadgroup = words[3:]
                        d.dispatch_kind = "threads" if n == 24 else "threadgroups"
                        d.origin = d.origin.replace("indirect(unresolved)", "indirect(resolved-on-gpu)")
        for b in marked.get(key, ()):
            touching = [(c, cov) for c in cs if c[0] == b.buffer_id
                        and (cov := _copy_covers(b, c[1], len(c[2]))) is not None]
            max_cov = max((cov for _, cov in touching), default=-1)
            best_start = -1
            for c, cov in touching:
                if ia is not None and (c[0], c[1], len(c[2])) == ia and max_cov > cov:
                    continue
                if best_start < c[1] and _overlay(b, *c[1:]):
                    best_start = c[1]


def _shared_blobs_path(rec) -> str | None:
    """Return `blobs_path` from `<rec>.meta.jsonl`'s `start` line when present (never outside the
    recording's directory under --untrusted)."""
    mp = str(rec) + ".meta.jsonl"
    if not os.path.exists(mp):
        return None
    cap = MAX_LINE_BYTES
    if os.environ.get("AIRLEAN_MAX_LINE_BYTES"):
        try:
            cap = int(os.environ["AIRLEAN_MAX_LINE_BYTES"])
        except ValueError:
            pass
    try:
        with open(mp, "rb") as f:
            while True:
                raw = f.readline(cap + 1)
                if not raw:
                    break
                if len(raw) > cap and not raw.endswith(b"\n"):
                    return None
                s = raw.strip()
                if not s:
                    continue
                try:
                    m = json.loads(s)
                except (ValueError, RecursionError):
                    continue
                if isinstance(m, dict) and m.get("phase") == "start":
                    bp = m.get("blobs_path")
                    if isinstance(bp, str) and bp:
                        from airlean.engine import sandbox
                        if sandbox.untrusted():
                            try:
                                Path(bp).resolve().relative_to(Path(rec).resolve().parent)
                            except (OSError, ValueError, RuntimeError):
                                return None
                        return bp
    except OSError:
        return None
    return None


def open_store(rec, notes: list | None = None) -> Store | None:
    """The Store of recording `rec` (`<rec>.blobs`, or a shared `blobs_path` recorded in meta)."""
    import stat as _stat

    from airlean.engine import sandbox
    untrusted = sandbox.untrusted()

    def _allowed_untrusted(path: str) -> str | None:
        parent = Path(rec).parent
        try:
            if parent.is_symlink():
                return None
            rparent = parent.resolve(strict=True)
            rpath = Path(path).resolve(strict=True)
            rpath.relative_to(rparent)
            if not _stat.S_ISREG(os.stat(rpath).st_mode):
                return None
            return str(rpath)
        except (OSError, ValueError, RuntimeError):
            return None

    p = str(rec) + ".blobs"
    if untrusted:
        if os.path.lexists(p):
            rp = _allowed_untrusted(p)
            return store((rp, _stamp(rp)), notes) if rp else None
    elif os.path.exists(p):
        return store((p, _stamp(p)), notes)
    sp = _shared_blobs_path(rec)
    if not sp:
        return None
    if untrusted:
        rp = _allowed_untrusted(sp)
        return store((rp, _stamp(rp)), notes) if rp else None
    if os.path.exists(sp):
        return store((sp, _stamp(sp)), notes)
    return None


BATCH = 1024                    # dispatches iter_dispatches completes at a time


def iter_dispatches(rec: str | Path, notes: list | None = None) -> Iterator[Dispatch]:
    """The dispatches of a recording, in file order, as a stream: with their snapshot validity,
    GPU snapshots, extents and Python sites, and snapshots as Blobs (loaded when a binding's data
    is first read). The meta file is read first, so a recording of a newer format or with a
    changed library is refused before decoding. Memory holds BATCH dispatches at a time, plus
    the meta file's marks and an index of the GPU snapshot lines."""
    meta = _read_meta(rec, notes)
    sources: dict = {}
    file = (str(rec), _stamp(rec))
    blobs = open_store(rec, notes)
    copies: dict = {}               # Dispatch.key() -> [_gpu_copy()], in file order
    for key, c in _gpu_copies(rec, blobs, notes):
        if c:
            copies.setdefault(key, []).append(c)
    ranges = icb_ranges(rec, notes)
    gone = {(p, e, q) for (p, e, _), r in ranges.items() for q in r.gone()}
    if gone:                        # commands that did not run ran unordered with no copy
        copies = {k: [(*c[:3], tuple(q for q in c[3] if (*k[:2], q) not in gone)) for c in cs]
                  for k, cs in copies.items()}
    ext: list = []                  # the kernel-arg extents, asked of Lean at the first launch
    batch: list = []
    for no, obj, at in read_lines(rec, notes, offsets=True):
        if not ran(obj, ranges, f"{rec}:{no}"):
            continue                # an indirect command not known to have run (icb_ranges)
        batch.append((at, _dispatch(file, blobs, no, obj, at, meta, sources)))
        if len(batch) == BATCH:
            yield from _complete(rec, batch, copies, ext, meta, notes)
            batch = []
    yield from _complete(rec, batch, copies, ext, meta, notes)


def ran(obj: dict, ranges: dict, where: str = "") -> bool:
    """Whether dispatch line `obj` ran (icb_ran; ranges: icb_ranges of its recording)."""
    p = obj.get("icb_range_pending")
    if p is None:
        return True
    pid = obj.get("pid", pid_of_origin(str(obj.get("origin", ""))))
    epoch = obj.get("epoch", 0)
    if not (type(pid) is int and type(epoch) is int):
        raise ToolError(f"corrupt recording: {where}: pid or epoch is not an integer")
    return icb_ran(p, (pid, epoch), ranges, where)


def _complete(rec, batch: list, copies: dict, ext: list, meta: tuple, notes: list | None) -> list:
    """The dispatches of `batch` ([(byte offset, dispatch)]) with what the meta and GPU files say
    about them (iter_dispatches). ext: [] until the extents of custom-kernel arrays are read."""
    ds = [d for _at, d in batch]
    apply_gpu_snapshots(ds, ((d.key(), c) for d in ds for c in copies.get(d.key(), ())),
                        meta[2], meta[3], meta[8], meta[9])
    if meta[4] and any(d.kernel.startswith("custom_kernel_") and d.source for d in ds):
        if not ext:
            from airlean.hazard.bindings import kernel_extents
            ext.append(kernel_extents(rec, notes))
        _attach_kernel_extents(batch, ext[0])
    attach_source_origins(ds, meta[5])
    attach_python_sites(ds, meta[6])
    attach_views(ds, meta[7])
    attach_output_extents(ds, meta[0])
    return ds


def _attach_kernel_extents(batch: list, ext: dict) -> None:
    """Give the bindings of `mx.fast.metal_kernel` launches the extent Lean read for them
    ("kernel-arg", hazard.bindings.kernel_extents) when the line is the one Lean read."""
    for at, d in batch:
        for k, i, lo, hi in ext.get(at, ()):
            b = d.buffers[k] if k < len(d.buffers) else None
            if b is not None and b.index == i and b.extent is None:
                b.extent, b.extent_src = [lo, hi], "kernel-arg"


def read_dispatches(rec: str | Path, notes: list | None = None) -> list[Dispatch]:
    """The dispatches of a recording as a list (iter_dispatches)."""
    return list(iter_dispatches(rec, notes))


def read_without_snapshots(rec: str | Path, notes: list | None = None) -> tuple:
    """(dispatches, full): the dispatches of a recording as read_dispatches gives them but
    without snapshots (`data` and `data_before` None), and full(d) -> dispatch d of that list
    with its snapshots. For a reader that must not see the bytes of most dispatches
    (airlean/hazard/). Only the Blobs of the snapshots are kept besides the list."""
    bare, snaps = [], {}
    for d in iter_dispatches(rec, notes):
        bs = d.buffers + d.resources
        if any(stored(b) is not None or stored(b, "data_before") is not None for b in bs):
            snaps[id(d)] = [(stored(b), stored(b, "data_before")) for b in bs]
            for b in bs:
                b.data = b.data_before = None
        bare.append(d)

    def full(d: Dispatch) -> Dispatch:
        s = snaps.get(id(d))
        if s is None:
            return d
        n = len(d.buffers)
        return replace(d, buffers=[replace(b, data=x, data_before=y) for b, (x, y) in zip(d.buffers, s)],
                       resources=[replace(b, data=x, data_before=y) for b, (x, y) in zip(d.resources, s[n:])])
    return bare, full


def write_failures(rec: str | Path, notes: list | None = None) -> list[str]:
    """One reason per file of the recording that lost lines: the recorder could not write them
    (meta "note" lines, what "write-failed"), so the recording is incomplete."""
    lost: dict = {}         # file -> [count, first few seq / n]
    for m in iter_meta(rec, notes):
        if m.get("phase") == "note" and m.get("what") == "write-failed":
            c = lost.setdefault(str(m.get("file", "?")), [0, []])
            c[0] += 1
            if len(c[1]) < 5 and ("seq" in m or "n" in m):     # a meta line has neither
                c[1].append(str(m.get("seq", m.get("n"))))
    return [f"the recorder could not write {n} {'record(s)' if f == 'blobs' else 'line(s)'} of the {f} file"
            + (f" ({'n' if f == 'events' else 'seq'} {', '.join(ids)}{', ...' if n > len(ids) else ''})"
               if ids else "") + "; the recording is incomplete" for f, (n, ids) in sorted(lost.items())]


def missing(seen, lo: int | None = None, hi: int | None = None) -> list[tuple[int, int]]:
    """The runs [a, b] (inclusive) of the integers in [lo, hi) not in `seen` (a sorted iterable,
    repeats allowed); lo and hi default to the first seen value and one past the last."""
    out, nxt = [], lo
    for v in seen:
        if nxt is not None and v > nxt:
            out.append((nxt, v - 1))
        nxt = v + 1 if nxt is None else max(nxt, v + 1)
    if hi is not None and nxt is not None and hi > nxt:
        out.append((nxt, hi - 1))
    return out


def runs(vals) -> list[tuple[int, int]]:
    """The runs [a, b] (inclusive) of consecutive integers in `vals` (a sorted iterable)."""
    out: list = []
    for v in vals:
        if out and v <= out[-1][1] + 1:
            out[-1] = (out[-1][0], max(v, out[-1][1]))
        else:
            out.append((v, v))
    return out


def fmt_runs(rs: list, limit: int = 4) -> str:
    """'3, 7-9, ...' for runs from missing() or runs()."""
    s = ", ".join(str(a) if a == b else f"{a}-{b}" for a, b in rs[:limit])
    return s + (", ..." if len(rs) > limit else "")


def _version(v) -> tuple:
    try:
        return tuple(int(x) for x in str(v).split("."))
    except ValueError:
        return (0,)


def meta_images(rec: str | Path, notes: list | None = None) -> dict:
    """(pid, epoch) -> what the meta file says about that process image: "starts", its number
    of start lines; "start" and "exit", the "dispatches" count of its start and exit (or exec)
    line (None: no such line, or an image with two start lines, i.e. an exec recorded before
    epochs); "exited", whether it ended with an exit or exec line; "execs", whether its recorder
    writes exec lines (format 1.2); "lost", the `seq` and "lost_n" the `n` of lines the recorder
    could not write; "children", (path, why) -> count of its "unrecorded-child" notes; "late",
    whether it has a "late-load" note; "invalid", its number of "invalid" lines; "unrecorded",
    the `unsupported` entries of its exit line that name GPU work the recorder did not record;
    "rotated", the paths of its ROTATED_MARK marks (the process went on recording into another
    file, airlean.check / capture, which analysed that part there);
    "torch_mode", whether its torch hook ran PyTorch under the recorder's dispatch mode (the
    "mode" of its LIB_MARK mark);
    "validation", the messages of its "api-validation" notes (Metal's API validation layer,
    record(api_validation=True)); "late_residency", the seqs of launches whose encoder made
    resources resident after them ("late-residency" notes); "census", the API census of its exit line (MTLREC_CENSUS=1): {"calls":
    {(class, selector): calls} of the Metal methods the recorder does not hook that the program
    called, "complete": whether every method of the classes it met was counted}, or None (no
    census: not asked for, malformed, or the image ended without an exit line)."""
    res: dict = {}
    for m in iter_meta(rec, notes):
        ph, what = m.get("phase"), m.get("what")
        label = str(m.get("label", "")) if ph == "mark" else ""
        if ph not in ("start", "exit", "crashed", "exec", "exec-failed", "note", "invalid") and \
                not label.startswith((ROTATED_MARK, LIB_MARK)):
            continue
        im = res.setdefault((m.get("pid", 0), m.get("epoch", 0)),
                            dict(starts=0, start=None, exit=None, exited=False, crashed=False,
                                 crash_signal=None, active_cbs=None, execs=False, lost=set(),
                                 lost_n=set(), children=Counter(), late=False, invalid=0,
                                 unrecorded=set(), rotated=[], census=None, validation=[],
                                 late_residency=set(), torch_mode=False))
        v = m.get("dispatches")
        v = v if type(v) is int else None
        if ph == "start":
            im["starts"] += 1
            im["start"] = v
            im["execs"] = _version(m.get("format_version", 0)) >= (1, 2)
        elif ph in ("exit", "exec"):
            im["exited"], im["exit"] = True, v
            u = m.get("unsupported")
            if isinstance(u, list):
                im["unrecorded"].update(x for x in u if isinstance(x, str) and any(w in x for w in UNRECORDED))
            im["census"] = _census(m.get("census")) if ph == "exit" else None
        elif ph == "crashed":
            im["crashed"] = True
            im["crash_signal"] = str(m.get("signal") or "signal")
            im["exit"] = v
            if isinstance(m.get("active_cbs"), int):
                im["active_cbs"] = m["active_cbs"]
        elif ph == "exec-failed":       # the image goes on: its exit line is still to come
            im["exited"], im["exit"] = False, None
        elif ph == "invalid":
            im["invalid"] += 1
        elif what == "write-failed":
            for f, num, key in (("dispatches", "seq", "lost"), ("events", "n", "lost_n")):
                if m.get("file") == f and type(m.get(num)) is int:
                    im[key].add(m[num])
        elif what == "unrecorded-child":
            path, why = str(m.get("path", "?")), str(m.get("why", ""))
            base = path.rsplit("/", 1)[-1]
            progs = why == "protected" and base in SHELLS and _gpu_free_shell(m)
            helper = (
                why in ("protected", "hardened")
                and base in NO_GPU_HELPERS
                and ".." not in path.split("/")
                and posixpath.normpath(path).startswith(NO_GPU_HELPER_PREFIXES)
            )
            if progs:
                im["children"][(f"{path} -c {' '.join(progs)}", "gpu-free")] += 1
            elif helper:
                im["children"][(path, "gpu-free")] += 1
            else:
                im["children"][(path, why)] += 1
        elif what == "late-load":
            im["late"] = True
        elif what == "api-validation" and isinstance(m.get("message"), str):
            im["validation"].append(m["message"])
        elif what == "late-residency" and isinstance(m.get("seqs"), list):
            im["late_residency"].update(x for x in m["seqs"] if type(x) is int)
        elif what == "rotated" and isinstance(m.get("path"), str):
            if m["path"] not in im["rotated"]:
                im["rotated"].append(m["path"])
        elif label.startswith(LIB_MARK):
            try:
                im["torch_mode"] = json.loads(label[len(LIB_MARK):]).get("mode") is True
            except (ValueError, AttributeError, RecursionError):
                pass
        elif label:
            rp = label[len(ROTATED_MARK):]
            if rp not in im["rotated"]:
                im["rotated"].append(rp)
    for im in res.values():
        if im["starts"] > 1:
            im["start"] = im["exit"] = None
    return res


# Programs that never use the GPU: a compiler (MLX's CPU `mx.compile` runs `g++` through popen)
# and system queries. Bare names, or a path in these directories.
NO_GPU_PROGRAMS = {"cc", "c++", "gcc", "g++", "clang", "clang++", "sysctl", "uname"}
NO_GPU_DIRS = ("/bin/", "/sbin/", "/usr/bin/", "/usr/sbin/")
# System Metal shader-compiler XPC helper (CPU compilation only; never submits GPU compute).
NO_GPU_HELPERS = {"MTLCompilerService"}
NO_GPU_HELPER_PREFIXES = ("/System/Library/",)
SHELLS = {"sh", "bash", "zsh", "dash", "ksh"}
REDIRECTIONS = {"<", ">", ">>", ">&", "<&", "&>", "&>>", ">|", "<>"}


def _gpu_free_shell(note: dict) -> list:
    """The programs a protected shell child started as `sh -c CMD` runs, in order, when every one
    is in NO_GPU_PROGRAMS (its unrecorded work then has no GPU work); else []. The note's `cmd` is
    CMD, `cmd_len` its length in bytes before the recorder cut it to fit. Anything the shell could
    expand into another program (substitution, variables, subshells, groups, `#`), an assignment
    or redirection before a command, or a cut CMD makes it []. An operator other than a plain
    redirection counts as a command separator."""
    cmd = note.get("cmd")
    if not isinstance(cmd, str) or note.get("cmd_len") != len(cmd.encode(errors="replace")) or \
            any(c in cmd for c in "$`(){}#\n"):
        return []
    lex = shlex.shlex(cmd, posix=True, punctuation_chars=";&|<>")
    lex.whitespace_split = True
    try:
        words = list(lex)
    except ValueError:                  # an unclosed quote
        return []
    progs, first = [], True
    for w in words:
        if w and all(c in ";&|<>" for c in w):     # an operator: any but a plain redirection
            first = first or w not in REDIRECTIONS    # may start a command
        elif first:
            name = w.rsplit("/", 1)[-1]
            if name not in NO_GPU_PROGRAMS or (
                "/" in w
                and (".." in w.split("/") or posixpath.dirname(posixpath.normpath(w)) + "/" not in NO_GPU_DIRS)
            ):
                return []
            progs.append(name)
            first = False
    return progs


def _census(c) -> dict | None:
    """The census of an exit line (meta_images), None when absent or malformed."""
    try:
        calls = {(str(k), str(s)): int(n) for k, s, n in c["calls"]}
        return dict(calls=calls, complete=c["complete"] is True)
    except (TypeError, KeyError, ValueError):
        return None


# words of the recorder's `unsupported` entries (interpose.m, note_unsupported) that name GPU
# work it did not record: Metal 4 dispatches, indirect commands it never saw encoded, work on
# encoders or indirect command buffers created outside its hooks. The other entries name
# launches that are recorded and then counted as not analysed.
UNRECORDED = ("not recorded", "outside the hooked")

CHILD_WHY = {"protected": "a SIP-protected shell or launcher: dyld removes DYLD_INSERT_LIBRARIES "
                          "for it and for what it starts",
             "hardened": "signed with the hardened runtime: dyld ignores DYLD_INSERT_LIBRARIES for it",
             "environment": "started with an environment without the recorder"}


def _some(xs, n: int = 5) -> str:
    xs = list(xs)
    return ", ".join(map(str, xs[:n])) + (", ..." if len(xs) > n else "")


def gaps(rec: str | Path, ds: list, imgs: dict | None = None) -> list[str]:
    """Why the recording is incomplete (exit 3), one reason per cause the dispatch and meta
    files show (see the module docstring); the events file is airlean/hazard/'s input. Lines the
    recorder could not write (write_failures). A process image whose dispatch lines have a gap:
    those dispatches were not analysed, and GPU chaining does not cross the gap (gpucheck,
    record/replay.py). An image with a start line or dispatches but no exit or exec line (fork
    children have no start line, and no dispatches: Metal does not work in them): it crashed,
    was killed or its recording was cut, so the dispatches after its last line can be missing
    unseen; an image of a recorder that writes no exec lines (before format 1.2) also ends when a
    later image of its pid shows it exec'd. A meta file without any start line (the recorder
    writes one first in every process): it was cut. Children that ran without the recorder, and
    a recorder loaded after its program started: their GPU work is not recorded. So is the
    work of GPU features the recorder sees but does not record (UNRECORDED).
    `ds`: the recording's dispatches; `imgs`: meta_images(rec), when already read. Dispatch lines
    with a seq at or past their image's exit (or exec) line count were recorded while it ended."""
    imgs = meta_images(rec) if imgs is None else imgs
    seen: dict = {}
    for d in ds:
        seen.setdefault(d.key()[:2], set()).add(d.seq)
    has_meta = Path(str(rec) + ".meta.jsonl").exists()
    out = write_failures(rec) if has_meta else []
    for (pid, epoch, call), r in sorted(icb_ranges(rec).items()):
        seen.setdefault((pid, epoch), set()).update(q for _, q in r.cmds)    # read, or not run
        who = f"executeCommandsInBuffer call {call} of process {pid} (epoch {epoch})"
        if r.range is None and (r.cmds or r.unseen):
            out.append(f"the commands of {who} were not analysed: the GPU wrote its range, and {r.why}")
        elif r.range is not None and r.range[0] < r.range[1] and any(
                lo < r.range[1] and r.range[0] < hi for lo, hi in r.unseen):
            out.append(f"{who} ran indirect commands the recorder did not see encoded (GPU-encoded, "
                       f"changed by a blit, or never set): their GPU work was not recorded")
    if has_meta and not any(im["starts"] for im in imgs.values()):
        out.append("the meta file has no start line (it was cut or damaged): lost lines cannot "
                   "all be found")
    for k in sorted(seen.keys() | imgs.keys()):
        im = imgs.get(k) or dict(start=None, exit=None, exited=False, lost=set())
        who = f"process {k[0]} (epoch {k[1]})"
        if k in seen or (im["start"] is not None and im["exit"] is not None):
            holes = missing(sorted(seen.get(k, set()) | im["lost"]), im["start"], im["exit"])
            if holes:
                n = sum(b - a + 1 for a, b in holes)
                out.append(f"{n} dispatch line(s) of {who} are missing (seq {fmt_runs(holes)}); "
                           f"those dispatches were not analysed")
        late = sorted(s for s in seen.get(k, ()) if im["exit"] is not None and s >= im["exit"])
        if late:    # recorded while the image was ending (e.g. on another thread, see on_sigterm)
            out.append(f"{len(late)} dispatch line(s) of {who} come after its exit line (seq "
                       f"{fmt_runs(runs(late))}); they may not have run as recorded")
        execd = not im.get("execs") and any(p == k[0] and e > k[1] for p, e in seen.keys() | imgs.keys())
        if im.get("crashed"):
            sig = im.get("crash_signal") or "signal"
            out.append(f"{who} crashed ({sig}): partial recording — only completed command buffers "
                       f"are trusted; completeness is not claimed")
        elif (k in seen or im.get("starts")) and has_meta and not im["exited"] and not execd:
            after = f"after seq {max(seen[k])} " if k in seen else ""
            out.append(f"{who} has no exit line (it crashed, was killed or its recording was "
                       f"cut): dispatches {after}may be missing")
    children = sum((im.get("children", Counter()) for im in imgs.values()), Counter())
    children = Counter({k: n for k, n in children.items() if k[1] not in ("excluded", "gpu-free")})
    if children:
        what = _some(f"{path}{f' x{n}' if n > 1 else ''} ({CHILD_WHY.get(why, why)})"
                     for (path, why), n in sorted(children.items()))
        out.append(f"child processes ran without the recorder, so their GPU work was not recorded: "
                   f"{what}")
    late = sorted({k[0] for k, im in imgs.items() if im.get("late")})
    if late:
        out.append(f"the recorder was loaded after the program started (pid {_some(late)}; not "
                   f"through DYLD_INSERT_LIBRARIES at launch): GPU work before that is not recorded")
    unrecorded = sorted(set().union(*(im.get("unrecorded", ()) for im in imgs.values())))
    if unrecorded:
        out.append(f"the program used GPU features the recorder does not record, so that GPU work "
                   f"was not recorded: {_some(unrecorded)}")
    return out


def lean_gaps(rec: str | Path) -> dict:
    """Structured recording gap metadata decided by Lean (`AIRLean.Rec.recordingGaps` via
    `coveragecheck`), without hard-rejecting incomplete recordings (`V05-meta`).

    Returns `{"gaps": [{"kind", "file", "pid", "epoch", "runs", "count", "detail"}, ...],
    "incomplete": bool}`.
    """
    from airlean.lean import exe as leanexe
    ans = leanexe.ask_json("coveragecheck", "structured recording gaps", [{"gaps": str(rec)}])[0]
    if "error" in ans:
        raise ToolError(f"coveragecheck gaps failed: {ans['error']}")
    return {"gaps": list(ans.get("gaps") or []), "incomplete": bool(ans.get("incomplete", False))}


def recorder_counts(ds: list, imgs: dict) -> dict:
    """The recorder's counters for the coverage block, from the dispatch lines
    `ds` and meta_images `imgs`: launches recorded without snapshots because their signature was
    already snapshotted ("dedupe") or the byte budget was used up ("budget"); per process image
    the first launch the budget left without data ("budget_at": pid, epoch, seq); snapshots the
    recorder found changed before commit ("invalid"); images whose recorder was loaded late
    ("late_load")."""
    skipped = Counter(d.extra.get("skipped") for d in ds)
    first: dict = {}
    for d in ds:
        if d.extra.get("skipped") == "budget":
            k = d.key()[:2]
            first[k] = min(first.get(k, d.seq), d.seq)
    return {"dedupe": skipped["dedupe"], "budget": skipped["budget"],
            "budget_at": [dict(pid=p, epoch=e, seq=s) for (p, e), s in sorted(first.items())],
            "invalid": sum(im.get("invalid", 0) for im in imgs.values()),
            "late_load": sum(bool(im.get("late")) for im in imgs.values())}


def recorder_notes(imgs: dict, counts: dict) -> list[str]:
    """What the recorder left out on purpose, for the coverage block (not reasons for exit 3):
    children MTLREC_CHILDREN excluded, GPU work recorded into another file (airlean.check and
    capture, which analyse it there), and the recorder_counts that are not zero (a late load is
    a gap, named by gaps()). Also the processes that ran PyTorch under the torch hook's dispatch
    mode, which changes a few PyTorch results (pyhook/_airlean_torch_extents.py)."""
    out = []
    rotated = [p for im in imgs.values() for p in im.get("rotated", ())]
    if rotated:
        out.append(f"{len(rotated)} part(s) of the program's GPU work went to recordings of their own "
                   f"(airlean.check / capture analysed them there): {_some(rotated, 3)}")
    excluded = sum((Counter({p: n for (p, why), n in im["children"].items() if why == "excluded"})
                    for im in imgs.values()), Counter())
    if excluded:
        out.append("child processes left out by MTLREC_CHILDREN, so their GPU work was not recorded: "
                   + _some(f"{p}{f' x{n}' if n > 1 else ''}" for p, n in sorted(excluded.items())))
    gpu_free = sum((Counter({p: n for (p, why), n in im["children"].items() if why == "gpu-free"})
                    for im in imgs.values()), Counter())
    if gpu_free:
        out.append("shell commands that run only programs without GPU work, not recorded: "
                   + _some(f"{p}{f' x{n}' if n > 1 else ''}" for p, n in sorted(gpu_free.items())))
    moded = sum(bool(im.get("torch_mode")) for im in imgs.values())
    if moded:
        out.append(f"{moded} process(es) ran PyTorch under the recorder's dispatch mode (tensor extents, "
                   f"Python lines), which changes a few PyTorch results (docs/usage.md); --no-torch-mode "
                   f"records without it")
    if counts["dedupe"]:
        out.append(f"{counts['dedupe']} launch(es) recorded without snapshots, their launch signature "
                   f"already snapshotted (MTLREC_DEDUPE_N)")
    if counts["budget"]:
        at = _some(f"seq {b['seq']} of process {b['pid']}" for b in counts["budget_at"])
        out.append(f"the snapshot budget was used up at {at}: {counts['budget']} launch(es) recorded "
                   f"without data (AIRLEAN_RECORD_MAX_BYTES)")
    if counts["invalid"]:
        out.append(f"{counts['invalid']} snapshot(s) changed before their command buffer was committed "
                   f"(read as inexact)")
    return out


def completed_command_buffers(rec: str | Path) -> set[tuple[int, int, int]]:
    """`(pid, epoch, cb)` of every command buffer that recorded a `complete` event in
    `<rec>.events.jsonl`."""
    p = Path(str(rec) + ".events.jsonl")
    if not p.is_file():
        return set()
    done: set[tuple[int, int, int]] = set()
    for no, e in read_lines(p):
        if e.get("ev") == "complete" and isinstance(e.get("cb"), int) and not isinstance(e.get("cb"), bool):
            pid, ep = e.get("pid", 0), e.get("epoch", 0)
            if (not isinstance(pid, int) or isinstance(pid, bool)
                    or not isinstance(ep, int) or isinstance(ep, bool)):
                raise ToolError(f"corrupt recording: {p}:{no}: pid or epoch is not an integer")
            done.add((pid, ep, e["cb"]))
    return done


def ml_dispatches(rec: str | Path, notes: list | None = None) -> list[dict]:
    """Metal 4 `MTL4MachineLearningCommandEncoder` dispatch records from `<rec>.events.jsonl`
    (falling back to `<rec>.meta.jsonl` when no events file is present). Each record preserves
    pipeline, label, argument table, intermediates heap, command buffer, encoder, and any bound
    buffers so callers can inspect ML encoder work and inter-dispatch ordering."""
    ev_path = Path(str(rec) + ".events.jsonl")
    if ev_path.is_file():
        out = []
        for _no, e in read_lines(ev_path, notes):
            if e.get("ev") == "ml_dispatch":
                out.append(dict(
                    pid=e.get("pid", 0), epoch=e.get("epoch", 0), n=e.get("n", 0),
                    cb=e.get("cb", 0), enc=e.get("enc", 0),
                    pipeline=e.get("pipeline", 0), label=str(e.get("label") or ""),
                    arg_table=e.get("arg_table", 0), heap=e.get("heap", 0),
                    bufs=list(e.get("bufs") or ()),
                ))
        return out
    meta_path = Path(str(rec) + ".meta.jsonl")
    if not meta_path.is_file():
        return []
    out = []
    for _no, m in read_lines(meta_path, notes):
        if m.get("phase") == "ml_dispatch":
            out.append(dict(
                pid=m.get("pid", 0), epoch=m.get("epoch", 0), n=None,
                cb=m.get("cb", 0), enc=m.get("enc", 0),
                pipeline=m.get("pipeline", 0), label=str(m.get("label") or ""),
                arg_table=m.get("arg_table", 0), heap=m.get("heap", 0),
                bufs=[],
            ))
    return out


def read_after(rec: str | Path, notes: list | None = None) -> dict:
    """Dispatch.key() -> {buffer index -> bytes | None} from `<rec>.after.jsonl` (empty when
    missing): buffer contents when the dispatch's command buffer completed. Supports both
    blob-store ids (`blob`) and legacy inline base64 (`data`). Lines older than format 1.1
    have no pid: they key as pid 0, which matches no recorded dispatch."""
    p = Path(str(rec) + ".after.jsonl")
    res: dict = {}
    if not p.exists():
        return res
    st: Store | None = None
    st_checked = False
    for no, r in read_lines(p, notes):
        try:
            val: bytes | None
            if r.get("blob") is not None:
                if not st_checked:
                    st = open_store(rec, notes)
                    st_checked = True
                if st is None:
                    raise ToolError(f"corrupt recording: {p}:{no}: references blob {r['blob']} without a blob store")
                bid = bytes.fromhex(r["blob"])
                val = st.read(bid, 0, st.size(bid))
            elif r.get("data") is not None:
                val = base64.b64decode(r["data"])
            else:
                val = None
            res.setdefault((r.get("pid", 0), r.get("epoch", 0), r["seq"]), {})[r["index"]] = val
        except ToolError:
            raise
        except (KeyError, TypeError, ValueError) as e:
            raise ToolError(f"corrupt recording: {p}:{no}: not an after-snapshot: {e!r}") from None
    return res
