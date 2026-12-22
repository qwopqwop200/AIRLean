"""Validating and describing a recording (`airlean rec`).

airlean/record/reader.py reads what the analysis needs and refuses lines it cannot read. A
recording from elsewhere (a bug report, another machine, an edited file) can still hold values
the recorder never writes. validate() checks every line of every file against
docs/recording-format.md:
  * types: every field the format defines has its type (3 integers for grid sizes, a bool for
    data_valid, base64 for bytes, a known dispatch_kind and library_kind, ...). Fields the
    format does not define are not checked: a newer minor version may add them;
  * lengths within allocations: a binding's offset + length within its allocation, its
    snapshot within its length, data_before within its offset, its extent within its
    allocation; a pointer fixup within the bytes it patches; an after snapshot within its
    binding; a GPU snapshot within the allocation of its buffer;
  * blob store references (format 2): every id a line names is a record of `<rec>.blobs` of
    the length the line gives, and a binding's blob reaches its offset;
  * budgets: no byte count above MAX_BYTES (more memory than any Mac has) and no string above
    MAX_STR (MAX_SOURCE for Metal source), so one forged line cannot make the analysis
    allocate without bound;
  * grid limits: every grid and threadgroup size fits the API's 64-bit NSUInteger. A launch
    beyond the device's limits is a recorded bug (launch-limit findings), not corruption;
  * unique keys: no dispatch (pid, epoch, seq) or event (pid, epoch, n) twice in an image with
    an epoch (format 1.1 and later; before, an exec'd image reused the keys of the first).
Every problem names its file and line. Gaps (recording.gaps, the events checks of
airlean/hazard/ and torn last lines) make the recording incomplete, not corrupt. validate()
also gives the validity provenance of every binding (provenance()): why its snapshot is or is
not exact. The files are read line by line. info() describes a recording for `airlean rec info`.
"""
from __future__ import annotations

import re
import warnings
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from typing import NamedTuple

from airlean.dispatch import pid_of_origin
from airlean.errors import OK, TOOL, UNTRUSTED, ToolError
from airlean.record.reader import (
    COMPLETED,
    RecordingWarning,
    _icb_line,
    _read_meta,
    check_format,
    files,
    gaps,
    icb_ranges,
    iter_meta,
    meta_images,
    open_store,
    ran,
    read_lines,
    validity_reasons,
)

U64 = 1 << 64               # NSUInteger
MAX_BYTES = 1 << 40         # 1 TiB: no Mac has that much memory, so no buffer is that large
MAX_STR = 1 << 16           # kernel names, paths, buffer ids, origins
MAX_MARK_STR = 1 << 19      # mark labels (airlean:kernel may inline up to 256 KiB of Metal source)
MAX_SOURCE = 1 << 28        # runtime-compiled Metal source
MAX_PROBLEMS = 100          # problems kept (all are counted)
TOP_KERNELS = 10            # kernels listed by info()


@dataclass
class Report:
    problems: list = field(default_factory=list)    # corruption, "file:line: what" (exit 4)
    n_problems: int = 0                             # all of them; `problems` keeps MAX_PROBLEMS
    gaps: list = field(default_factory=list)        # why the recording is incomplete (exit 3)
    notes: list = field(default_factory=list)       # neither, e.g. a library file that is gone
    validity: Counter = field(default_factory=Counter)  # provenance() label -> bindings
    images: Counter = field(default_factory=Counter)    # (pid, epoch) -> dispatch lines
    kernels: Counter = field(default_factory=Counter)   # kernel -> dispatch lines

    def add(self, problem: str) -> None:
        self.n_problems += 1
        if len(self.problems) < MAX_PROBLEMS:
            self.problems.append(problem)

    def exit_code(self) -> int:
        return TOOL if self.n_problems else UNTRUSTED if self.gaps else OK


class _Origin(NamedTuple):
    origin: str


class _Key(NamedTuple):
    """What recording.gaps reads of a dispatch."""
    pid: int
    epoch: int
    seq: int

    def key(self) -> tuple:
        return tuple(self)


def _count(v, hi: int = U64) -> bool:
    return type(v) is int and 0 <= v < hi


def _size(v) -> bool:
    return _count(v, MAX_BYTES + 1)


def _str(v, cap: int = MAX_STR) -> bool:
    return isinstance(v, str) and len(v) <= cap


_B64 = re.compile(r"[A-Za-z0-9+/]*={0,2}")


def _blob(v, what: str, out: list) -> int | None:
    """Decoded length of base64 field `v` (None: absent, or not base64, which is a problem),
    from the text alone: a snapshot is not decoded just to count its bytes."""
    if v is None:
        return None
    if not (isinstance(v, str) and len(v) % 4 == 0 and len(v) <= MAX_BYTES * 4 // 3 + 4
            and _B64.fullmatch(v)):
        out.append(f"{what} is not base64")
        return None
    return len(v) // 4 * 3 - (2 if v.endswith("==") else v.endswith("="))


def _ref(v, what: str, out: list, blob_len) -> int | None:
    """Length of the blob store record named by `v` (None, and a problem, when `v` is not a blob
    id or not in the store); blob_len(id) -> length or None."""
    if not (isinstance(v, str) and len(v) == 32 and all(c in "0123456789abcdef" for c in v)):
        out.append(f"{what} {v!r} is not a blob id")
        return None
    n = blob_len(v) if blob_len else None
    if n is None:
        out.append(f"{what} {v} is not in the blob store")
    return n


def _blob_ref(bl, off, alloc, what: str, out: list, blob_len) -> int | None:
    """Problems of a binding's {"blob": {"id", "start", "len"}}; the snapshot length from its
    offset `off` on (None: not well formed)."""
    if not (isinstance(bl, dict) and _size(bl.get("start")) and _size(bl.get("len"))):
        out.append(f"{what}: blob {bl!r} is not {{id, start, len}}")
        return None
    start, n = bl["start"], bl["len"]
    have = _ref(bl.get("id"), f"{what}: blob id", out, blob_len)
    if have is not None and have != n:
        out.append(f"{what}: blob {bl['id']} holds {have} bytes, not {n}")
    if _size(alloc) and start + n > alloc:
        out.append(f"{what}: blob ends at {start + n}, beyond alloc_length {alloc}")
    if not (_size(off) and start <= off <= start + n):
        out.append(f"{what}: blob [{start}, {start + n}) does not reach offset {off!r}")
        return None
    return start + n - off


def _binding(b, what: str, out: list, blob_len=None) -> tuple | None:
    """Problems of one binding into `out`; (index, length, data length, data_valid, offset,
    alloc_length, GPU copy) when it is well formed enough to count. blob_len: _ref's."""
    if not isinstance(b, dict):
        out.append(f"{what} is not an object")
        return None
    n = len(out)
    idx, ln, off, alloc = b.get("index"), b.get("length"), b.get("offset", 0), b.get("alloc_length")
    if not (type(idx) is int and -1 <= idx < 1 << 32):
        out.append(f"{what}: index {idx!r} is not a buffer index")
    for k, v in (("length", ln), ("offset", off)):
        if not _size(v):
            out.append(f"{what}: {k} {v!r} is not a byte count up to {MAX_BYTES}")
    if alloc is not None and not _size(alloc):
        out.append(f"{what}: alloc_length {alloc!r} is not a byte count up to {MAX_BYTES}")
    elif alloc is not None and _size(ln) and _size(off) and off + ln > alloc:
        out.append(f"{what}: offset {off} + length {ln} exceed alloc_length {alloc}")
    if not _str(b.get("buffer_id", "")):
        out.append(f"{what}: buffer_id is not a string")
    valid = b.get("data_valid", False)
    if type(valid) is not bool:
        out.append(f"{what}: data_valid {valid!r} is not true or false")
    nd = _blob(b.get("data"), f"{what}: data", out)
    if nd is not None and _size(ln) and nd > ln:
        out.append(f"{what}: {nd} snapshot bytes for length {ln}")
    nb = _blob(b.get("data_before"), f"{what}: data_before", out)
    if nb is not None and _size(off) and nb > off:
        out.append(f"{what}: {nb} data_before bytes for offset {off}")
    if "blob" in b:
        if nd is not None or nb is not None:
            out.append(f"{what}: both base64 data and a blob")
        nd = _blob_ref(b["blob"], off, alloc, what, out, blob_len)
        nd = min(nd, ln) if nd is not None and _size(ln) else nd
    ga = b.get("gpu_address")
    if ga is not None and not _count(ga):
        out.append(f"{what}: gpu_address {ga!r} is not a 64-bit address")
    ext = b.get("extent")
    if ext is not None:
        top = alloc if _size(alloc) else MAX_BYTES
        if not (isinstance(ext, list) and len(ext) == 2 and all(_size(x) for x in ext)
                and ext[0] <= ext[1] <= top):
            out.append(f"{what}: extent {ext!r} is not a byte range within the allocation")
    if b.get("extent_src") is not None and not _str(b["extent_src"]):
        out.append(f"{what}: extent_src is not a string")
    if b.get("logical_length") is not None and not _size(b["logical_length"]):
        out.append(f"{what}: logical_length {b['logical_length']!r} is not a byte count")
    if b.get("snap", "gpu") != "gpu":
        out.append(f"{what}: snap {b['snap']!r} is not gpu")
    if b.get("resident") is not None and not _str(b["resident"]):
        out.append(f"{what}: resident {b['resident']!r} is not a string")
    return (idx, ln, nd, valid, off, alloc, "snap" in b) if len(out) == n else None


def _dynlib_blobs(obj: dict, prefix: str, out: list, blob_len) -> None:
    """Validate `source_blob` references inside dynamic library entries (compile_options.libraries
    and preloaded_libraries, recursively)."""
    todo: list[tuple[str, object]] = []
    co = obj.get("compile_options")
    if isinstance(co, dict) and isinstance(co.get("libraries"), list):
        for i, lib in enumerate(co["libraries"]):
            todo.append((f"{prefix}compile_options.libraries[{i}]", lib))
    pre = obj.get("preloaded_libraries")
    if isinstance(pre, list):
        for i, lib in enumerate(pre):
            todo.append((f"{prefix}preloaded_libraries[{i}]", lib))
    while todo:
        where, lib = todo.pop()
        if not isinstance(lib, dict):
            continue
        if "source_blob" in lib:
            _ref(lib["source_blob"], f"{where}: source_blob", out, blob_len)
            if lib.get("source") is not None:
                out.append(f"{where}: both source and source_blob")
        lco = lib.get("compile_options")
        if isinstance(lco, dict) and isinstance(lco.get("libraries"), list):
            for i, sub in enumerate(lco["libraries"]):
                todo.append((f"{where}.compile_options.libraries[{i}]", sub))


def dispatch_problems(o: dict, blob_len=None) -> tuple[list, list]:
    """(problems, bindings) of one dispatch line: bindings are (buffer_id, index, length, data
    length, data_valid, offset, alloc_length, GPU copy) of its buffers and resources, for the
    well-formed ones. blob_len: _ref's."""
    out: list = []
    if "source_blob" in o:
        _ref(o["source_blob"], "source_blob", out, blob_len)
        if o.get("source") is not None:
            out.append("both source and source_blob")
    if "linked_blob" in o:
        _ref(o["linked_blob"], "linked_blob", out, blob_len)
    if not (_str(o.get("kernel")) and o.get("kernel")):
        out.append("kernel is not a name")
    for k, cap in (("origin", MAX_STR), ("library_path", MAX_STR), ("source", MAX_SOURCE)):
        if o.get(k) is not None and not _str(o[k], cap):
            out.append(f"{k} is not a string of at most {cap} characters")
    if o.get("library_kind", "unknown") not in ("metallib", "source", "unknown"):
        out.append(f"library_kind {o.get('library_kind')!r} is not metallib, source or unknown")
    if o.get("dispatch_kind", "threadgroups") not in ("threads", "threadgroups", "indirect", "icb_exec", "render"):
        out.append(f"dispatch_kind {o.get('dispatch_kind')!r} is not threads, threadgroups, indirect, icb_exec or render")
    for k in ("grid", "threads_per_threadgroup"):
        v = o.get(k, [1, 1, 1])
        if not (isinstance(v, list) and len(v) == 3 and all(_count(x) for x in v)):
            out.append(f"{k} {v!r} is not 3 sizes below 2^64")
    for k in ("seq", "command_buffer", "pid", "epoch"):
        if k in o and not _count(o[k]):
            out.append(f"{k} {o[k]!r} is not a non-negative integer")
    for k in ("compile_options", "function_constants", "threadgroup_memory"):
        if not isinstance(o.get(k, {}), dict):
            out.append(f"{k} is not an object")
    fc = o.get("function_constants")
    if isinstance(fc, dict) and not all(isinstance(e, dict) for e in fc.values()):
        out.append("a function constant is not an object")
    tgm = o.get("threadgroup_memory")
    if isinstance(tgm, dict) and not all(k.isdigit() and _size(v) for k, v in tgm.items()):
        out.append(f"threadgroup_memory {tgm!r} is not index -> byte count")
    bytes_len: dict = {}
    for i, a in enumerate(o.get("bytes_args", []) if isinstance(o.get("bytes_args", []), list) else [None]):
        if not (isinstance(a, dict) and type(a.get("index")) is int and 0 <= a["index"] < 1 << 32
                and isinstance(a.get("data"), str)):
            out.append(f"bytes_args[{i}] is not {{index, data}}")
            continue
        n = _blob(a["data"], f"bytes_args[{i}]: data", out)
        if a["index"] in bytes_len:
            out.append(f"two bytes_args at index {a['index']}")
        bytes_len[a["index"]] = n
    bindings, buf_len, res_len = [], {}, {}
    for key in ("buffers", "resources"):
        lst = o.get(key, [])
        if not isinstance(lst, list):
            out.append(f"{key} is not a list")
            continue
        for i, b in enumerate(lst):
            got = _binding(b, f"{key}[{i}]", out, blob_len)
            if got is None:
                continue
            bid = b.get("buffer_id", "")
            if key == "buffers":
                if got[0] in buf_len:
                    out.append(f"two buffers at index {got[0]}")
                buf_len[got[0]] = got[1]
            if bid:
                res_len[bid] = max(res_len.get(bid, 0), got[1])
            bindings.append((bid, *got))
    fixups = o.get("pointer_fixups", [])
    for i, f in enumerate(fixups if isinstance(fixups, list) else [None]):
        size = None
        if isinstance(f, dict):
            where = f.get("in")
            if where == "bytes":
                idx = f.get("index")
                size = bytes_len.get(idx) if type(idx) is int else None
            elif where == "buffer":
                idx = f.get("index")
                size = buf_len.get(idx) if type(idx) is int else None
            elif where == "resource":
                buf = f.get("buffer")
                size = res_len.get(buf) if isinstance(buf, str) else None
        if not (isinstance(f, dict) and _size(f.get("offset")) and _size(f.get("target_offset"))
                and _str(f.get("target")) and size is not None and f["offset"] + 8 <= size):
            out.append(f"pointer_fixups[{i}] {f!r} does not patch 8 bytes of a recorded binding")
    if "textures" in o:
        ts = o["textures"]
        if not isinstance(ts, list):
            out.append("textures is not a list")
        else:
            for i, t in enumerate(ts):
                if not (isinstance(t, dict) and type(t.get("index")) is int and 0 <= t["index"] < 1 << 32):
                    out.append(f"textures[{i}] is not an object with a valid texture index")
                    continue
                for dim in ("width", "height", "depth"):
                    if dim in t and not _count(t[dim]):
                        out.append(f"textures[{i}]: {dim} {t[dim]!r} is not a non-negative integer")
    if "samplers" in o:
        ss = o["samplers"]
        if not isinstance(ss, list):
            out.append("samplers is not a list")
        else:
            for i, s in enumerate(ss):
                is_idx = type(s) is int and 0 <= s < 1 << 32
                is_obj = isinstance(s, dict) and type(s.get("index")) is int and 0 <= s["index"] < 1 << 32
                if not (is_idx or is_obj):
                    out.append(f"samplers[{i}] is not a sampler index or {{index}} object")
    if "function_tables" in o:
        ft = o["function_tables"]
        if not isinstance(ft, list):
            out.append("function_tables is not a list")
        else:
            for i, tbl in enumerate(ft):
                if not (isinstance(tbl, dict) and type(tbl.get("index")) is int and 0 <= tbl["index"] < 1 << 32
                        and _count(tbl.get("size")) and isinstance(tbl.get("entries"), list)
                        and all(e is None or _str(e) for e in tbl["entries"])):
                    out.append(f"function_tables[{i}] is not {{index, size, entries}}")
    if "preloaded_libraries" in o and not (
        isinstance(o["preloaded_libraries"], list)
        and all(isinstance(x, dict) for x in o["preloaded_libraries"])
    ):
        out.append("preloaded_libraries is not a list of objects")
    if "nil_buffers" in o and not (
        isinstance(o["nil_buffers"], list)
        and all(type(x) is int and 0 <= x < 1 << 32 for x in o["nil_buffers"])
    ):
        out.append("nil_buffers is not a list of buffer indices")
    if "indirect_args" in o:
        ia = o["indirect_args"]
        if not (isinstance(ia, dict) and _str(ia.get("buffer")) and _size(ia.get("offset"))):
            out.append(f"indirect_args {ia!r} is not {{buffer, offset}}")
    _dynlib_blobs(o, "", out, blob_len)
    if "icb_pipelines" in o and o["icb_pipelines"] is not None:
        pipes = o["icb_pipelines"]
        if not isinstance(pipes, dict):
            out.append("icb_pipelines is not an object")
        else:
            for pk, spec in pipes.items():
                if not isinstance(spec, dict):
                    out.append(f"icb_pipelines[{pk!r}] is not an object")
                    continue
                if "source_blob" in spec:
                    _ref(spec["source_blob"], f"icb_pipelines[{pk!r}]: source_blob", out, blob_len)
                    if spec.get("source") is not None:
                        out.append(f"icb_pipelines[{pk!r}]: both source and source_blob")
                if "linked_blob" in spec:
                    _ref(spec["linked_blob"], f"icb_pipelines[{pk!r}]: linked_blob", out, blob_len)
                _dynlib_blobs(spec, f"icb_pipelines[{pk!r}].", out, blob_len)
    if "render" in o and o["render"] is not None:
        render = o["render"]
        if not isinstance(render, dict):
            out.append("render is not an object")
        else:
            for fnk in ("vertex_function", "fragment_function", "object_function", "mesh_function"):
                fn = render.get(fnk)
                if fn is None:
                    continue
                if not isinstance(fn, dict):
                    out.append(f"render.{fnk} is not an object")
                    continue
                if "source_blob" in fn:
                    _ref(fn["source_blob"], f"render.{fnk}: source_blob", out, blob_len)
                    if fn.get("source") is not None:
                        out.append(f"render.{fnk}: both source and source_blob")
            for bk in ("vertex_buffers", "fragment_buffers", "object_buffers", "mesh_buffers"):
                lst = render.get(bk)
                if lst is None:
                    continue
                if not isinstance(lst, list):
                    out.append(f"render.{bk} is not a list")
                    continue
                for i, rb in enumerate(lst):
                    if not isinstance(rb, dict):
                        out.append(f"render.{bk}[{i}] is not an object")
                        continue
                    if "blob" in rb:
                        if not _size(rb.get("length")):
                            out.append(
                                f"render.{bk}[{i}]: length {rb.get('length')!r} is not a byte count up to {MAX_BYTES}"
                            )
                        _blob_ref(rb["blob"], rb.get("offset", 0), rb.get("alloc_length"),
                                  f"render.{bk}[{i}]", out, blob_len)
            ib = render.get("index_buffer")
            if ib is not None:
                if not isinstance(ib, dict):
                    out.append("render.index_buffer is not an object")
                elif "blob" in ib:
                    if not _size(ib.get("length")):
                        out.append(
                            f"render.index_buffer: length {ib.get('length')!r} is not a byte count up to {MAX_BYTES}"
                        )
                    _blob_ref(ib["blob"], ib.get("offset", 0), ib.get("alloc_length"),
                              "render.index_buffer", out, blob_len)
    return out, bindings


def provenance(data_len: int | None, length: int, valid: bool, why: str | None,
               gpu: tuple | None = None) -> str:
    """Why a binding's snapshot is or is not exact (docs/recording-format.md#validation), from
    its data length, length and data_valid as written and the reader's validity_reasons: "not
    captured"; "stale when encoded" (one of the recorder's rules; it does not write which);
    "changed before commit", "older recorder", "no start line" (the reader's); "window" (larger
    than the snapshot cap); "exact". gpu: for a binding the recorder copied on the GPU, (bytes of
    the copy from its offset on, -1 without a usable copy; other dispatches ran unordered with
    it): "exact (GPU)", "window (GPU)", "GPU copy missing", "GPU copy unordered"."""
    if gpu is not None and not why:
        n, unordered = gpu
        return ("GPU copy missing" if n < 0 else "GPU copy unordered" if unordered
                else "window (GPU)" if n < length else "exact (GPU)")
    if data_len is None:
        return "not captured"
    if not valid:
        return "stale when encoded"
    if why:
        return why
    return "window" if data_len < length else "exact"


# meta phase -> field -> (check, required); fields of other phases and other fields are not checked
_META = {
    "start": {"dispatches": (_count, False), "command_buffers": (_count, False),
              "commit_recheck": (lambda v: isinstance(v, bool), False)},
    "exit": {"dispatches": (_count, False), "command_buffers": (_count, False)},
    "crashed": {"signal": (_str, True), "dispatches": (_count, False),
                "command_buffers": (_count, False), "active_cbs": (_count, False)},
    "exec": {"dispatches": (_count, False), "path": (_str, False)},
    "library": {"path": (_str, True), "size": (_size, True), "mtime_ns": (_count, False),
                "sha256": (lambda v: isinstance(v, str) and len(v) == 64
                           and all(c in "0123456789abcdef" for c in v), True)},
    "invalid": {"seq": (_count, True), "buffer": (_str, True), "why": (_str, False)},
    "cb-checked": {"cb": (_count, True)},
    "table-changed": {"seq": (_count, True), "table": (_count, True)},
    "mark": {"label": (lambda v: isinstance(v, str) and len(v) <= MAX_MARK_STR, True),
             "seq": (_count, True)},
    "extent": {"buffer": (_str, True), "nbytes": (_size, True), "seq_lo": (_count, True),
               "seq_hi": (_count, True)},
    "build-failed": {"kind": (_str, True), "api": (_str, True), "name": (_str, False),
                     "library_path": (_str, False), "caller_image": (_str, False),
                     "error": (_str, False), "domain": (_str, False), "seq": (_count, False)},
    "program-exit": {"returncode": (lambda v: type(v) is int, True), "stderr_tail": (_str, False)},
    "ml_dispatch": {"cb": (_count, False), "enc": (_count, False), "pipeline": (_count, False),
                    "label": (_str, False), "arg_table": (_count, False), "heap": (_count, False)},
    "exec-failed": {},
    "note": {"what": (_str, True), "file": (_str, False), "path": (_str, False), "why": (_str, False),
             "seq": (_count, False), "n": (_count, False), "message": (_str, False),
             "command_buffers": (lambda v: isinstance(v, list) and all(type(x) is int for x in v), False)},
}


def _lines(p: Path, r: Report, torn: list):
    """read_lines, a line it refuses becoming a problem (the rest of the file is not read)."""
    if not p.exists():
        return
    try:
        yield from read_lines(p, torn)
    except ToolError as e:
        r.add(str(e))


def _meta(rec: Path, r: Report, torn: list) -> None:
    p = Path(str(rec) + ".meta.jsonl")
    for no, m in _lines(p, r, torn):
        phase = m.get("phase")
        if isinstance(phase, str):
            for k, (ok, required) in _META.get(phase, {}).items():
                if (k in m or required) and not ok(m.get(k)):
                    r.add(f"{p}:{no}: {phase} line: {k} {m.get(k)!r} is not valid")
        if phase == "extent" and _count(m.get("seq_lo")) and _count(m.get("seq_hi")) \
                and m["seq_lo"] > m["seq_hi"]:
            r.add(f"{p}:{no}: extent line: seq_lo is above seq_hi")


def _events(rec: Path, r: Report, torn: list) -> None:
    p = Path(str(rec) + ".events.jsonl")
    seen: set = set()
    for no, e in _lines(p, r, torn):
        if not (_str(e.get("ev")) and _count(e.get("n")) and _count(e.get("pid", 0))
                and _count(e.get("epoch", 0))):
            r.add(f"{p}:{no}: an event needs ev (a string), n, pid and epoch (non-negative integers)")
            continue
        k = (e.get("pid", 0), e.get("epoch", 0), e["n"])
        if k[1] and k in seen:
            r.add(f"{p}:{no}: a second event n {k[2]} of process {k[0]} (epoch {k[1]})")
        seen.add(k)


def _after(rec: Path, r: Report, torn: list, lengths: dict, blob_len=None) -> None:
    p = Path(str(rec) + ".after.jsonl")
    for no, a in _lines(p, r, torn):
        out: list = []
        if not (_count(a.get("seq")) and type(a.get("index")) is int and _count(a.get("pid", 0))
                and _count(a.get("epoch", 0))):
            r.add(f"{p}:{no}: an after line needs seq, index, pid and epoch (integers)")
            continue
        if a.get("blob") is not None:
            n = _ref(a["blob"], "blob", out, blob_len)
        else:
            n = _blob(a.get("data"), "data", out)
        ln = lengths.get((a.get("pid", 0), a.get("epoch", 0), a.get("seq"), a.get("index")))
        if n is not None and ln is not None and n > ln:
            out.append(f"{n} bytes after completion for a binding of length {ln}")
        for x in out:
            r.add(f"{p}:{no}: {x}")


def _gpu(rec: Path, r: Report, torn: list, blob_len=None) -> dict:
    """Problems of `<rec>.gpu.jsonl`; (pid, epoch, seq) -> [(buffer, start, length, unordered)]
    of its usable copies (the command buffer completed)."""
    p = Path(str(rec) + ".gpu.jsonl")
    res: dict = {}
    for no, g in _lines(p, r, torn):
        out: list = []
        if "icb_call" in g:         # the range copy of an executeCommandsInBuffer call (icb_ranges)
            if not _icb_line(g):
                r.add(f"{p}:{no}: not the range copy of an indirect command buffer call")
            elif g.get("blob") is not None and _ref(g["blob"], "blob", out, blob_len) not in (None, g["len"]):
                r.add(f"{p}:{no}: blob {g['blob']} does not hold len {g['len']} bytes")
            for x in out:
                r.add(f"{p}:{no}: {x}")
            continue
        if not (_count(g.get("seq")) and _size(g.get("start")) and _str(g.get("buffer"))
                and _count(g.get("pid", 0)) and _count(g.get("epoch", 0)) and _count(g.get("status", 0))):
            out.append("a GPU snapshot needs seq, start, buffer, status, pid and epoch")
        u = g.get("unordered", [])
        if not (isinstance(u, list) and all(isinstance(q, int) and q >= -1 for q in u)):
            out.append("unordered is not a list of seqs")
        n = _blob(g.get("data"), "data", out)
        if g.get("blob") is not None:
            n = _ref(g["blob"], "blob", out, blob_len)
            if n is not None and n != g.get("len"):
                out.append(f"blob {g['blob']} holds {n} bytes, not len {g.get('len')!r}")
        for x in out:
            r.add(f"{p}:{no}: {x}")
        if not out and n is not None and g.get("status") == COMPLETED:
            res.setdefault((g.get("pid", 0), g.get("epoch", 0), g["seq"]), []).append(
                (g["buffer"], g["start"], n, bool(u)))
    return res


def _gpu_bytes(copies: list, bid: str, off: int, length: int,
               indirect_args: tuple[str, int, int] | None = None) -> tuple:
    """(bytes from offset `off` on, -1: none; unordered) of the copy a reader applies to a
    binding of `bid`."""
    touching = []
    for b, s, n, u in copies:
        if b != bid:
            continue
        k = off - s
        if k < 0 or k > n or (length > 0 and k == n):
            continue
        touching.append((s, n, u, min(length, n - k)))
    if not touching:
        return -1, False
    max_cov = max(cov for _, _, _, cov in touching)
    best = None
    for s, n, u, cov in touching:
        if indirect_args is not None and (bid, s, n) == indirect_args and max_cov > cov:
            continue
        if best is None or best[0] < s:
            best = (s, n, u)
    if best is None:
        return -1, False
    s, n, u = best
    return n - (off - s), u


def _blob_lengths(rec: Path, r: Report):
    """blob_len (_ref) of the recording's blob store: id -> length, None when it has no such
    record (or no store, or the record cannot be read)."""
    try:
        blobs = open_store(rec, r.notes)
    except (OSError, ToolError) as e:
        r.add(str(e))
        blobs = None
    sizes: dict = {}

    def blob_len(h: str) -> int | None:
        if blobs is not None and h not in sizes:
            try:
                sizes[h] = blobs.size(bytes.fromhex(h))
            except ToolError:
                sizes[h] = None
        return sizes.get(h)
    return blob_len


def validate(rec: str | Path) -> Report:
    """Check every file of recording `rec` (the module docstring). A part the reader refuses (a
    newer format, a changed library) is a problem too."""
    from airlean.hazard import load_traces, trace_notes
    rec = Path(rec)
    if not rec.exists():
        raise ToolError(f"no recording at {rec}")
    r, torn = Report(), []
    try:
        _, starts, checked, invalid, _, _, _, _, commit_recheck, cb_checked = _read_meta(rec, r.notes)
    except ToolError as e:
        r.add(str(e))
        return r
    _meta(rec, r, torn)
    blob_len = _blob_lengths(rec, r)
    gpu = _gpu(rec, r, torn, blob_len)
    seen, lengths, origins, ran_ = set(), {}, {}, set()
    try:
        ranges = icb_ranges(rec, [])
    except ToolError as e:          # _gpu named the line
        ranges = {}
        if not r.n_problems:
            r.add(str(e))
    after = Path(str(rec) + ".after.jsonl").exists()
    for no, o in _lines(rec, r, torn):
        where = f"{rec}:{no}"
        try:
            if "fmt" in o:
                check_format({"format_version": o["fmt"]}, where)
        except ToolError as e:
            r.add(str(e))
            continue
        out, bindings = dispatch_problems(o, blob_len)
        for x in out:
            r.add(f"{where}: {x}")
        origin = o.get("origin")
        k = _Key(o.get("pid", pid_of_origin(origin if isinstance(origin, str) else "")),
                 o.get("epoch", 0), o.get("seq", 0))
        if not all(_count(x) for x in k):
            continue
        if k.epoch and k in seen:
            r.add(f"{where}: a second dispatch line seq {k.seq} of process {k.pid} (epoch {k.epoch})")
        seen.add(k)
        try:
            if ran(o, ranges, where):
                ran_.add(k)
        except ToolError as e:
            r.add(str(e))
        origins[k] = _Origin(origin if isinstance(origin, str) else "")
        r.images[k[:2]] += 1
        r.kernels[str(o.get("kernel"))[:200]] += 1
        image = (k.pid, k.epoch)
        cb = o.get("command_buffer", 0)
        uncommitted = (
            image in commit_recheck
            and _count(cb)
            and cb != 0
            and (*image, cb) not in cb_checked
        )
        icb_changed = image in checked and (*image, k.seq, "*icb*") in invalid
        if uncommitted:
            whys = ["uncommitted command buffer"] * len(bindings)
        elif icb_changed:
            whys = ["changed before commit"] * len(bindings)
        else:
            whys = validity_reasons(image, k.seq, [b[0] for b in bindings], "fmt" in o,
                                    starts, checked, invalid)
        copies = gpu.get(k, [])
        for bid, _, _, _, _, _, alloc, _ in bindings:
            for b, s, n, _ in copies:
                if b == bid and alloc is not None and s + n > alloc:
                    r.add(f"{where}: its GPU snapshot of {bid} ends at {s + n}, beyond alloc_length {alloc}")
        ia = None
        if o.get("dispatch_kind") == "indirect" and isinstance(o.get("indirect_args"), dict):
            a = o["indirect_args"]
            n_ia = a.get("len", 12)
            if type(n_ia) is int and n_ia in (12, 24) and isinstance(a.get("buffer"), str) and _size(a.get("offset")):
                ia = (a["buffer"], a["offset"], n_ia)
        gpu_ok = image in checked and not uncommitted and not icb_changed
        for (bid, idx, ln, nd, valid, off, _, snap), why in zip(bindings, whys):
            g = _gpu_bytes(copies, bid, off, ln, ia) if snap and gpu_ok else None
            r.validity[provenance(nd, ln, valid, why, g)] += 1
            if after:
                lengths[(*k, idx)] = ln
    _events(rec, r, torn)
    _after(rec, r, torn, lengths, blob_len)
    r.notes = [n for n in r.notes if n not in torn]     # _read_meta also notes a torn meta line
    if r.n_problems:
        return r
    try:
        imgs = meta_images(rec, [])
        with warnings.catch_warnings():         # a torn meta line again: it is in `torn`
            warnings.simplefilter("ignore", RecordingWarning)
            r.gaps = gaps(rec, seen, imgs) + torn
        ev = Path(str(rec) + ".events.jsonl")
        if ev.exists():
            traces = load_traces(ev, [], imgs)
            dmap = {k: origins[k] for k in ran_}       # trace_notes reads the origins only
            if len(traces) == 1 and not any(k.pid for k in ran_):     # as hazard.check_recording
                pid, epoch = next(iter(traces))
                dmap = {(pid, epoch, k.seq): origins[k] for k in ran_}
            for why, untrusted in trace_notes(traces, dmap, imgs):
                (r.gaps if untrusted else r.notes).append(why)
    except ToolError as e:
        r.add(str(e))
    return r


def _bytes(n: int) -> str:
    for unit in ("B", "KiB", "MiB", "GiB"):
        if n < 1024 or unit == "GiB":
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1024
    return ""


def info(rec: str | Path, r: Report | None = None) -> list[str]:
    """`airlean rec info`: what the recording holds, as text lines. `r`: validate(rec), when
    already done."""
    rec = Path(rec)
    r = validate(rec) if r is None else r
    versions, unsupported, libs, what = Counter(), set(), {}, Counter()
    marks = 0
    try:
        for m in iter_meta(rec, []):
            ph = m.get("phase")
            if ph == "start":
                versions[(str(m.get("format_version", "0")), ", ".join(map(str, m.get("requires") or ())))] += 1
            elif ph == "exit":
                unsupported.update(map(str, m.get("unsupported") or ()))
            elif ph == "library":
                libs.setdefault((m.get("path"), m.get("sha256")), m)
            elif ph == "note":
                what[str(m.get("what"))] += 1
            elif ph == "mark":
                marks += 1
    except ToolError:
        pass                            # validate() reports it
    parts = [("dispatches" if p == rec else p.name[len(rec.name) + 1:].removesuffix(".jsonl"), p) for p in files(rec)]
    sizes = [(name, p.stat().st_size) for name, p in parts if p.exists()]
    libdir = rec.parent / "libs"
    if libdir.is_dir():
        sizes.append(("libs/ (shared by the folder)", sum(f.stat().st_size for f in libdir.iterdir() if f.is_file())))
    out = [f"recording: {rec}",
           "format: " + ("; ".join(f"{v} ({f'requires {q}, ' if q else ''}{n} image(s))"
                                   for (v, q), n in sorted(versions.items())) or "no start line"),
           f"size: {_bytes(sum(n for _, n in sizes))} (" + ", ".join(f"{k} {_bytes(n)}" for k, n in sizes) + ")"]
    imgs = meta_images(rec, []) if not r.n_problems else {}
    keys = sorted(r.images.keys() | imgs.keys())
    out.append(f"processes: {len({k[0] for k in keys})} ({len(keys)} image(s))")
    for k in keys:
        im = imgs.get(k)
        end = ("ended" if im["exited"] else "no exit line") if im else "no meta lines"
        out.append(f"  pid {k[0]} epoch {k[1]}: {r.images[k]} dispatch(es), {end}")
    out.append(f"dispatches: {sum(r.kernels.values())}, {len(r.kernels)} kernel(s)")
    out += [f"  {n:6d}  {k}" for k, n in r.kernels.most_common(TOP_KERNELS)]
    if len(r.kernels) > TOP_KERNELS:
        out.append(f"  ... and {len(r.kernels) - TOP_KERNELS} more kernel(s)")
    nb = sum(r.validity.values())
    exact = r.validity["exact"] + r.validity["exact (GPU)"]
    out.append(f"snapshots: {nb} binding(s), {exact} exact" + (f" ({100 * exact / nb:.0f}%)" if nb else ""))
    out += [f"  {n:6d}  {k}" for k, n in r.validity.most_common()]
    out.append(f"libraries: {len(libs)}")
    out += [f"  {m.get('path')} ({_bytes(m['size']) if isinstance(m.get('size'), int) else '?'})"
            for m in libs.values()]
    notes = [f"meta notes: {', '.join(f'{k} x{n}' for k, n in sorted(what.items()))}"] if what else []
    notes += [f"marks: {marks}"] if marks else []
    notes += [f"unsupported API use (not recorded): {', '.join(sorted(unsupported))}"] if unsupported else []
    notes += r.notes
    out += ["notes:", *(f"  {x}" for x in notes)] if notes else []
    out.append("validate: " + (f"{r.n_problems} problem(s), run `airlean rec validate`" if r.n_problems else
                               f"{len(r.gaps)} gap(s), run `airlean rec validate`" if r.gaps else "clean"))
    return out
