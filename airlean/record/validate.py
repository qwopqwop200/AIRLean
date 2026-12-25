"""Validating and describing a recording (`airlean rec`).

Delegates core recording-v2 dispatch/binding schema validation and kernel census computation
to compiled Lean 4 (`airlean-bin reccmd`: `rec_validate`, `rec_info_file`) while checking
blob-store sizes, sidecar bounds, validity provenance, and gaps against `docs/recording-format.md`.
"""
from __future__ import annotations

import json
import re
import warnings
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from types import SimpleNamespace
from typing import NamedTuple

from airlean.dispatch import pid_of_origin
from airlean.errors import OK, TOOL, UNTRUSTED, ToolError
from airlean.lean import corecmd
from airlean.record import reader as _rdr

U64, MAX_BYTES, MAX_STR, MAX_MARK_STR, MAX_SOURCE = 1 << 64, 1 << 40, 1 << 16, 1 << 19, 1 << 28
MAX_PROBLEMS, TOP_KERNELS = 100, 10
_B64, _BINDING_PFX = re.compile(r"[A-Za-z0-9+/]*={0,2}"), re.compile(r"^(buffers|resources)\[(\d+)\]: (.*)$")
_LEAN_SKIP = frozenset({"duplicate_seq", "non_monotonic_seq", "seq_gap"})
_MSG_SUBS = (
    (" exceeds alloc_length ", " exceed alloc_length "),
    (" snapshot bytes exceed length ", " snapshot bytes for length "),
    (" data_before bytes exceed offset ", " data_before bytes for offset "),
    (" is not valid base64", " is not base64"),
    (" out of bounds", " is not a byte range within the allocation"),
)
_count = lambda v, hi=U64: type(v) is int and 0 <= v < hi
_size = lambda v: _count(v, MAX_BYTES + 1)
_str = lambda v, cap=MAX_STR: isinstance(v, str) and len(v) <= cap
_hex = lambda v, n: isinstance(v, str) and len(v) == n and all(c in "0123456789abcdef" for c in v)
_b64_len = lambda v: len(v) // 4 * 3 - (2 if v.endswith("==") else v.endswith("="))
_add_all = lambda r, where, xs: [r.add(f"{where}: {x}") for x in xs]


@dataclass
class Report:
    problems: list = field(default_factory=list)
    n_problems: int = 0
    gaps: list = field(default_factory=list)
    notes: list = field(default_factory=list)
    validity: Counter = field(default_factory=Counter)
    images: Counter = field(default_factory=Counter)
    kernels: Counter = field(default_factory=Counter)

    def add(self, problem: str) -> None:
        self.n_problems += 1
        if len(self.problems) < MAX_PROBLEMS:
            self.problems.append(problem)

    def exit_code(self) -> int:
        return TOOL if self.n_problems else UNTRUSTED if self.gaps else OK


class _Key(NamedTuple):
    pid: int
    epoch: int
    seq: int
    key = lambda self: tuple(self)


def _blob(v, what: str, out: list) -> int | None:
    if v is None:
        return None
    if isinstance(v, str) and len(v) % 4 == 0 and len(v) <= MAX_BYTES * 4 // 3 + 4 and _B64.fullmatch(v):
        return _b64_len(v)
    out.append(f"{what} is not base64")
    return None


def _ref(v, what: str, out: list, blob_len, *, syntax_checked: bool = False) -> int | None:
    if not _hex(v, 32):
        if not syntax_checked:
            out.append(f"{what} {v!r} is not a blob id")
        return None
    if (n := blob_len(v) if blob_len else None) is None:
        out.append(f"{what} {v} is not in the blob store")
    return n


def _blob_ref(bl, off, alloc, what: str, out: list, blob_len, *, store_only: bool = False) -> int | None:
    if not (isinstance(bl, dict) and _size(bl.get("start")) and _size(bl.get("len"))):
        if not store_only:
            out.append(f"{what}: blob {bl!r} is not {{id, start, len}}")
        return None
    start, n = bl["start"], bl["len"]
    if (have := _ref(bl.get("id"), f"{what}: blob id", out, blob_len, syntax_checked=store_only)) not in (None, n):
        out.append(f"{what}: blob {bl['id']} holds {have} bytes, not {n}")
    if not store_only and _size(alloc) and start + n > alloc:
        out.append(f"{what}: blob ends at {start + n}, beyond alloc_length {alloc}")
    if _size(off) and start <= off <= start + n:
        return start + n - off
    if not store_only:
        out.append(f"{what}: blob [{start}, {start + n}) does not reach offset {off!r}")
    return None


def _norm_lean_msg(msg: str, o: dict) -> str:
    if msg in ("missing required string field 'kernel'", "kernel is empty or too long"):
        return "kernel is not a name"
    if msg in ("grid is not 3 u64 sizes", "threads_per_threadgroup is not 3 u64 sizes"):
        return f"{(k := msg.split(' ', 1)[0])} {o.get(k)!r} is not 3 sizes below 2^64"
    if msg in ("seq is not a non-negative integer", "seq exceeds u64"):
        return f"seq {o.get('seq')!r} is not a non-negative integer"
    if not (m := _BINDING_PFX.match(msg)):
        return msg
    key, idx_s, body = m.groups()
    what, lst, idx = f"{key}[{idx_s}]", o.get(key), int(idx_s)
    b = lst[idx] if isinstance(lst, list) and idx < len(lst) and isinstance(lst[idx], dict) else {}
    if body == "data_valid is not boolean":
        return f"{what}: data_valid {b.get('data_valid')!r} is not true or false"
    if body == "missing or non-integer index" or body.startswith("index "):
        return f"{what}: index {b.get('index')!r} is not a buffer index"
    if body.startswith("length ") and body.endswith(" exceeds MAX_BYTES"):
        return f"{what}: length {b.get('length')!r} is not a byte count up to {MAX_BYTES}"
    for old, new in _MSG_SUBS:
        body = body.replace(old, new)
    return f"{what}: {body}"


def _lean_validate_dispatches(objs: list[dict]) -> list[list[str]]:
    out: list[list[str]] = [[] for _ in objs]
    base = {"seq": 0, "grid": [1, 1, 1], "threads_per_threadgroup": [1, 1, 1]}
    for start in range(0, len(objs), 32):
        chunk = objs[start:start + 32]
        jsonl = "\n".join(json.dumps({**base, **{k: v for k, v in o.items() if k != "fmt"}}, separators=(",", ":"))
                          for o in chunk)
        for err in corecmd.ask("reccmd", "rec_validate", jsonl=jsonl, kind="dispatch").get("errors", ()):
            if err.get("kind") not in _LEAN_SKIP and 0 <= (li := int(err.get("line", 1)) - 1) < len(chunk):
                out[start + li].append(_norm_lean_msg(str(err.get("message", "")), chunk[li]))
    return out


def _check_src_blob(d: dict, where: str, out: list, blob_len) -> None:
    if "source_blob" in d:
        _ref(d["source_blob"], f"{where}: source_blob", out, blob_len)
        if d.get("source") is not None:
            out.append(f"{where}: both source and source_blob")


def _dynlib_blobs(obj: dict, prefix: str, out: list, blob_len) -> None:
    co = obj.get("compile_options")
    todo = [
        *((f"{prefix}compile_options.libraries[{i}]", lib) for i, lib in enumerate(
            co["libraries"] if isinstance(co, dict) and isinstance(co.get("libraries"), list) else ())),
        *((f"{prefix}preloaded_libraries[{i}]", lib) for i, lib in enumerate(
            obj["preloaded_libraries"] if isinstance(obj.get("preloaded_libraries"), list) else ())),
    ]
    while todo:
        where, lib = todo.pop()
        if isinstance(lib, dict):
            _check_src_blob(lib, where, out, blob_len)
            if isinstance(lco := lib.get("compile_options"), dict) and isinstance(lco.get("libraries"), list):
                todo.extend((f"{where}.compile_options.libraries[{i}]", s) for i, s in enumerate(lco["libraries"]))


def _check_render_buf(rb, where: str, out: list, blob_len) -> None:
    if not isinstance(rb, dict):
        out.append(f"{where} is not an object")
    elif "blob" in rb:
        if not _size(rb.get("length")):
            out.append(f"{where}: length {rb.get('length')!r} is not a byte count up to {MAX_BYTES}")
        _blob_ref(rb["blob"], rb.get("offset", 0), rb.get("alloc_length"), where, out, blob_len)


def _extra_dispatch_checks(o: dict, lean_errs: list[str], blob_len) -> tuple[list, list]:
    store_errs, extra = [], []
    for k in ("source_blob", "linked_blob"):
        if k in o:
            _ref(o[k], k, store_errs, blob_len, syntax_checked=True)
    fc, pl, nb = o.get("function_constants", {}), o.get("preloaded_libraries"), o.get("nil_buffers")
    ia = o.get("indirect_args")
    extra.extend(msg for bad, msg in (
        (o.get("library_path") is not None and not _str(o["library_path"]),
         f"library_path is not a string of at most {MAX_STR} characters"),
        ("command_buffer" in o and not _count(o["command_buffer"]),
         f"command_buffer {o.get('command_buffer')!r} is not a non-negative integer"),
        (not isinstance(o.get("compile_options", {}), dict), "compile_options is not an object"),
        (not isinstance(fc, dict), "function_constants is not an object"),
        (isinstance(fc, dict) and not all(isinstance(e, dict) for e in fc.values()),
         "a function constant is not an object"),
        ("preloaded_libraries" in o and not (isinstance(pl, list) and all(isinstance(x, dict) for x in pl)),
         "preloaded_libraries is not a list of objects"),
        ("nil_buffers" in o and not (isinstance(nb, list) and all(_count(x, 1 << 32) for x in nb)),
         "nil_buffers is not a list of buffer indices"),
        ("indirect_args" in o and not (isinstance(ia, dict) and _str(ia.get("buffer")) and _size(ia.get("offset"))),
         f"indirect_args {ia!r} is not {{buffer, offset}}"),
    ) if bad)

    lean_bad, bindings = {m.split(": ", 1)[0] for m in lean_errs if ": " in m}, []
    for key in ("buffers", "resources"):
        for i, b in enumerate(o.get(key) if isinstance(o.get(key), list) else ()):
            if not isinstance(b, dict):
                continue
            what, n0 = f"{key}[{i}]", len(store_errs) + len(extra)
            idx, ln, off, alloc = b.get("index"), b.get("length"), b.get("offset", 0), b.get("alloc_length")
            for fk, chk, msg in (
                ("extent_src", _str, "extent_src is not a string"),
                ("logical_length", _size, f"logical_length {b.get('logical_length')!r} is not a byte count"),
                ("resident", _str, f"resident {b.get('resident')!r} is not a string"),
            ):
                if b.get(fk) is not None and not chk(b[fk]):
                    extra.append(f"{what}: {msg}")
            if "blob" in b:
                r = _blob_ref(b["blob"], off, alloc, what, store_errs, blob_len, store_only=True)
                nd = min(r, ln) if r is not None and _size(ln) else r
            else:
                nd = _b64_len(d) if isinstance(d := b.get("data"), str) else None
            if (what not in lean_bad and len(store_errs) + len(extra) == n0
                    and type(idx) is int and _size(ln) and _size(off)):
                bindings.append((b.get("buffer_id", ""), idx, ln, nd, b.get("data_valid", False), off, alloc,
                                 "snap" in b))

    if "textures" in o:
        if not isinstance(ts := o["textures"], list):
            extra.append("textures is not a list")
        else:
            for i, t in enumerate(ts):
                extra.extend(
                    [f"textures[{i}]: {d} {t[d]!r} is not a non-negative integer"
                     for d in ("width", "height", "depth") if d in t and not _count(t[d])]
                    if isinstance(t, dict) and _count(t.get("index"), 1 << 32)
                    else [f"textures[{i}] is not an object with a valid texture index"]
                )
    for k, ok_el, el_msg in (
        ("samplers", lambda s: _count(s, 1 << 32) or (isinstance(s, dict) and _count(s.get("index"), 1 << 32)),
         "is not a sampler index or {index} object"),
        ("function_tables", lambda t: (isinstance(t, dict) and _count(t.get("index"), 1 << 32)
         and _count(t.get("size")) and isinstance(t.get("entries"), list)
         and all(e is None or _str(e) for e in t["entries"])), "is not {index, size, entries}"),
    ):
        if k in o:
            extra.extend([f"{k} is not a list"] if not isinstance(lst := o[k], list)
                         else [f"{k}[{i}] {el_msg}" for i, x in enumerate(lst) if not ok_el(x)])
    _dynlib_blobs(o, "", extra, blob_len)
    if (pipes := o.get("icb_pipelines")) is not None:
        if not isinstance(pipes, dict):
            extra.append("icb_pipelines is not an object")
        else:
            for pk, spec in pipes.items():
                if not isinstance(spec, dict):
                    extra.append(f"icb_pipelines[{pk!r}] is not an object")
                    continue
                _check_src_blob(spec, f"icb_pipelines[{pk!r}]", extra, blob_len)
                if "linked_blob" in spec:
                    _ref(spec["linked_blob"], f"icb_pipelines[{pk!r}]: linked_blob", extra, blob_len)
                _dynlib_blobs(spec, f"icb_pipelines[{pk!r}].", extra, blob_len)
    if (render := o.get("render")) is not None:
        if not isinstance(render, dict):
            extra.append("render is not an object")
        else:
            for st in ("vertex", "fragment", "object", "mesh"):
                if (fn := render.get(f"{st}_function")) is not None:
                    (_check_src_blob(fn, f"render.{st}_function", extra, blob_len)
                     if isinstance(fn, dict) else extra.append(f"render.{st}_function is not an object"))
                if (lst := render.get(f"{st}_buffers")) is not None:
                    if not isinstance(lst, list):
                        extra.append(f"render.{st}_buffers is not a list")
                    else:
                        [_check_render_buf(rb, f"render.{st}_buffers[{i}]", extra, blob_len)
                         for i, rb in enumerate(lst)]
            if (ib := render.get("index_buffer")) is not None:
                _check_render_buf(ib, "render.index_buffer", extra, blob_len)
    return store_errs + lean_errs + extra, bindings


def dispatch_problems(o: dict, blob_len=None) -> tuple[list, list]:
    """(problems, bindings) of one dispatch line, backed by compiled Lean `reccmd` `rec_validate`."""
    return _extra_dispatch_checks(o, _lean_validate_dispatches([o])[0], blob_len)


def provenance(data_len: int | None, length: int, valid: bool, why: str | None, gpu: tuple | None = None) -> str:
    """Why a binding's snapshot is or is not exact (`docs/recording-format.md#validation`)."""
    if gpu is not None and not why:
        return ("GPU copy missing" if gpu[0] < 0 else "GPU copy unordered" if gpu[1] else
                "window (GPU)" if gpu[0] < length else "exact (GPU)")
    return ("not captured" if data_len is None else "stale when encoded" if not valid else
            why or ("window" if data_len < length else "exact"))


_META = {
    "start": {"dispatches": (_count, False), "command_buffers": (_count, False),
              "commit_recheck": (lambda v: isinstance(v, bool), False)},
    "exit": {"dispatches": (_count, False), "command_buffers": (_count, False)},
    "crashed": {"signal": (_str, True), "dispatches": (_count, False),
                "command_buffers": (_count, False), "active_cbs": (_count, False)},
    "exec": {"dispatches": (_count, False), "path": (_str, False)},
    "library": {"path": (_str, True), "size": (_size, True), "mtime_ns": (_count, False),
                "sha256": (lambda v: _hex(v, 64), True)},
    "invalid": {"seq": (_count, True), "buffer": (_str, True), "why": (_str, False)},
    "cb-checked": {"cb": (_count, True)}, "table-changed": {"seq": (_count, True), "table": (_count, True)},
    "mark": {"label": (lambda v: _str(v, MAX_MARK_STR), True), "seq": (_count, True)},
    "extent": {"buffer": (_str, True), "nbytes": (_size, True), "seq_lo": (_count, True), "seq_hi": (_count, True)},
    "build-failed": {"kind": (_str, True), "api": (_str, True), "name": (_str, False), "library_path": (_str, False),
                     "caller_image": (_str, False), "error": (_str, False),
                     "domain": (_str, False), "seq": (_count, False)},
    "program-exit": {"returncode": (lambda v: type(v) is int, True), "stderr_tail": (_str, False)},
    "ml_dispatch": {"cb": (_count, False), "enc": (_count, False), "pipeline": (_count, False),
                    "label": (_str, False), "arg_table": (_count, False), "heap": (_count, False)},
    "exec-failed": {},
    "note": {"what": (_str, True), "file": (_str, False), "path": (_str, False), "why": (_str, False),
             "seq": (_count, False), "n": (_count, False), "message": (_str, False),
             "command_buffers": (lambda v: isinstance(v, list) and all(type(x) is int for x in v), False)},
}


def _lines(p: Path, r: Report, torn: list):
    if p.exists():
        try:
            yield from _rdr.read_lines(p, torn)
        except ToolError as e:
            r.add(str(e))


def _meta(rec: Path, r: Report, torn: list) -> None:
    for no, m in _lines(p := Path(f"{rec}.meta.jsonl"), r, torn):
        if isinstance(ph := m.get("phase"), str):
            for k, (ok, req) in _META.get(ph, {}).items():
                if (k in m or req) and not ok(m.get(k)):
                    r.add(f"{p}:{no}: {ph} line: {k} {m.get(k)!r} is not valid")
        if ph == "extent" and _count(m.get("seq_lo")) and _count(m.get("seq_hi")) and m["seq_lo"] > m["seq_hi"]:
            r.add(f"{p}:{no}: extent line: seq_lo is above seq_hi")


def _events(rec: Path, r: Report, torn: list) -> None:
    seen = set()
    for no, e in _lines(p := Path(f"{rec}.events.jsonl"), r, torn):
        if not (_str(e.get("ev")) and _count(e.get("n")) and _count(e.get("pid", 0)) and _count(e.get("epoch", 0))):
            r.add(f"{p}:{no}: an event needs ev (a string), n, pid and epoch (non-negative integers)")
        else:
            if (k := (e.get("pid", 0), e.get("epoch", 0), e["n"]))[1] and k in seen:
                r.add(f"{p}:{no}: a second event n {k[2]} of process {k[0]} (epoch {k[1]})")
            seen.add(k)


def _after(rec: Path, r: Report, torn: list, lengths: dict, blob_len=None) -> None:
    for no, a in _lines(p := Path(f"{rec}.after.jsonl"), r, torn):
        if not (_count(a.get("seq")) and type(a.get("index")) is int
                and _count(a.get("pid", 0)) and _count(a.get("epoch", 0))):
            r.add(f"{p}:{no}: an after line needs seq, index, pid and epoch (integers)")
            continue
        out: list[str] = []
        n = _ref(a["blob"], "blob", out, blob_len) if a.get("blob") is not None else _blob(a.get("data"), "data", out)
        ln = lengths.get((a.get("pid", 0), a.get("epoch", 0), a["seq"], a["index"]))
        if n is not None and ln is not None and n > ln:
            out.append(f"{n} bytes after completion for a binding of length {ln}")
        _add_all(r, f"{p}:{no}", out)


def _gpu(rec: Path, r: Report, torn: list, blob_len=None) -> dict:
    res: dict = {}
    for no, g in _lines(p := Path(f"{rec}.gpu.jsonl"), r, torn):
        out: list[str] = []
        if "icb_call" in g:
            if not _rdr._icb_line(g):
                out.append("not the range copy of an indirect command buffer call")
            elif g.get("blob") is not None and _ref(g["blob"], "blob", out, blob_len) not in (None, g["len"]):
                out.append(f"blob {g['blob']} does not hold len {g['len']} bytes")
        else:
            if not (_count(g.get("seq")) and _size(g.get("start")) and _str(g.get("buffer"))
                    and _count(g.get("pid", 0)) and _count(g.get("epoch", 0)) and _count(g.get("status", 0))):
                out.append("a GPU snapshot needs seq, start, buffer, status, pid and epoch")
            if not (isinstance(u := g.get("unordered", []), list) and all(isinstance(q, int) and q >= -1 for q in u)):
                out.append("unordered is not a list of seqs")
            n = _blob(g.get("data"), "data", out)
            if (g.get("blob") is not None and (n := _ref(g["blob"], "blob", out, blob_len)) is not None
                    and n != g.get("len")):
                out.append(f"blob {g['blob']} holds {n} bytes, not len {g.get('len')!r}")
            if not out and n is not None and g.get("status") == _rdr.COMPLETED:
                res.setdefault((g.get("pid", 0), g.get("epoch", 0), g["seq"]), []).append(
                    (g["buffer"], g["start"], n, bool(u)))
        _add_all(r, f"{p}:{no}", out)
    return res


def _gpu_bytes(copies: list, bid: str, off: int, length: int, ia: tuple[str, int, int] | None = None) -> tuple:
    t = [(s, n, u, min(length, n - (off - s))) for b, s, n, u in copies
         if b == bid and 0 <= off - s <= n and not (length > 0 and off - s == n)]
    mc = max((cov for _, _, _, cov in t), default=-1)
    cands = [(s, n, u) for s, n, u, cov in t if not (ia is not None and (bid, s, n) == ia and mc > cov)]
    return (-1, False) if not cands else (lambda s, n, u: (n - (off - s), u))(*max(cands, key=lambda x: x[0]))


def validate(rec: str | Path) -> Report:
    """Check every file of recording `rec` (delegating core dispatch validation to Lean `reccmd`)."""
    from airlean.hazard import load_traces, trace_notes
    if not (rec := Path(rec)).exists():
        raise ToolError(f"no recording at {rec}")
    r, torn = Report(), []
    try:
        _, starts, checked, invalid, _, _, _, _, commit_recheck, cb_checked = _rdr._read_meta(rec, r.notes)
    except ToolError as e:
        r.add(str(e))
        return r
    _meta(rec, r, torn)
    try:
        blobs = _rdr.open_store(rec, r.notes)
    except (OSError, ToolError) as e:
        r.add(str(e))
        blobs = None
    blob_sizes: dict[str, int | None] = {}

    def blob_len(h: str) -> int | None:
        if blobs is not None and h not in blob_sizes:
            try:
                blob_sizes[h] = blobs.size(bytes.fromhex(h))
            except ToolError:
                blob_sizes[h] = None
        return blob_sizes.get(h)

    gpu = _gpu(rec, r, torn, blob_len)
    try:
        ranges = _rdr.icb_ranges(rec, [])
    except ToolError as e:
        ranges = {}
        if not r.n_problems:
            r.add(str(e))
    after, seen, lengths, origins, ran_, valid_lines = Path(f"{rec}.after.jsonl").exists(), set(), {}, {}, set(), []
    for no, o in _lines(rec, r, torn):
        try:
            if "fmt" in o:
                _rdr.check_format({"format_version": o["fmt"]}, f"{rec}:{no}")
            valid_lines.append((no, o))
        except ToolError as e:
            r.add(str(e))
    for (no, o), lean_errs in zip(
        valid_lines, _lean_validate_dispatches([o for _, o in valid_lines]) if valid_lines else (),
    ):
        where = f"{rec}:{no}"
        out, bindings = _extra_dispatch_checks(o, lean_errs, blob_len)
        _add_all(r, where, out)
        origin = o.get("origin") if isinstance(o.get("origin"), str) else ""
        k = _Key(o.get("pid", pid_of_origin(origin)), o.get("epoch", 0), o.get("seq", 0))
        if not all(_count(x) for x in k):
            continue
        if k.epoch and k in seen:
            r.add(f"{where}: a second dispatch line seq {k.seq} of process {k.pid} (epoch {k.epoch})")
        seen.add(k)
        try:
            if _rdr.ran(o, ranges, where):
                ran_.add(k)
        except ToolError as e:
            r.add(str(e))
        origins[k] = SimpleNamespace(origin=origin)
        r.images[k[:2]] += 1
        r.kernels[str(o.get("kernel"))[:200]] += 1
        image, cb = (k.pid, k.epoch), o.get("command_buffer", 0)
        uncomm = image in commit_recheck and _count(cb) and cb != 0 and (*image, cb) not in cb_checked
        icb_bad = image in checked and (*image, k.seq, "*icb*") in invalid
        whys = (["uncommitted command buffer"] * len(bindings) if uncomm else
                ["changed before commit"] * len(bindings) if icb_bad else
                _rdr.validity_reasons(image, k.seq, [b[0] for b in bindings], "fmt" in o, starts, checked, invalid))
        copies = gpu.get(k, [])
        for bid, _, _, _, _, _, alloc, _ in bindings:
            for b, s, n, _ in copies:
                if b == bid and alloc is not None and s + n > alloc:
                    r.add(f"{where}: its GPU snapshot of {bid} ends at {s + n}, beyond alloc_length {alloc}")
        ia = ((a["buffer"], a["offset"], n_ia)
              if o.get("dispatch_kind") == "indirect" and isinstance(a := o.get("indirect_args"), dict)
              and type(n_ia := a.get("len", 12)) is int and n_ia in (12, 24)
              and isinstance(a.get("buffer"), str) and _size(a.get("offset")) else None)
        gpu_ok = image in checked and not uncomm and not icb_bad
        for (bid, idx, ln, nd, valid, off, _, snap), why in zip(bindings, whys):
            r.validity[provenance(nd, ln, valid, why,
                                  _gpu_bytes(copies, bid, off, ln, ia) if snap and gpu_ok else None)] += 1
            if after:
                lengths[(*k, idx)] = ln
    _events(rec, r, torn)
    _after(rec, r, torn, lengths, blob_len)
    r.notes = [n for n in r.notes if n not in torn]
    if not r.n_problems:
        try:
            imgs = _rdr.meta_images(rec, [])
            with warnings.catch_warnings():
                warnings.simplefilter("ignore", _rdr.RecordingWarning)
                r.gaps = _rdr.gaps(rec, seen, imgs) + torn
            if (ev := Path(f"{rec}.events.jsonl")).exists():
                traces = load_traces(ev, [], imgs)
                pid_ep = next(iter(traces)) if len(traces) == 1 and not any(k.pid for k in ran_) else None
                dmap = {((*pid_ep, k.seq) if pid_ep else k): origins[k] for k in ran_}
                for why, untrusted in trace_notes(traces, dmap, imgs):
                    (r.gaps if untrusted else r.notes).append(why)
        except ToolError as e:
            r.add(str(e))
    return r


def _bytes(n: int) -> str:
    for u in ("B", "KiB", "MiB", "GiB"):
        if n < 1024 or u == "GiB":
            return f"{n:.0f} B" if u == "B" else f"{n:.1f} {u}"
        n /= 1024
    return ""


def info(rec: str | Path, r: Report | None = None) -> list[str]:
    """`airlean rec info`: describe a recording (using compiled Lean `reccmd` `rec_info_file`)."""
    rec = Path(rec)
    r = validate(rec) if r is None else r
    versions, unsupported, libs, what, marks = Counter(), set(), {}, Counter(), 0
    try:
        for m in _rdr.iter_meta(rec, []):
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
        pass
    lean_kernels = None
    if not r.n_problems:
        try:
            li = corecmd.ask("reccmd", "rec_info_file", path=str(rec))["info"]
            lean_kernels = [(str(k["kernel"])[:200], int(k["count"])) for k in li.get("kernels", ())]
        except ToolError:
            pass
    sizes = [("dispatches" if p == rec else p.name[len(rec.name) + 1:].removesuffix(".jsonl"), p.stat().st_size)
             for p in _rdr.files(rec) if p.exists()]
    if (libdir := rec.parent / "libs").is_dir():
        sizes.append(("libs/ (shared by the folder)", sum(f.stat().st_size for f in libdir.iterdir() if f.is_file())))
    imgs = _rdr.meta_images(rec, []) if not r.n_problems else {}
    keys = sorted(r.images.keys() | imgs.keys())
    k_list = lean_kernels if lean_kernels is not None else r.kernels.most_common()
    nb, exact = sum(r.validity.values()), r.validity["exact"] + r.validity["exact (GPU)"]
    notes = (
        ([f"meta notes: {', '.join(f'{k} x{n}' for k, n in sorted(what.items()))}"] if what else [])
        + ([f"marks: {marks}"] if marks else [])
        + ([f"unsupported API use (not recorded): {', '.join(sorted(unsupported))}"] if unsupported else []) + r.notes
    )
    return [
        f"recording: {rec}",
        "format: " + ("; ".join(f"{v} ({f'requires {q}, ' if q else ''}{n} image(s))"
                                for (v, q), n in sorted(versions.items())) or "no start line"),
        f"size: {_bytes(sum(n for _, n in sizes))} (" + ", ".join(f"{k} {_bytes(n)}" for k, n in sizes) + ")",
        f"processes: {len({k[0] for k in keys})} ({len(keys)} image(s))",
        *(f"  pid {k[0]} epoch {k[1]}: {r.images[k]} dispatch(es), "
          + (("ended" if imgs[k]["exited"] else "no exit line") if k in imgs else "no meta lines") for k in keys),
        f"dispatches: {sum(n for _, n in k_list)}, {len(k_list)} kernel(s)",
        *(f"  {n:6d}  {k}" for k, n in k_list[:TOP_KERNELS]),
        *([f"  ... and {len(k_list) - TOP_KERNELS} more kernel(s)"] if len(k_list) > TOP_KERNELS else []),
        f"snapshots: {nb} binding(s), {exact} exact" + (f" ({100 * exact / nb:.0f}%)" if nb else ""),
        *(f"  {n:6d}  {k}" for k, n in r.validity.most_common()),
        f"libraries: {len(libs)}",
        *(f"  {m.get('path')} ({_bytes(m['size']) if isinstance(m.get('size'), int) else '?'})" for m in libs.values()),
        *(["notes:", *(f"  {x}" for x in notes)] if notes else []),
        "validate: " + (f"{r.n_problems} problem(s), run `airlean rec validate`" if r.n_problems else
                        f"{len(r.gaps)} gap(s), run `airlean rec validate`" if r.gaps else "clean"),
    ]
