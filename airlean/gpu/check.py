"""Stage A: replay recorded dispatches on the real GPU under Metal's shader validation layer.

A memory error reported by the validation layer is a hardware-observed fact about the kernel,
so it is reported as CONFIRMED -- but only when the replay saw exactly the inputs the real
run saw:
  * every bound buffer's encode-time snapshot is valid, or
  * the buffer was produced by an earlier dispatch of the same command buffer that we replayed
    ourselves first (chained replay, same as airlean.record.replay), with no dispatch or
    ordering event of the process missing in between (a gap in the recording). Blit copies and
    fills recorded between the two dispatches (the events file) are applied to the chained
    bytes, or make the buffer unknown when they cannot be; without an events file nothing
    is chained.
If any input could not be reconstructed, the replay ran on stale bytes; data-dependent
addressing (e.g. a merge step reading partition indices) can then go out of bounds for
reasons the real run never had. Such reports are SUSPECT, never CONFIRMED. The replay rewrites
the recorded GPU pointers in memory only where stage B's setup does (replay_view); when one of
them may be data, every report of the launch is SUSPECT.

Nondeterminism check (optional, `repeats>1`): the same dispatch with the same reconstructed
inputs is run several times without validation; differing outputs on a kernel that uses no
atomics are evidence of a data race or an uninitialised read (CONFIRMED, kind 'race'; SUSPECT
when validation reports an out-of-bounds access in the launch, which can cause them too, or
when the launch has stored pointers, which each run rewrites with its own replay addresses).
"""
from __future__ import annotations

import hashlib
import re
import subprocess
import threading
from dataclasses import dataclass, field
from pathlib import Path

from airlean.dispatch import CONFIRMED, SUSPECT, Dispatch, Finding, LazyBytes, stored
from airlean.lean import verdict

_VAL_RE = re.compile(
    r"Invalid (?:"
    r"(?P<op1>load|store|atomic[a-z ]*) in '(?P<s1>[a-z]+)'(?: or '(?P<s2>[a-z]+)')? address space"
    r"|(?P<s3>device|constant|threadgroup|thread) (?P<op2>load|store|atomic[a-z ]*)"
    r") at (?:offset (?P<off>\d+)|GPU address (?P<addr>0x[0-9a-fA-F]+))")


@dataclass
class GpuCheck:
    dispatch: Dispatch
    status: str                      # ok | validation | timeout | error | not-replayable
    inputs_exact: bool
    findings: list = field(default_factory=list)
    messages: list = field(default_factory=list)
    error: str = ""
    inputs: dict = field(default_factory=dict)   # reconstructed inputs (index -> bytes)
    outputs: dict = field(default_factory=dict)  # plain-run outputs (only with keep_outputs)
    nondet_incomplete: bool = False
    nondet_reason: str = ""


_STACK_RE = re.compile(r"Stack Overflow executing (?:compute|kernel|vertex|fragment|mesh|object) function")
_TENSOR_ALIGN_RE = re.compile(r"Tensor [^\n]*? is not aligned to \d+ bytes?")
_FUNCTION_RE = re.compile(
    r'(?:(?:executing|used in) (?:compute|kernel|vertex|fragment|mesh|object) function:?'
    r'|(?:^|\n)(?:compute|kernel|vertex|fragment|mesh|object) function:) "([^"]+)"')


_FRAME_RE = re.compile(r"^\* frame #0: .*? - (.+?):(\d+)(?::\d+)?$")


def _parse_validation(msgs: list) -> list:
    """The reports in validation messages, one per (operation, space, offset, function): op,
    space, offset, address, function: the compute function the message names (None when it
    names none), and frame: the innermost frame of its GPU stack trace (runner._parse_stderr
    keeps it after its message), or None."""
    out = []
    seen = set()
    last = []           # the reports of the latest message, which a frame belongs to
    for m in msgs:
        if m.startswith("* frame #"):
            for v in last:
                v["frame"] = v["frame"] or m
            last = []
            continue
        last = []
        fn = _FUNCTION_RE.search(m)
        fn = fn and fn.group(1)
        if _STACK_RE.search(m) and "stack" not in seen:
            seen.add("stack")
            out.append(dict(op="stack", space="", offset=None, address=None, function=fn, frame=None))
        if _TENSOR_ALIGN_RE.search(m):
            key = ("tensor-align", fn)
            if key not in seen:
                seen.add(key)
                out.append(dict(op="tensor-align", space="tensor", offset=None, address=None,
                                function=fn, frame=None))
                last.append(out[-1])
        for g in _VAL_RE.finditer(m):
            op = g.group("op1") or g.group("op2")
            space1 = g.group("s1") or g.group("s3")
            space2 = g.group("s2")
            off = g.group("off")
            addr = g.group("addr")
            key = (op, space1, off or addr, fn)
            if key in seen:
                continue
            seen.add(key)
            out.append(dict(op=op, space=space1 + (f"/{space2}" if space2 else ""),
                            offset=int(off) if off else None, address=addr, function=fn, frame=None))
            last.append(out[-1])
    return out


def _has_unclassified_validation(msgs: list) -> bool:
    """Whether `msgs` contains a non-empty validation message not matched by `_VAL_RE`/`_STACK_RE`/`_TENSOR_ALIGN_RE`."""
    return any(
        isinstance(m, str) and m.strip() and not m.startswith("* frame #")
        and not _STACK_RE.search(m) and not _TENSOR_ALIGN_RE.search(m) and not _VAL_RE.search(m)
        for m in msgs
    )


def frame_src(d: Dispatch, frame: str | None) -> str:
    """Finding.src of a GPU stack frame ("* frame #0: k() - utils.h:545:14"): for runtime
    source, the line of the recorded source it names (MLX pastes headers in with `#line`
    directives, so the frame's file and line are those directives' numbering), in the Python
    file when the source came from there (pipeline.place_in_source does the same); for a
    metallib built with debug information, the frame's file and line. "" when it names no
    line, or for source when no single line of the recorded source has that number."""
    m = _FRAME_RE.match(frame or "")
    if not m:
        return ""
    path, line = m.group(1), int(m.group(2))
    if not d.source:
        return "" if path.startswith("<") else f"{path}:{line}"
    hits, cur, n = [], None, 0
    for k, text in enumerate(d.source.splitlines(), 1):
        g = re.match(r'\s*#\s*(?:line\s+)?(\d+)\s+"([^"]*)"', text)
        if g:
            n, cur = int(g.group(1)) - 1, g.group(2)
            continue
        n += 1
        same = path.endswith(cur.lstrip("./")) if cur else "/" not in path
        if same and n == line:
            hits.append(k)
    if len(hits) != 1:
        return ""
    o = (d.extra or {}).get("source_origin") or {}
    k = hits[0] - o.get("source_line", 0)
    if o and 0 <= k < o.get("lines", 0):
        return f"{o['file']}:{o['file_line'] + k}"
    return f"line {hits[0]} of the recorded source"


_UNPARSED = dict(op="?", space="?", offset=None, address=None, function=None, frame=None)


def _dispatch_function_names(d: Dispatch) -> list[str]:
    from airlean.gpu.render_replay import is_render_dispatch, render_function_names
    return render_function_names(d) if is_render_dispatch(d) else ([d.kernel] if d.kernel else [])


def about(v: dict, d: Dispatch) -> bool:
    """Whether validation report v can be about launch d: it names d's kernel (or any shader
    function in a render pipeline) or no function.
    A warm worker's report of an earlier replay that the layer wrote late (ValidationWorker)
    names that replay's kernel."""
    from airlean.gpu.render_replay import is_render_dispatch, render_function_names
    if v["function"] is None or v["function"] == d.kernel:
        return True
    if is_render_dispatch(d):
        return v["function"] in render_function_names(d)
    return False


def finding_kind(op: str) -> str:
    """Finding kind of one parsed validation report (`op` from _parse_validation). Parsed invalid
    load, store or atomic reports are out-of-bounds kinds, stack overflows are `stack-overflow`,
    Metal 4 tensor alignment errors are `misaligned`, and anything else is `gpu-validation`
    (unclassified)."""
    if op == "stack":
        return "stack-overflow"
    if op == "tensor-align":
        return "misaligned"
    if op == "store":
        return "oob-write"
    if op == "load" or op.startswith("atomic"):
        return "oob-read"
    return "gpu-validation"


def validation_kinds(msgs: list) -> list:
    """The finding kinds stage A reports for one replay's validation messages."""
    return [finding_kind(v["op"]) for v in _parse_validation(msgs) or [_UNPARSED]]


def _ll_of(d: Dispatch) -> str | None:
    """The `.ll` file of the code d runs (including statically linked functions when present),
    None when there is none (verdictcheck then takes its atomics as not known)."""
    from airlean.engine.pipeline import linked_ll_for_dispatch, ll_for_dispatch
    from airlean.errors import ToolError
    from airlean.lean.exe import Mismatch
    try:
        if (d.extra or {}).get("linked_functions"):
            p, _ = linked_ll_for_dispatch(d, None)
        else:
            p, _ = ll_for_dispatch(d, None)
    except (ToolError, Mismatch):
        raise
    except Exception:  # noqa: BLE001
        return None
    return None if p is None else str(p)


def _atomics(ll: str | None) -> bool | None:
    """Whether the module at `ll` may use atomics, read by verdictcheck from the AIR
    (AirFacts.atomicsOf: None when not all of its code is in the module, a linked or external
    function, or the Lean parser rejects it)."""
    return verdict.decide("the atomics of the kernel's AIR", {"op": "atomics", "ll": ll})["atomics"]


# --------------------------------------------------------------------------- chained state
# Chained replay keeps, per (pid, epoch, command_buffer, buffer_id), the bytes our own replays
# left in that buffer. Shared by check_dispatches and airlean.record.replay.

class Chained:
    """One buffer as the chained replay knows it: spans the allocation from byte 0, of which
    only [lo, size) is known (a snapshot covers its binding's offset to the end of the
    allocation, so the known bytes are always a suffix).

    Read-only buffers (weights that a kernel does not write) can be stored copy-on-write via
    `from_readonly`, keeping a reference to the recorded snapshot without allocating or copying
    a mutable `bytearray` until a later dispatch or blit actually writes to the buffer."""
    __slots__ = ("data", "lo", "_size", "_ro", "_ro_off")

    def __init__(self, size: int):
        self.data: bytearray | None = bytearray(size)
        self.lo = size
        self._size = size
        self._ro = None
        self._ro_off = 0

    @classmethod
    def from_readonly(cls, size: int, offset: int, ref) -> Chained:
        st = cls.__new__(cls)
        st.data = None
        st.lo = offset
        st._size = size
        st._ro = ref
        st._ro_off = offset
        return st

    @property
    def size(self) -> int:
        return self._size

    def _materialize(self) -> bytearray:
        if self.data is None:
            buf = bytearray(self._size)
            if self._ro is not None:
                raw = self._ro.get() if isinstance(self._ro, LazyBytes) else self._ro
                n = min(len(raw), self._size - self._ro_off)
                if n > 0:
                    buf[self._ro_off:self._ro_off + n] = memoryview(raw)[:n]
            self.data = buf
            self._ro = None
        return self.data

    def has(self, a: int, b: int) -> bool:
        """Bytes [a, b) are all known."""
        return self.lo <= a and b <= self._size

    def read(self, a: int, b: int) -> bytes | None:
        """Bytes [a, b), or None if any of them is unknown."""
        if not self.has(a, b):
            return None
        if self.data is not None:
            return bytes(memoryview(self.data)[a:b])
        if self._ro is None:
            return b"" if a == b else None
        raw = self._ro.get() if isinstance(self._ro, LazyBytes) else self._ro
        rel_a, rel_b = a - self._ro_off, b - self._ro_off
        if rel_a < 0 or rel_b > len(raw):
            return None
        return bytes(memoryview(raw)[rel_a:rel_b])

    def write(self, a: int, data: bytes) -> bool:
        """Store known bytes at a; False (nothing stored) if they do not fit the allocation."""
        b = a + len(data)
        if b > self._size:
            return False
        buf = self._materialize()
        buf[a:b] = data
        if b >= self.lo:      # joins the known suffix (bytes below a gap stay unknown)
            self.lo = min(self.lo, a)
        return True


def blits_before(events: dict | None) -> dict:
    """(pid, epoch, seq) -> (seq of the image's previous dispatch event or None, the blits
    encoded since it as hazard.Op, the dispatch's event number n, its command buffer), from the
    ordering trace (hazard.load_traces). A dispatch is left out when an event line between it
    and the previous dispatch event is lost (Trace.lost): what ran before it is then unknown."""
    out = {}
    for img, t in (events or {}).items():
        lost, i = t.lost, 0
        prev, prev_n, blits = None, -1, []
        for op in t.ops:
            if op.kind in ("indirect_args", "icb_range", "icb_exec"):
                continue
            if op.kind != "dispatch":
                blits.append(op)
                continue
            while i < len(lost) and lost[i][1] < prev_n:
                i += 1
            if not (i < len(lost) and lost[i][0] < op.n):
                out[(*img, op.seq)] = (prev, blits, op.n, op.cb)
            prev, prev_n, blits = op.seq, op.n, []
    return out


def chain_to(state: dict, d: Dispatch, prev: tuple | None, before: dict,
             events: dict | None) -> None:
    """Bring `state` (Chained per (pid, epoch, command_buffer, buffer_id)) to the moment d runs.
    prev: key of the dispatch chained before d; before: blits_before(events). If an ordering
    event of d's image between prev and d is missing (a lost line, no events file), what ran is
    unknown: the image's state is dropped. A dispatch event between them that was not chained (a
    gap in the recording, or a filtered list: chain_sources leaves out other command buffers)
    makes its own command buffer's state unknown; the other command buffers keep theirs, as a
    dispatch writes only its own command buffer's state. The state of command buffers committed
    before d is dropped (nothing reads it again), and the blits encoded since prev are applied
    in order."""
    img = d.key()[:2]
    ent = before.get(d.key())
    skipped = []        # entries of the dispatch events between prev and d, latest first
    if ent is not None and prev is not None and prev[:2] == img:
        s = ent[0]
        while s != prev[2]:
            e = before.get((*img, s)) if s is not None and s > prev[2] else None
            if e is None:
                ent = None
                break
            skipped.append(e)
            s = e[0]
    if ent is None:
        for k in [k for k in state if k[:2] == img]:
            del state[k]
        return
    cbs = events[img].cbs
    for k in [k for k in state if k[:2] == img
              and ((cbs.get(k[2]) or {}).get("commit") or ent[2]) < ent[2]]:
        del state[k]
    for e in reversed(skipped):
        for op in e[1]:
            _apply_blit(state, img, op, events[img].buffers)
        for k in [k for k in state if k[:2] == img and k[2] == e[3]]:
            del state[k]
    for op in ent[1]:
        _apply_blit(state, img, op, events[img].buffers)


def _apply_blit(state: dict, img: tuple, op, buffers: dict) -> None:
    """Apply one blit (hazard.Op) to the chained state of its command buffer; a destination it
    cannot be applied to becomes unknown. The same buffer chained in another command buffer of
    the image becomes unknown too (the two are not ordered here)."""
    if not op.writes:         # the destination was not identified: anything may have changed
        for k in [k for k in state if k[:2] == img]:
            del state[k]
        return
    ((uid, [(lo, hi)]),) = op.writes.items()
    bid = op.bufs[uid]
    for k in [k for k in state if k[:2] == img and k[3] == bid and k[2] != op.cb]:
        del state[k]
    data = None
    if op.kind == "fill" and op.value is not None:
        data = bytes([op.value]) * (hi - lo)
    elif op.kind == "copy" and op.reads:
        ((suid, [(slo, shi)]),) = op.reads.items()
        src = state.get((*img, op.cb, op.bufs[suid]))
        data = src.read(slo, shi) if src is not None else None
    key = (*img, op.cb, bid)
    st = state.get(key)
    if st is None and data is not None and lo == 0 and hi == (buffers.get(uid) or {}).get("len"):
        st = state[key] = Chained(hi)          # the blit wrote the whole buffer
    if st is None or data is None or not st.write(lo, data):
        state.pop(key, None)


def _is_nonneg_int(v) -> bool:
    return isinstance(v, int) and not isinstance(v, bool) and v >= 0


def _resolve_indirect_from_chain(state: dict, d: Dispatch) -> tuple[Dispatch, bool]:
    """Resolve an unresolved indirect dispatch (`dispatch_kind == "indirect"`, `extra["indirect_args"]`)
    from chained Stage A buffer state when an earlier dispatch or blit in the same command buffer
    wrote its 12-byte (threadgroups) or 24-byte (Metal 4 threads + tpt) indirect arguments.
    Returns `(resolved_dispatch, used_chain)`."""
    if d.dispatch_kind != "indirect":
        return d, False
    ia = (d.extra or {}).get("indirect_args")
    if not isinstance(ia, dict):
        return d, False
    bid, off = ia.get("buffer"), ia.get("offset")
    n = ia.get("len", 12)
    if not isinstance(bid, str) or not bid or not _is_nonneg_int(off) or n not in (12, 24):
        return d, False
    raw = None
    used_chain = False
    st = state.get((d.pid, d.epoch, d.command_buffer, bid))
    if st is not None and st.has(off, off + n):
        raw = bytes(st.read(off, off + n))
        used_chain = True
    else:
        for b in (*d.buffers, *(getattr(d, "resources", None) or ())):
            if b.buffer_id == bid and b.exact() and b.offset <= off and off + n <= b.offset + b.length:
                raw = bytes(b.data[off - b.offset:off - b.offset + n])
                break
    if raw is None or len(raw) != n:
        return d, False
    import dataclasses
    import struct
    words = struct.unpack(f"<{n // 4}I", raw)
    origin = (d.origin or "").replace("indirect(unresolved)", "indirect(resolved-by-chain)")
    return dataclasses.replace(
        d,
        grid=words[:3],
        threads_per_threadgroup=words[3:] if n == 24 else d.threads_per_threadgroup,
        dispatch_kind="threads" if n == 24 else "threadgroups",
        origin=origin,
    ), used_chain


def resolve_indirect_from_chain(state: dict, d: Dispatch) -> Dispatch:
    """Resolve an unresolved indirect dispatch (`dispatch_kind == "indirect"`, `extra["indirect_args"]`)
    from chained Stage A buffer state when an earlier dispatch or blit in the same command buffer
    wrote its 12-byte (threadgroups) or 24-byte (Metal 4 threads + tpt) indirect arguments."""
    return _resolve_indirect_from_chain(state, d)[0]


def _tex_bids(d: Dispatch) -> set[str]:
    """Non-empty buffer_ids backing `d.extra["textures"]`."""
    texs = (d.extra or {}).get("textures")
    if not isinstance(texs, (list, tuple)):
        return set()
    return {t["buffer"] for t in texs if isinstance(t, dict) and isinstance(t.get("buffer"), str) and t["buffer"]}


def _tex_resources(d: Dispatch) -> list:
    """Resource entries in `d.resources` that back `d.extra["textures"]`."""
    tex_bids = _tex_bids(d)
    if not tex_bids:
        return []
    return [r for r in (getattr(d, "resources", None) or ()) if r.buffer_id and r.buffer_id in tex_bids]


def chained_inputs(state: dict, d: Dispatch) -> tuple:
    """(inputs, exact): the visible bytes of d's bindings without an exact snapshot in the
    chained state, by binding index (buffers reached through stored pointers: by buffer_id),
    and whether all of them are known. The bytes of one buffer are copied once and its bindings
    get memoryviews into them: llama.cpp binds one large buffer at several offsets of a launch,
    each binding reaching the buffer's end."""
    from airlean.gpu.render_replay import is_render_dispatch, render_inputs_exact
    if is_render_dispatch(d):
        return {}, render_inputs_exact(d)
    def chained(bid):
        return state.get((d.pid, d.epoch, d.command_buffer, bid)) if bid else None
    want = [(b.index, b) for b in d.buffers if not b.exact()]
    want += [(r.buffer_id, r) for r in d.pointer_targets() if not r.exact()]
    raw_texs = (d.extra or {}).get("textures")
    texs = raw_texs if isinstance(raw_texs, (list, tuple)) else ()
    want_ids = {k for k, _ in want}
    for r in _tex_resources(d):
        if r.buffer_id not in want_ids and not r.exact():
            want.append((r.buffer_id, r))
            want_ids.add(r.buffer_id)
    known = [(k, b) for k, b in want
             if b.buffer_id and (st := chained(b.buffer_id)) is not None and st.has(b.offset, b.offset + b.length)]
    # Pre-offset bytes `[0, b.offset)` for bindings and texture resources with `offset > 0`:
    # exact if the entry's own exact snapshot carries `data_before`, or another exact binding /
    # resource on the same `buffer_id` covers `[0, offset)`, or chained state covers `[0, offset)`.
    exact_prefix: dict[str, int] = {}
    for b in (*d.buffers, *(getattr(d, "resources", None) or ())):
        if not b.buffer_id or not b.exact():
            continue
        cov = 0
        if b.offset == 0:
            cov = b.length
        elif b.data_before is not None and len(b.data_before) >= b.offset:
            cov = b.offset + b.length
        if cov > exact_prefix.get(b.buffer_id, 0):
            exact_prefix[b.buffer_id] = cov
    want_before: list[tuple[tuple, object]] = []
    before_exact = True
    for b in d.buffers:
        if b.offset <= 0:
            continue
        if b.exact() and b.data_before is not None and len(b.data_before) >= b.offset:
            continue
        if b.buffer_id and exact_prefix.get(b.buffer_id, 0) >= b.offset:
            continue
        st = chained(b.buffer_id)
        if st is not None and st.has(0, b.offset):
            want_before.append((("before", b.index), b))
        else:
            before_exact = False
    for r in _tex_resources(d):
        if r.offset <= 0:
            continue
        if r.exact() and r.data_before is not None and len(r.data_before) >= r.offset:
            continue
        if r.buffer_id and exact_prefix.get(r.buffer_id, 0) >= r.offset:
            continue
        st = chained(r.buffer_id)
        if st is not None and st.has(0, r.offset):
            want_before.append((("before", r.buffer_id), r))
        else:
            before_exact = False
    span: dict = {}         # buffer_id -> (lo, hi): the bytes its known bindings span
    for _, b in known:
        lo, hi = span.get(b.buffer_id, (b.offset, b.offset + b.length))
        span[b.buffer_id] = min(lo, b.offset), max(hi, b.offset + b.length)
    for _, b in want_before:
        lo, hi = span.get(b.buffer_id, (0, b.offset))
        span[b.buffer_id] = min(lo, 0), max(hi, b.offset)
    views = {bid: (lo, memoryview(chained(bid).read(lo, hi))) for bid, (lo, hi) in span.items()}
    inputs = {}
    for k, b in known:
        lo, v = views[b.buffer_id]
        inputs[k] = v[b.offset - lo:b.offset - lo + b.length]
    for k, b in want_before:
        lo, v = views[b.buffer_id]
        seg = v[0 - lo:b.offset - lo]
        if k not in inputs or len(seg) > len(inputs[k]):
            inputs[k] = seg
    exact_spans: dict[str, list[tuple[int, int]]] = {}
    for b in (*d.buffers, *(getattr(d, "resources", None) or ())):
        if not b.buffer_id or not b.exact():
            continue
        exact_spans.setdefault(b.buffer_id, []).append((b.offset, b.offset + b.length))
        if b.offset > 0 and b.data_before is not None and len(b.data_before) > 0:
            exact_spans.setdefault(b.buffer_id, []).append((0, min(len(b.data_before), b.offset)))
    for _, b in known:
        if b.buffer_id:
            exact_spans.setdefault(b.buffer_id, []).append((b.offset, b.offset + b.length))
    for _, b in want_before:
        if b.buffer_id:
            exact_spans.setdefault(b.buffer_id, []).append((0, b.offset))

    def _span_covered(bid: object, lo: int, hi: int) -> bool:
        if not isinstance(bid, str) or not bid or lo >= hi:
            return False
        spans = exact_spans.get(bid)
        if not spans:
            return False
        cur = lo
        for a, b_end in sorted(spans):
            if b_end <= cur:
                continue
            if a > cur:
                return False
            cur = b_end
            if cur >= hi:
                return True
        return cur >= hi

    if raw_texs is not None and not isinstance(raw_texs, (list, tuple)):
        tex_exact = False
    elif texs:
        from airlean.gpu.runner import _DEPTH_FORMATS

        def _tex_is_exact(t: object) -> bool:
            if not isinstance(t, dict):
                return False
            ttype = t.get("type", 2)
            pf = t.get("pixel_format")
            boff = t.get("buffer_offset", 0)
            bpr = t.get("bytes_per_row")
            h = t.get("height")
            base_level = t.get("base_level", 0)
            base_slice = t.get("base_slice", 0)
            if not (_is_nonneg_int(ttype) and ttype == 2):
                return False
            if not (_is_nonneg_int(pf) and pf not in _DEPTH_FORMATS):
                return False
            if not (_is_nonneg_int(boff) and _is_nonneg_int(bpr) and bpr > 0 and _is_nonneg_int(h) and h > 0):
                return False
            if not (_is_nonneg_int(base_level) and base_level == 0 and _is_nonneg_int(base_slice) and base_slice == 0):
                return False
            return _span_covered(t.get("buffer"), boff, boff + bpr * h)

        tex_exact = all(_tex_is_exact(t) for t in texs)
    else:
        tex_exact = True
    # Sampler descriptors are not captured in full (only indices); default sampler replay is inexact.
    samplers_exact = not bool((d.extra or {}).get("samplers"))
    # Motion acceleration structures capture the t=0 keyframe only; treat replay as inexact (zero-FP).
    accels_exact = True
    if (d.extra or {}).get("acceleration_structures"):
        from airlean.gpu import raytrace
        accels_exact = not raytrace.has_motion_accel(d)
    return inputs, len(known) == len(want) and before_exact and tex_exact and samplers_exact and accels_exact


def _patched_bytes(d: Dispatch) -> dict:
    """Binding index -> [(start, end)] of its visible bytes that the replay runner overwrites
    with a replay GPU address (pointer fixups in a bound buffer; runner._execute). Every binding
    of the fixup's MTLBuffer that sees those 8 bytes is listed."""
    where = {b.index: (b.buffer_id or f"__idx{b.index}", b.offset) for b in d.buffers}
    out: dict = {}
    for f in d.pointer_fixups or ():
        if f.get("in") == "resource":
            key = f.get("buffer")
            if not key:
                continue
            a = int(f["offset"])
            for b in d.buffers:
                if where[b.index][0] == key and b.offset < a + 8 and a < b.offset + b.length:
                    out.setdefault(b.index, []).append((a - b.offset, a + 8 - b.offset))
            continue
        i = f.get("index")
        if f.get("in") != "buffer" or not str(i).isdigit() or int(i) not in where:
            continue
        key, off = where[int(i)]
        a = off + int(f["offset"])
        for b in d.buffers:
            if where[b.index][0] == key and b.offset < a + 8 and a < b.offset + b.length:
                out.setdefault(b.index, []).append((a - b.offset, a + 8 - b.offset))
    return out


def _patched_bytes_before(d: Dispatch) -> dict:
    """Binding index -> [(start, end)] in `[0, b.offset)` (`buffers_before`) overwritten by
    pointer fixups on the same MTLBuffer."""
    where = {b.index: (b.buffer_id or f"__idx{b.index}", b.offset) for b in d.buffers}
    out: dict = {}
    for f in d.pointer_fixups or ():
        if f.get("in") == "resource":
            key = f.get("buffer")
            if not key:
                continue
            a = int(f["offset"])
        else:
            i = f.get("index")
            if f.get("in") != "buffer" or not str(i).isdigit() or int(i) not in where:
                continue
            key, off = where[int(i)]
            a = off + int(f["offset"])
        for b in d.buffers:
            if b.offset > 0 and where[b.index][0] == key and a < b.offset and a + 8 > 0:
                out.setdefault(b.index, []).append((a, a + 8))
    return out


def _masked(data: bytes | None, spans) -> bytes | None:
    """`data` with the byte ranges `spans` zeroed."""
    if data is None or not spans:
        return data
    out = bytearray(data)
    for a, b in spans:
        a, b = max(a, 0), min(b, len(out))
        if a < b:
            out[a:b] = bytes(b - a)
    return bytes(out)


def _textures_replayable(d: Dispatch) -> bool:
    from airlean.gpu.runner import REPLAY_TEX_TYPES
    ex = d.extra or {}
    texs = ex.get("textures")
    smps = ex.get("samplers")
    if texs is None:
        texs = ()
    elif not isinstance(texs, (list, tuple)):
        return False
    if smps is None:
        smps = ()
    elif not isinstance(smps, (list, tuple)):
        return False
    if not (bool(texs) or bool(smps)):
        return False
    for t in texs:
        if not isinstance(t, dict):
            return False
        if not _is_nonneg_int(t.get("index")):
            return False
        if not _is_nonneg_int(t.get("pixel_format")):
            return False
        w = t.get("width")
        if not _is_nonneg_int(w) or w <= 0:
            return False
        ttype = t.get("type", 2)
        if not _is_nonneg_int(ttype) or ttype not in REPLAY_TEX_TYPES:
            return False
        if "height" in t and (not _is_nonneg_int(t["height"]) or t["height"] <= 0):
            return False
        if "depth" in t and (not _is_nonneg_int(t["depth"]) or t["depth"] <= 0):
            return False
    for s in smps:
        raw = s.get("index") if isinstance(s, dict) else s
        if not _is_nonneg_int(raw):
            return False
    return True


def _function_tables_replayable(d: Dispatch) -> bool:
    from airlean.dispatch import has_complete_function_tables
    if not has_complete_function_tables(d):
        return False
    ex = d.extra or {}
    linked = {e.get("name") for e in (ex.get("linked_functions") or ())
              if isinstance(e, dict) and e.get("name")}
    for t in ex.get("function_tables") or ():
        for e in t.get("entries") or ():
            if e is not None and e not in linked:
                return False
    return True


def not_replayable(d: Dispatch) -> str:
    """Why stage A cannot replay launch d ("": it can): the replay rebuilds only direct
    dispatches of a pipeline whose code the recording names (source, or a metallib by path: for
    Apple code the metallib under /System/, by function name and constants) and whose linked
    functions, function tables and textures it can rebuild (the recorder marks those it cannot)."""
    from airlean.gpu.render_replay import is_render_dispatch, render_not_replayable
    if is_render_dispatch(d):
        return render_not_replayable(d)
    if d.dispatch_kind not in ("threads", "threadgroups"):
        return f"dispatch kind {d.dispatch_kind}"
    ex = d.extra or {}
    if ex.get("table_changed") or any(isinstance(t, dict) and t.get("changed")
                                      for t in (ex.get("function_tables") or ())):
        return "function-table(table-changed)"
    if "(unsupported)" in d.origin:
        unsup = [w for w in d.origin.split() if w.endswith("(unsupported)")]
        if "textures-bound(unsupported)" in unsup and _textures_replayable(d):
            unsup = [w for w in unsup if w != "textures-bound(unsupported)"]
        if "raytracing(unsupported)" in unsup:
            from airlean.gpu import raytrace
            if raytrace.is_replayable(d):
                unsup = [w for w in unsup if w != "raytracing(unsupported)"]
        if "function-table(unsupported)" in unsup and _function_tables_replayable(d):
            unsup = [w for w in unsup if w != "function-table(unsupported)"]
        if unsup:
            return ", ".join(unsup) or "unsupported pipeline"
    if not (d.source or d.library_path):
        return "no code recorded"
    return ""


def default_workers() -> int:
    import os
    return max(1, min(8, (os.cpu_count() or 2) // 2))


_MODES_LOCK = threading.Lock()


def _may_form_pointers(d: Dispatch) -> bool:
    """Whether d's kernel may access memory through a pointer it obtained from data (a GPU
    address stored in a buffer or setBytes blob; hazard.bindings._forms_pointers). Unknown: yes."""
    from airlean.hazard.bindings import _binding_modes
    with _MODES_LOCK:
        m = _binding_modes(d)
    return m is None or bool(m[3])


def _writable_indices(d: Dispatch, code=None) -> set[int] | None:
    """Binding indices of `d` that the kernel may modify (or alias a writable buffer), from
    Lean's `HazardAir` binding modes; None when unknown (read back every binding conservatively)."""
    from airlean.gpu.render_replay import is_render_dispatch
    if is_render_dispatch(d):
        return None
    if code is not None or (d.extra or {}).get("textures") or (d.extra or {}).get("linked_functions") \
            or (d.extra or {}).get("acceleration_structures"):
        return None
    from airlean.errors import ToolError
    from airlean.hazard.bindings import _binding_modes
    from airlean.lean.exe import Mismatch
    try:
        with _MODES_LOCK:
            m = _binding_modes(d)
    except (ToolError, Mismatch):
        raise
    except Exception:  # noqa: BLE001 - conservative fallback
        return None
    if m is None:
        return None
    ro, declared, unused, forms_pointers, _declared_ro, _types = m
    if forms_pointers:
        return None
    ro_set = ro | unused
    written_bids = {
        b.buffer_id for b in d.buffers
        if b.buffer_id and b.index in declared and b.index not in ro_set
    }
    return {
        b.index for b in d.buffers
        if (b.index in declared and b.index not in ro_set)
        or (b.buffer_id and b.buffer_id in written_bids)
    }


def _producer_uses_atomics(d: Dispatch, code=None) -> bool:
    """Whether producer dispatch `d` may use atomics (making its replayed output schedule-dependent
    and therefore unsafe to chain as exact inputs to downstream dispatches)."""
    ex = d.extra or {}
    if ex.get("dynamic_libraries"):
        return True
    if code is not None and not str(code).endswith(".ll"):
        return True
    ll = str(code) if code is not None else _ll_of(d)
    if ll:
        return _atomics(ll) is not False
    if ex.get("linked_functions") or d.library_path:
        return True
    src = d.source or ""
    if src:
        return "atomic_" in src or "air.atomic." in src or "atomicrmw" in src or "cmpxchg" in src
    return False


def _update_chained_after_plain(state: dict, d: Dispatch, plain, writable: set[int] | None) -> None:
    """Update `state` after a successful exact plain replay. Read-only bindings that
    skipped GPU readback keep their existing chained entry or store a copy-on-write snapshot ref."""
    out_before = getattr(plain, "buffers_before", None) or {}
    for b in d.buffers:
        if not b.buffer_id:
            continue
        key = (d.pid, d.epoch, d.command_buffer, b.buffer_id)
        size = max(b.alloc_length or 0, b.offset + b.length)
        if writable is not None and b.index not in writable and b.index not in plain.buffers_out:
            st = state.get(key)
            if st is None and b.exact():
                ref = stored(b)
                if ref is not None and b.offset + len(ref) == size:
                    state[key] = Chained.from_readonly(size, b.offset, ref)
            continue
        if b.index not in plain.buffers_out:
            state.pop(key, None)
            continue
        st = state.get(key)
        had_before = st is not None and b.offset > 0 and st.has(0, b.offset)
        if st is None or st.size < size:
            st = state[key] = Chained(size)
            if b.exact():
                st.write(b.offset, b.data)
        if not st.write(b.offset, plain.buffers_out[b.index]):
            del state[key]
            continue
        if b.offset > 0 and (had_before or (b.exact() and b.data_before and len(b.data_before) == b.offset)):
            pre = out_before.get(b.index)
            if pre is None and not st.has(0, b.offset) and b.exact() and b.data_before and len(b.data_before) == b.offset:
                pre = bytes(b.data_before)
            if pre is not None and len(pre) == b.offset:
                st.write(0, pre)


_APPLIED: dict = {}      # (kernel, AIR text sha256, fixup indices) -> how each is applied
_APPLIED_LOCK = threading.Lock()


def applied_fixups(fixups, text: str, kernel: str) -> list | None:
    """(fixup, how) for each recorded pointer fixup stage B's setup applies ("taint", "raw" or
    "exact", by the element type of the binding holding it; verdictcheck `fixups`,
    lean/AIRLean/Verdict/Fixups.lean); the others are data that only looks like a GPU address.
    None when Lean cannot read the kernel's AIR `text`."""
    idx = tuple(f.get("index") for f in fixups)
    key = (kernel, hashlib.sha256(text.encode("utf-8", errors="replace")).digest(), idx)
    with _APPLIED_LOCK:
        hit = key in _APPLIED
        how = _APPLIED.get(key)
    if not hit:
        (a,) = verdict.ask([{"op": "fixups", "text": text, "kernel": kernel, "indices": list(idx)}])
        how = None if "error" in a else a["how"]
        with _APPLIED_LOCK:
            if len(_APPLIED) >= 64:
                _APPLIED.pop(next(iter(_APPLIED)))
            _APPLIED[key] = how
    return None if how is None else [(f, h) for f, h in zip(fixups, how) if h]


def replay_view(d: Dispatch) -> tuple:
    """(d as stage A replays it, whether every pointer the replay rewrites is known to be one).
    The recorder lists any aligned 8 bytes equal to a live GPU address as a pointer fixup, also
    two uint32 indices that happen to form one; the replay keeps the fixups stage B applies
    (applied_fixups) and leaves the others as the data they are. Not known: the kernel's AIR is
    unknown, or a kept fixup sits in a byte buffer, which may hold either."""
    if not d.pointer_fixups:
        return d, True
    if "(unsupported)" in (d.origin or ""):
        return d, False
    from airlean.engine.pipeline import ll_for_dispatch
    ll, _how = ll_for_dispatch(d, None)
    kept = applied_fixups(d.pointer_fixups, Path(ll).read_text(), d.kernel) if ll else None
    if kept is None:
        return d, False
    sure = all(how in ("exact", "raw") for _f, how in kept)
    if len(kept) == len(d.pointer_fixups):
        return d, sure
    import dataclasses
    return dataclasses.replace(d, pointer_fixups=[f for f, _how in kept]), sure


def validation_reports(d: Dispatch, val, exact: bool) -> list:
    """The reports of validation replay `val` of `d` with their finding kind and tier
    (validation_findings), decided by verdictcheck (Verdict.parseValidation, validationTier)."""
    from airlean.gpu.render_replay import is_render_dispatch, render_function_names
    msgs = val.validation_messages
    addressed = any(v["address"] is not None for v in _parse_validation(msgs))
    is_render = is_render_dispatch(d)
    req = {"op": "validation", "messages": msgs, "kernel": d.kernel, "exact": exact,
           "late": bool(val.late), "sure": replay_view(d)[1],
           "may_form_pointers": (None if is_render else _may_form_pointers(d)) if addressed else None}
    if is_render:
        req["functions"] = render_function_names(d)
    return verdict.decide(f"stage A's validation reports of {d.kernel}", req)["reports"]


def nondet_tier(det: dict, ll: str | None, kernel: str = "") -> str:
    """The tier of a nondeterminism race (details of the finding check_dispatches made: on exact
    inputs, the plain run ok, buffers that differed): CONFIRMED when the kernel's AIR `ll` uses no
    atomics (read by verdictcheck from the file, AirFacts.atomicsOf) and the replay rewrote no
    stored pointers and validation reported no out-of-bounds access in the launch, decided by
    verdictcheck (Verdict.nondetTier)."""
    req = {"op": "nondet", "exact": det.get("inputs_exact") is True,
           "plain_ok": bool(det.get("plain_ok", True)), "ll": ll,
           "differs": bool(det.get("buffers")), "fixups": bool(det.get("pointer_fixups")),
           "oob": bool(det.get("oob")), "kernel": kernel}
    return verdict.decide("stage A's nondeterminism tier", req)["tier"] or SUSPECT


def validation_findings(d: Dispatch, val, exact: bool, plain_status: str = "ok") -> list:
    """Stage A's findings from one validation replay `val` (a GpuResult) of `d`: CONFIRMED
    out-of-bounds kinds only when every input was exact (`exact`), the report is about this
    replay (`about`, not GpuResult.late) and, for a report by GPU address, the kernel cannot
    form pointers from data: the replay keeps a stored GPU address the recorder did not
    resolve, which points nowhere in the replay. `plain_status` is the status of the run
    without validation (a timeout only under validation is reported). Every report is SUSPECT
    when the replay rewrote 8 bytes that may be data rather than a pointer (replay_view).
    The tiers: validation_reports."""
    out = []
    if val.status == "validation":
        sure = replay_view(d)[1]
        for v in validation_reports(d, val, exact):
            kind = v["kind"]
            if kind == "stack-overflow":
                # recursion deeper than the pipeline's maxCallStackDepth (recorded and restored
                # faithfully on replay): undefined per Metal; CONFIRMED when exact, about, !late, sure
                out.append(Finding(
                    kind="stack-overflow", tier=v["tier"], kernel=d.kernel,
                    message=("GPU shader validation: call stack overflow (recursion deeper than "
                             "the pipeline's maxCallStackDepth; undefined per the Metal spec)"
                             + ("" if exact else " (inputs not fully reconstructed)")
                             + ("" if about(v, d) else f" (the report names compute function "
                                                       f"{v['function']!r}, not this kernel)")
                             + (" (possibly a late report of an earlier replay of this kernel in the "
                                "same validation worker: a replay in a fresh process did not report it)"
                                if val.late else "")
                             + ("" if sure else " (the replay rewrote recorded GPU addresses in "
                                                "memory that may hold data instead)")),
                    src=frame_src(d, v["frame"]),
                    dispatch_origin=d.origin,
                    details=dict(source="gpu-validation", inputs_exact=exact, grid=list(d.grid),
                                 tpt=list(d.threads_per_threadgroup), kind=d.dispatch_kind,
                                 raw=val.validation_messages[:2],
                                 **({"gpu_frame": v["frame"]} if v["frame"] else {}))))
                continue
            if kind == "misaligned":
                first = next(
                    (ln.strip()[:200] for m in val.validation_messages for ln in m.splitlines()
                     if _TENSOR_ALIGN_RE.search(ln)),
                    val.validation_messages[0][:200] if val.validation_messages else "tensor alignment error",
                )
                out.append(Finding(
                    kind="misaligned", tier=v["tier"], kernel=d.kernel,
                    message=(f"GPU shader validation: {first}"
                             + ("" if exact else " (inputs not fully reconstructed)")
                             + ("" if about(v, d) else f" (the report names compute function "
                                                       f"{v['function']!r}, not this kernel)")
                             + (" (possibly a late report of an earlier replay of this kernel in the "
                                "same validation worker: a replay in a fresh process did not report it)"
                                if val.late else "")
                             + ("" if sure else " (the replay rewrote recorded GPU addresses in "
                                                "memory that may hold data instead)")),
                    src=frame_src(d, v["frame"]),
                    dispatch_origin=d.origin,
                    details=dict(source="gpu-validation", inputs_exact=exact, grid=list(d.grid),
                                 tpt=list(d.threads_per_threadgroup), kind=d.dispatch_kind,
                                 raw=val.validation_messages[:2],
                                 **({"gpu_frame": v["frame"]} if v["frame"] else {}))))
                continue
            if kind == "gpu-validation":
                # a validation report this parser does not understand: keep it, unclassified
                out.append(Finding(
                    kind="gpu-validation", tier=SUSPECT, kernel=d.kernel,
                    message="GPU shader validation reported an error: "
                            + (val.validation_messages[0][:200] if val.validation_messages else "?"),
                    dispatch_origin=d.origin,
                    details=dict(source="gpu-validation", raw=val.validation_messages[:2])))
                continue
            where = (f"{v['space']} offset {v['offset']}" if v["offset"] is not None
                     else f"{v['space']} {v['address']}")
            lens = ", ".join(f"buffer({b.index}) {b.length}B" for b in sorted(d.buffers, key=lambda x: x.index))
            stored = v["address"] is not None and _may_form_pointers(d)
            out.append(Finding(
                kind=kind, kernel=d.kernel, tier=v["tier"],
                message=(f"GPU shader validation: invalid {v['op']} at {where}"
                         + ("" if exact else " (inputs not fully reconstructed)")
                         + ("" if about(v, d) else f" (the report names compute function "
                                                   f"{v['function']!r}, not this kernel)")
                         + (" (possibly a late report of an earlier replay of this kernel in the "
                            "same validation worker: a replay in a fresh process did not report it)"
                            if val.late else "")
                         + (" (the kernel can load pointers from memory: the address may be a "
                            "stored GPU address the recording did not resolve)" if stored else "")
                         + ("" if sure else " (the replay rewrote recorded GPU addresses in "
                                            "memory that may hold data instead)")),
                src=frame_src(d, v["frame"]),
                address=f"{where}; bound: {lens}", dispatch_origin=d.origin,
                details=dict(source="gpu-validation", inputs_exact=exact, grid=list(d.grid),
                             tpt=list(d.threads_per_threadgroup), kind=d.dispatch_kind,
                             raw=val.validation_messages[:2],
                             **({"gpu_frame": v["frame"]} if v["frame"] else {}))))
    elif val.status == "timeout" and plain_status == "ok":
        out.append(Finding(kind="nonterminating", tier=SUSPECT, kernel=d.kernel,
                           message="timed out under validation but not without it",
                           dispatch_origin=d.origin))
    return out


# --------------------------------------------------------------------------- GPU-written ICB chaining


@dataclass
class IcbProducerStep:
    """One recorded producer compute dispatch that populated an MTLIndirectCommandBuffer."""
    dispatch: Dispatch
    rd: Dispatch
    code: str | Path | None
    inputs: dict
    inputs_exact: bool
    plain_ok: bool
    sure: bool
    uses_atomics: bool
    seq: int
    command_buffer: int
    key: tuple


@dataclass
class IcbChainState:
    """Accumulated GPU-written ICB producer chain for one `(pid, epoch, icb_id)`."""
    producers: list[IcbProducerStep] = field(default_factory=list)
    exact: bool = True
    gap_reasons: list[str] = field(default_factory=list)


def _producer_icb_ids(d: Dispatch) -> list[str]:
    """Distinct `icb_id`s written/targeted by producer dispatch `d`."""
    ex = d.extra or {}
    ids: list[str] = []
    seen: set[str] = set()
    for f in ex.get("icb_fixups") or ():
        if isinstance(f, dict) and isinstance(f.get("icb"), str) and f["icb"] and f["icb"] not in seen:
            seen.add(f["icb"])
            ids.append(f["icb"])
    for r in ex.get("icb_resources") or ():
        if not isinstance(r, dict) or not isinstance(r.get("icb"), str) or not r["icb"]:
            continue
        usage = int(r.get("usage") or 0)
        if ((usage & 2) != 0 or usage == 0) and r["icb"] not in seen:
            seen.add(r["icb"])
            ids.append(r["icb"])
    return ids


def _icb_target_pipelines_valid(producers: list[IcbProducerStep], consumer: Dispatch, spec) -> tuple[bool, set[str], str]:
    """Verify every target pipeline referenced in `producers` and `consumer` can be rebuilt cleanly.
    Returns `(ok, target_kernel_names, error_reason)`."""
    kernels: set[str] = set()
    for p in producers:
        ex = p.dispatch.extra or {}
        pipes = ex.get("icb_pipelines") or {}
        for f in ex.get("pso_fixups") or ():
            if not isinstance(f, dict) or not isinstance(f.get("pso"), str) or not f["pso"]:
                return False, set(), f"producer {p.dispatch.kernel!r} has malformed pso_fixup"
            pspec = pipes.get(f["pso"])
            if not isinstance(pspec, dict) or not pspec.get("kernel"):
                return False, set(), f"producer {p.dispatch.kernel!r} references unrecorded pipeline {f['pso']}"
            if "(unsupported)" in str(pspec.get("note") or ""):
                return False, set(), f"target pipeline {pspec['kernel']!r} is unsupported ({pspec['note']})"
            if not (pspec.get("source") or pspec.get("library_path")):
                return False, set(), f"target pipeline {pspec['kernel']!r} has no recorded code"
            kernels.add(str(pspec["kernel"]))
        for f in ex.get("icb_fixups") or ():
            if not isinstance(f, dict) or not isinstance(f.get("icb"), str) or not f["icb"]:
                return False, set(), f"producer {p.dispatch.kernel!r} has malformed icb_fixup"
    if spec.descriptor.inherit_pipeline_state:
        if not (consumer.source or consumer.library_path):
            return False, set(), "inherited ICB pipeline has no recorded code"
        if "(unsupported)" in (consumer.origin or ""):
            return False, set(), f"inherited ICB pipeline is unsupported ({consumer.origin})"
        if consumer.kernel:
            kernels.add(consumer.kernel)
    return True, kernels, ""


def _apply_icb_blits(icb_state: dict, img: tuple, blits: list, buffers: dict) -> None:
    """Update `icb_state` for any `icb_reset` / `icb_copy` blits recorded in `events`."""
    for op in blits:
        if op.kind == "icb_reset":
            if not op.writes:
                for k, st in icb_state.items():
                    if k[:2] == img:
                        st.exact = False
                        st.gap_reasons.append("unidentified icb_reset blit")
                continue
            ((uid, [(lo, hi)]),) = op.writes.items()
            bid = op.bufs.get(uid)
            if not bid:
                continue
            k = (*img, bid)
            max_cnt = (buffers.get(uid) or {}).get("len") or 0
            if lo == 0 and max_cnt and hi >= max_cnt:
                icb_state.pop(k, None)
            elif k in icb_state:
                icb_state[k].exact = False
                icb_state[k].gap_reasons.append("partial icb_reset after GPU producer")
        elif op.kind == "icb_copy":
            if not op.writes:
                for k, st in icb_state.items():
                    if k[:2] == img:
                        st.exact = False
                        st.gap_reasons.append("unidentified icb_copy blit")
                continue
            ((uid, _spans),) = op.writes.items()
            bid = op.bufs.get(uid)
            if bid and (*img, bid) in icb_state:
                icb_state[(*img, bid)].exact = False
                icb_state[(*img, bid)].gap_reasons.append("icb_copy blit after GPU producer")


def _chain_icb_state(icb_state: dict, d: Dispatch, prev: tuple | None,
                     before: dict, events: dict | None) -> bool:
    """Update `icb_state` across the ordering trace between `prev` and `d`.
    Returns True if the ordering trace between `prev` and `d` is contiguous (no lost events)."""
    img = d.key()[:2]
    ent = before.get(d.key())
    skipped = []
    if ent is not None and prev is not None and prev[:2] == img:
        s = ent[0]
        while s != prev[2]:
            e = before.get((*img, s)) if s is not None and s > prev[2] else None
            if e is None:
                ent = None
                break
            skipped.append(e)
            s = e[0]
    if ent is None:
        for k, st in icb_state.items():
            if k[:2] == img:
                st.exact = False
                st.gap_reasons.append("ordering trace missing or has lost events")
        return False
    buffers = getattr(events[img], "buffers", None) or {}
    for e in reversed(skipped):
        _apply_icb_blits(icb_state, img, e[1], buffers)
    _apply_icb_blits(icb_state, img, ent[1], buffers)
    return True


def assess_icb_chain(
    chain: IcbChainState | None,
    d: Dispatch,
    inputs: dict,
    chained_exact: bool,
    *,
    trace_ok: bool = True,
    last_key_before: tuple | None = None,
    blits_since_prev: list | None = None,
) -> tuple[bool, bool, set[str], set[str], str]:
    """Gate whether an `icb_exec` dispatch is replayable and whether its full ICB chain is exact.

    Zero-FP rule: returns `exact=True` (eligible for CONFIRMED) ONLY when every producer input,
    every referenced buffer/resource, every target pipeline, and the ordering trace across the
    entire ICB chain are exact with zero gaps.

    Returns `(replayable, exact, target_kernels, preserve_producer_bufs, reason)`.
    """
    from airlean.record.reader import parse_icb_exec
    spec, why = parse_icb_exec(d)
    if spec is None:
        return False, False, set(), set(), f"icb_exec invalid: {why}"
    if chain is None or not chain.producers:
        return False, False, set(), set(), "no producer dispatch recorded for GPU-written ICB"
    ok_pipes, target_kernels, pwhy = _icb_target_pipelines_valid(chain.producers, d, spec)
    if not ok_pipes:
        return False, False, set(), set(), pwhy
    if spec.indirect_range is not None:
        ib_bid, _ib_off = spec.indirect_range
        all_bids = {b.buffer_id for b in (*d.buffers, *(getattr(d, "resources", None) or ())) if b.buffer_id}
        if ib_bid not in all_bids:
            return False, False, set(), set(), f"indirect range buffer {ib_bid!r} not recorded"

    # Check if any inexact consumer resource was solely passed through from an immediately
    # preceding deterministic exact producer in the same command buffer with no intervening ops.
    preserve: set[str] = set()
    last_prod = chain.producers[-1]
    immediate_prod_ok = (
        trace_ok
        and last_key_before == last_prod.key
        and not blits_since_prev
        and last_prod.command_buffer == d.command_buffer
        and last_prod.inputs_exact
        and last_prod.plain_ok
        and not last_prod.uses_atomics
    )
    prod_exact_bids: set[str] = set()
    if immediate_prod_ok:
        for pb in (*last_prod.dispatch.buffers, *(getattr(last_prod.dispatch, "resources", None) or ())):
            if pb.buffer_id and (pb.exact() or pb.index in last_prod.inputs or pb.buffer_id in last_prod.inputs):
                prod_exact_bids.add(pb.buffer_id)

    reasons: list[str] = []
    if not chain.exact:
        reasons.extend(chain.gap_reasons or ["ICB chain has recording gaps"])
    if not trace_ok:
        reasons.append("ordering trace missing or has lost events")
    if spec.heaps_used:
        reasons.append("consumer encoder uses useHeap (resources not enumerated)")
    if spec.has_cpu_commands:
        reasons.append("ICB mixes CPU-encoded and GPU-encoded commands")
    if spec.post_write_blit:
        reasons.append("ICB modified by blit after GPU producer")
    if spec.has_icb_copy:
        reasons.append("ICB was target of copyIndirectCommandBuffer")
    origin = d.origin or ""
    if "(unsupported)" in origin:
        reasons.append(f"unsupported origin ({origin})")
    if "icb(changed-before-commit)" in origin or "indirect(changed-before-commit)" in origin:
        reasons.append("ICB or range buffer changed before commit")

    for p in chain.producers:
        if not p.inputs_exact:
            reasons.append(f"producer {p.dispatch.kernel!r} inputs not exact")
        if not p.plain_ok:
            reasons.append(f"producer {p.dispatch.kernel!r} plain replay did not succeed")
        if not p.sure:
            reasons.append(f"producer {p.dispatch.kernel!r} has uncertain pointer fixups")
        if p.uses_atomics:
            reasons.append(f"producer {p.dispatch.kernel!r} uses atomics")

    if not replay_view(d)[1]:
        reasons.append("consumer has uncertain pointer fixups")

    # Verify every buffer & resource of the consumer is exact (via snapshot, chained state, or
    # immediately preceding exact producer).
    all_cons_exact = True
    for b in d.buffers:
        if not b.exact() and b.index not in inputs:
            if b.buffer_id and b.buffer_id in prod_exact_bids:
                preserve.add(b.buffer_id)
            else:
                all_cons_exact = False
                reasons.append(f"consumer buffer({b.index}) not exact")
        if b.offset > 0 and not (b.exact() and b.data_before is not None and len(b.data_before) >= b.offset):
            if ("before", b.index) not in inputs and not (b.buffer_id and b.buffer_id in prod_exact_bids):
                all_cons_exact = False
                reasons.append(f"consumer buffer({b.index}) pre-offset bytes not exact")
    for r in getattr(d, "resources", None) or ():
        if not r.exact() and r.buffer_id not in inputs:
            if r.buffer_id and r.buffer_id in prod_exact_bids:
                preserve.add(r.buffer_id)
            else:
                all_cons_exact = False
                reasons.append(f"consumer resource {r.buffer_id!r} not exact")
    if not chained_exact and not preserve and all_cons_exact:
        # e.g. unexact textures or samplers on consumer
        all_cons_exact = False
        reasons.append("consumer textures or samplers not exact")

    exact = all_cons_exact and not reasons
    return True, exact, target_kernels, preserve, "; ".join(reasons)


def icb_validation_findings(d: Dispatch, val, exact: bool, target_kernels: set[str],
                            plain_status: str = "ok") -> list:
    """Convert Stage A validation replay results of an `icb_exec` chain into `Finding`s,
    delegating every tier decision to Lean (`verdictcheck`)."""
    out = []
    if val.status == "validation":
        parsed = _parse_validation(val.validation_messages)
        if not parsed:
            out.append(Finding(
                kind="gpu-validation", tier=SUSPECT, kernel=d.kernel,
                message="GPU shader validation reported an error during ICB execution: "
                        + (val.validation_messages[0][:200] if val.validation_messages else "?"),
                dispatch_origin=d.origin,
                details=dict(source="gpu-validation", via="icb-gpu-replay",
                             inputs_exact=exact, raw=val.validation_messages[:2]),
            ))
            return out
        # Group messages by attributed kernel so Lean's `about` check verifies target membership.
        fallback_kernel = next(iter(target_kernels)) if len(target_kernels) == 1 else d.kernel

        def target_of(fn: str | None) -> str:
            if fn in target_kernels:
                return fn
            if fn is None:
                return fallback_kernel
            return d.kernel

        by_fn: dict[str, bool] = {}
        for v in parsed:
            fn = v["function"]
            ak = target_of(fn)
            in_targets = ak in target_kernels and (fn is not None or len(target_kernels) == 1)
            by_fn[ak] = by_fn.get(ak, True) and in_targets
        # Ask Lean once per attributed kernel with all validation messages, keeping matching reports.
        seen_rep: set = set()
        for attr_k, attr_in_targets in by_fn.items():
            attr_exact = exact and attr_in_targets
            req = {
                "op": "validation",
                "messages": val.validation_messages,
                "kernel": attr_k,
                "exact": attr_exact,
                "late": bool(val.late),
                "sure": attr_exact,
                "may_form_pointers": None,
            }
            reports = verdict.decide(f"stage A ICB validation reports of {attr_k}", req)["reports"]
            for r in reports:
                rfn = r.get("function")
                if target_of(rfn) != attr_k:
                    continue
                rkey = (r["kind"], r["op"], r["space"], r["offset"], r["address"], rfn)
                if rkey in seen_rep:
                    continue
                seen_rep.add(rkey)
                kind = r["kind"]
                if kind == "gpu-validation":
                    out.append(Finding(
                        kind="gpu-validation", tier=SUSPECT, kernel=attr_k,
                        message="GPU shader validation reported an error during ICB execution: "
                                + (val.validation_messages[0][:200] if val.validation_messages else "?"),
                        dispatch_origin=d.origin,
                        details=dict(source="gpu-validation", via="icb-gpu-replay",
                                     inputs_exact=attr_exact, raw=val.validation_messages[:2],
                                     **({"reported_function": rfn} if rfn and rfn != attr_k else {})),
                    ))
                    continue
                where = (f"{r['space']} offset {r['offset']}" if r["offset"] is not None
                         else f"{r['space']} {r['address']}")
                fn_note = f" (reported function {rfn!r})" if rfn and rfn != attr_k else ""
                exact_note = (
                    ("" if exact else " (ICB chain inputs not fully reconstructed)")
                    + ("" if attr_in_targets else " (reported function not uniquely attributable to an ICB target kernel)")
                )
                out.append(Finding(
                    kind=kind, kernel=attr_k, tier=r["tier"],
                    message=(f"GPU shader validation (ICB replay): invalid {r['op']} at {where}"
                             f"{fn_note}{exact_note}"),
                    src=frame_src(d, r["frame"]),
                    address=where,
                    dispatch_origin=d.origin,
                    details=dict(source="gpu-validation", via="icb-gpu-replay",
                                 inputs_exact=attr_exact, kind=d.dispatch_kind,
                                 raw=val.validation_messages[:2],
                                 **({"reported_function": rfn} if rfn and rfn != attr_k else {}),
                                 **({"gpu_frame": r["frame"]} if r["frame"] else {})),
                ))
    elif val.status == "timeout" and plain_status == "ok":
        out.append(Finding(
            kind="nonterminating", tier=SUSPECT, kernel=d.kernel,
            message="ICB execution timed out under validation but not without it",
            dispatch_origin=d.origin,
            details=dict(via="icb-gpu-replay"),
        ))
    return out


def _cb_waves(ordered: list, events: dict | None = None) -> list[list]:
    """Partition recording-ordered dispatches into contiguous waves whose command buffers
    `(pid, epoch, command_buffer)` do not overlap across wave boundaries.

    Because `chain_to` only shares state within a command buffer (and cross-CB blits only
    affect command buffers open at the same point in the trace), distinct waves can run
    their phase-1 plain replays independently in parallel and produce identical chained
    inputs to serial execution."""
    if not ordered:
        return []
    key_to_idx = {d.key(): idx for idx, d in enumerate(ordered)}
    first_of: dict = {}
    last_of: dict = {}
    for idx, d in enumerate(ordered):
        cb = (d.pid, d.epoch, d.command_buffer)
        first_of.setdefault(cb, idx)
        last_of[cb] = idx
    # If events record a blit on `cb` before an earlier dispatch of another command buffer,
    # pull `cb`'s start back to that point so both command buffers stay in one wave.
    for img, t in (events or {}).items():
        cur_idx = -1
        for op in t.ops:
            if op.kind == "dispatch":
                idx = key_to_idx.get((*img, op.seq))
                if idx is not None:
                    cur_idx = idx
            else:
                cb = (*img, op.cb)
                if cb in first_of and cur_idx >= 0 and cur_idx < first_of[cb]:
                    first_of[cb] = cur_idx
    # Pull any `icb_exec` command buffer's start back to its earliest producer dispatch so
    # cross-command-buffer GPU-written ICB chains stay in the same wave.
    icb_first_prod: dict[tuple[int, int, str], int] = {}
    for idx, d in enumerate(ordered):
        for iid in _producer_icb_ids(d):
            icb_first_prod.setdefault((d.pid, d.epoch, iid), idx)
        if d.dispatch_kind == "icb_exec":
            iid = ((d.extra or {}).get("icb_exec") or {}).get("icb")
            if isinstance(iid, str) and iid:
                pidx = icb_first_prod.get((d.pid, d.epoch, iid))
                cb = (d.pid, d.epoch, d.command_buffer)
                if pidx is not None and cb in first_of and pidx < first_of[cb]:
                    first_of[cb] = pidx
    # Expand each index to the furthest end of any CB active at or before it.
    span_end = [idx for idx in range(len(ordered))]
    for cb, lo in first_of.items():
        hi = last_of[cb]
        if hi > span_end[lo]:
            span_end[lo] = hi
    waves: list[list] = []
    start, end = 0, -1
    for idx in range(len(ordered)):
        if span_end[idx] > end:
            end = span_end[idx]
        if idx == end:
            waves.append(ordered[start:idx + 1])
            start = idx + 1
    return waves


def check_dispatches(dispatches: list, *, timeout_s: float = 120, repeats: int = 0,
                     only: set | None = None, code_for=None,
                     dedupe: bool = True, plain_isolate: bool = True,
                     keep_outputs: bool = False, validate: bool = True,
                     workers: int | None = None,
                     events: dict | None = None, keep=None, store=None,
                     deadline: float | None = None, progress=None,
                     rt_fuzz: bool = False) -> list:
    """code_for(d) -> path of .ll/.metal/.metallib to run instead of the recorded code.
    events: the recording's ordering trace (hazard.load_traces); None: nothing is chained.
    only: Dispatch.key() of the launches to validate; the others only run plainly, for chaining
    (None: all). keep(chk) -> (group, rank) or None: only the GpuCheck of the lowest rank in its
    group keeps its reconstructed `inputs`, and none for which keep gives None (None: all keep
    them); analyze keeps those of the launch stage B runs per signature, so the bytes do not add
    up over a long recording.

    Phase 1: plain runs that chain outputs into later dispatches of the same command buffer
    (through the blits recorded between them). With `workers > 1` (for both `plain_isolate=True`
    and `plain_isolate=False`), independent command-buffer waves (`_cb_waves`) run their phase-1
    plain replays in parallel while deduplication and timing-sensitive nondeterminism repeats
    (`repeats > 1`) stay serialized in recording order (draining in-flight plain waves before
    running repeats).
    Phase 2: the validation replays, which depend only on phase 1's reconstructed inputs, run
    in `workers` parallel worker processes (default: half the cores, at most 8) while phase 1
    goes on, at most 2 * workers waiting, so the reconstructed inputs of a long recording are
    not all held at once (llama.cpp: 11 GB); each worker process is reused for many replays
    (ValidationWorker). workers=1 keeps the fully serial behaviour (a fresh
    process per replay). Results do not depend on `workers` (tests/recorder/test_gpucheck_parallel.py)."""
    from airlean.engine.pipeline import apple_origin, launch_signature
    from airlean.gpu.runner import run_icb_chain_on_gpu, run_on_gpu
    if workers is None:
        workers = default_workers()

    if len({d.key() for d in dispatches}) != len(dispatches):
        events = None   # an exec'd image of a recording before format 1.1 reuses the keys of the
                        # first, and buffer ids may repeat across images: nothing is chained
    state: dict = {}   # (pid, epoch, command_buffer, buffer_id) -> Chained
    icb_state: dict[tuple[int, int, str], IcbChainState] = {}
    before = blits_before(events)
    seen_exact: set = set()
    seen_inexact: set = set()
    slots = []         # GpuCheck per dispatch in recording order (None: its validation pending)
    best: dict = {}    # group -> (rank, index into slots) of the GpuCheck keeping its inputs
    # Track which dispatches consumed chained inputs and which command buffers had a validation fault
    # so downstream consumers of a faulting producer cannot keep CONFIRMED findings.
    consumed_chain: set[tuple] = set()
    cb_fault_seq: dict[tuple, int] = {}
    faulted_keys: set[tuple] = set()
    icb_producer_keys: dict[tuple, list[tuple]] = {}
    faulted_sigs: set = set()
    dup_exact_cb: list[tuple] = []
    dup_exact_keys: list[tuple] = []

    def put(chk: GpuCheck, k: int | None = None) -> None:
        if k is None:
            k = len(slots)
            slots.append(chk)
        else:
            slots[k] = chk
        if keep is not None:
            g = keep(chk)
            old = best.get(g[0]) if g else None
            if g is None or old is not None and old[0] < g[1]:
                chk.inputs = {}
                return
            if old is not None:
                slots[old[1]].inputs = {}
            best[g[0]] = (g[1], k)
        if store is not None and chk.inputs:
            chk.inputs = {idx: store.put(val) for idx, val in chk.inputs.items()}

    # 2) validation runs (phase 2), started as phase 1 hands them over
    def finish(job, val):
        k, _rd, code, inputs, exact, plain_status, nondet, d, ll, sig, icb_ctx, nondet_incomplete, nondet_reason = job
        # late reports may be another launch's: not this launch's messages (analyze triage)
        chk = GpuCheck(d, val.status, exact, messages=[] if val.late else list(val.validation_messages),
                       error=val.error, inputs=inputs,
                       nondet_incomplete=nondet_incomplete, nondet_reason=nondet_reason)
        if icb_ctx is not None:
            chk.findings = icb_validation_findings(d, val, exact, icb_ctx["target_kernels"], plain_status)
        else:
            chk.findings = validation_findings(d, val, exact, plain_status)
        if val.status == "validation" and not val.late and any(
            f.kind in ("oob-write", "oob-read") for f in chk.findings
        ):
            faulted_keys.add(d.key())
            if sig is not None:
                faulted_sigs.add(sig)
            if d.command_buffer:
                cb_key = (d.pid, d.epoch, d.command_buffer)
                prev_s = cb_fault_seq.get(cb_key)
                if prev_s is None or d.seq < prev_s:
                    cb_fault_seq[cb_key] = d.seq
        oob = {f.kind for f in chk.findings} & {"oob-read", "oob-write"}
        for f in nondet:
            if f.details["source"] in (GUARD_SOURCE, "non-interference"):
                if f.kind not in oob:       # else validation reported it, with its offset
                    chk.findings.append(f)
                continue
            if oob:
                # a stray write can land in an output; a read past a buffer can read bytes that
                # change from run to run (another buffer of the launch, a reused allocation)
                f.message += "; validation reports an out-of-bounds access in this launch, which may cause it"
                f.details["oob"] = sorted(oob)
            f.tier = nondet_tier(f.details, ll, f.kernel)
            chk.findings.append(f)
        if (d.extra or {}).get("linked_functions"):
            for f in chk.findings:      # a rebuilt pipeline (preview, findings.gate_preview)
                f.details = dict(f.details or {}, via="linked-pipeline")
        if (rt_fuzz and not chk.findings and not _expired()
                and (d.extra or {}).get("acceleration_structures")):
            from airlean.gpu import raytrace
            if raytrace.is_replayable(d):
                chk.findings.extend(
                    raytrace.fuzz_ray_buffers(
                        d, inputs=inputs, timeout_s=_rem_timeout(), code=code,
                    )
                )
        put(chk, k)

    import concurrent.futures as cf
    import time

    from airlean.errors import ToolError
    from airlean.gpu.runner import GpuResult
    from airlean.lean.exe import Mismatch
    stage_cb = getattr(progress, "stage", None) if progress is not None else None
    ordered = sorted(dispatches, key=lambda x: x.key())
    total_a = len(ordered)
    done_a = 0
    local = threading.local()
    pool_workers = []
    pool_workers_lock = threading.Lock()
    ex = cf.ThreadPoolExecutor(workers) if workers > 1 else None
    pending: dict = {}      # future -> list[job]
    val_queue: list = []    # jobs buffered for batched QUIET drain
    # Keep total in-flight + queued validation jobs bounded to 2 * workers (reconstructed input
    # memory cap), while batching clean launches up to min(VAL_BATCH, workers).
    patched_run = ValidationWorker.run is not _ORIG_VALIDATION_RUN
    val_batch_sz = (1 if (ex is None or patched_run)
                    else min(VAL_BATCH, workers, max(1, (total_a + workers - 1) // workers)))

    def _expired() -> bool:
        return deadline is not None and time.monotonic() >= deadline

    def _rem_timeout(default_s: float = timeout_s) -> float:
        if deadline is None:
            return default_s
        return min(default_s, max(0.1, deadline - time.monotonic()))

    def run_batch_job(batch):
        if _expired():
            return [None] * len(batch)
        w = getattr(local, "w", None)
        if w is None:
            w = local.w = ValidationWorker()
            with pool_workers_lock:
                pool_workers.append(w)
        rem = _rem_timeout()
        if len(batch) == 1:
            j = batch[0]
            return [w.run(j[1], code=j[2], inputs=j[3], timeout_s=rem)]
        per = max(0.1, rem / len(batch)) if deadline is not None else rem
        return w.run_batch([(j[1], j[2], j[3], per) for j in batch])

    def collect(limit_jobs: int) -> bool:
        while pending and sum(len(b) for b in pending.values()) + len(val_queue) > limit_jobs:
            wait_t = None
            if deadline is not None:
                wait_t = deadline - time.monotonic()
                if wait_t <= 0:
                    return False
            done, _ = cf.wait(pending, timeout=wait_t, return_when=cf.FIRST_COMPLETED)
            if not done:
                return False
            for f in done:
                batch = pending.pop(f)
                try:
                    vals = f.result()
                except (ToolError, Mismatch):  # a corrupt/changed recording or Lean mismatch stops the run
                    raise
                except Exception as e:  # noqa: BLE001  one launch's failure, not the stage's
                    vals = [GpuResult(status="error", error=f"{type(e).__name__}: {e}")] * len(batch)
                for job, val in zip(batch, vals):
                    if val is not None:
                        finish(job, val)
        return True

    def flush_val(force: bool = False) -> None:
        if ex is None or not val_queue or _expired():
            return
        if not force and len(val_queue) < val_batch_sz:
            return
        while val_queue and (force or len(val_queue) >= val_batch_sz):
            if _expired():
                break
            take = min(val_batch_sz, len(val_queue))
            batch = val_queue[:take]
            del val_queue[:take]
            pending[ex.submit(run_batch_job, batch)] = batch
            if not collect(2 * workers):
                break

    def run_icb_val_job(job):
        if _expired():
            return [None]
        icb_ctx = job[10]
        return [run_icb_chain_on_gpu(
            icb_ctx["producers"], job[7],
            consumer_inputs=job[3],
            preserve_producer_bufs=icb_ctx["preserve"],
            validation=True, timeout_s=_rem_timeout(), isolate=True, outputs=False,
        )]

    def validate_later(job) -> None:
        if _expired():
            return
        icb_ctx = job[10]
        if icb_ctx is not None:
            if ex is None:
                finish(job, run_icb_chain_on_gpu(
                    icb_ctx["producers"], job[7],
                    consumer_inputs=job[3],
                    preserve_producer_bufs=icb_ctx["preserve"],
                    validation=True, timeout_s=_rem_timeout(), isolate=True, outputs=False,
                ))
                return
            pending[ex.submit(run_icb_val_job, job)] = [job]
            collect(2 * workers)
            return
        if ex is None:
            finish(job, run_on_gpu(job[1], code=job[2], inputs=job[3], timeout_s=_rem_timeout(),
                                   validation=True, isolate=True, outputs=False))
            return
        val_queue.append(job)
        flush_val(force=False)
        collect(2 * workers)

    def _plain_outputs(d: Dispatch, code, exact: bool):
        if keep_outputs:
            return True, None
        if not exact:
            return False, None
        writable = _writable_indices(d, code)
        if writable is None:
            return True, None
        return writable, writable

    def _step_phase1(wstate: dict, wicb: dict, d: Dispatch, wprev: tuple | None,
                     *, skip_dup_exact: bool = False):
        """Execute phase-1 plain chaining for one dispatch `d` (direct or `icb_exec`)."""
        trace_ok = _chain_icb_state(wicb, d, wprev, before, events)
        ent = before.get(d.key())
        blits_since = ent[1] if ent is not None else None
        chain_to(wstate, d, wprev, before, events)
        d, used_chain = _resolve_indirect_from_chain(wstate, d)
        inputs, exact = chained_inputs(wstate, d)
        if inputs or used_chain:
            consumed_chain.add(d.key())

        def wforget(bs):
            for b in bs:
                bid = b if isinstance(b, str) else b.buffer_id
                if bid:
                    wstate.pop((d.pid, d.epoch, d.command_buffer, bid), None)

        if d.dispatch_kind == "icb_exec":
            iid = ((d.extra or {}).get("icb_exec") or {}).get("icb")
            chain = wicb.get((d.pid, d.epoch, iid)) if isinstance(iid, str) and iid else None
            replayable, icb_exact, target_kernels, preserve, why = assess_icb_chain(
                chain, d, inputs, exact,
                trace_ok=trace_ok, last_key_before=wprev, blits_since_prev=blits_since,
            )
            if not replayable:
                wforget([*d.buffers, *d.pointer_targets(), *(getattr(d, "resources", None) or ())])
                return (d, None, None, inputs, False, None, why, None, None)
            prod_specs = [(p.rd, p.code, p.inputs) for p in chain.producers]
            out_spec = True if keep_outputs else (True if (icb_exact and d.buffers) else False)
            plain = run_icb_chain_on_gpu(
                prod_specs, d, consumer_inputs=inputs, preserve_producer_bufs=preserve,
                validation=False, timeout_s=_rem_timeout(), isolate=plain_isolate, outputs=out_spec,
            )
            if plain.status == "ok" and icb_exact and d.buffers:
                _update_chained_after_plain(wstate, d, plain, None)
                wforget([*d.pointer_targets(), *(getattr(d, "resources", None) or ())])
            else:
                wforget([*d.buffers, *d.pointer_targets(), *(getattr(d, "resources", None) or ())])
            icb_ctx = {
                "producers": prod_specs,
                "producer_keys": [p.key for p in chain.producers],
                "target_kernels": target_kernels,
                "preserve": preserve,
            }
            icb_producer_keys[d.key()] = icb_ctx["producer_keys"]
            return (d, d, None, inputs, icb_exact, plain, None, out_spec, icb_ctx)

        prod_icbs = _producer_icb_ids(d)
        why = not_replayable(d)
        if why:
            wforget([*d.buffers, *d.pointer_targets(), *_tex_resources(d), *_tex_bids(d)])
            for iid in prod_icbs:
                st = wicb.setdefault((d.pid, d.epoch, iid), IcbChainState())
                st.exact = False
                st.gap_reasons.append(f"producer {d.kernel!r} not replayable: {why}")
            return (d, None, None, inputs, exact, None, why, None, None)

        if (skip_dup_exact and not prod_icbs and validate and dedupe and not exact and not keep_outputs
                and (only is None or d.key() in only) and launch_signature(d) in seen_exact):
            wforget([*d.buffers, *d.pointer_targets(), *_tex_resources(d), *_tex_bids(d)])
            return (d, None, None, inputs, False, None, "__duplicate_exact__", None, None)

        code = code_for(d) if code_for else None
        rd, sure = replay_view(d)
        out_spec, writable = _plain_outputs(d, code, exact)
        plain = run_on_gpu(rd, code=code, inputs=inputs, timeout_s=_rem_timeout(),
                           isolate=plain_isolate, outputs=out_spec)
        uses_atomics = _producer_uses_atomics(d, code)
        bound_bids = {b.buffer_id for b in d.buffers if b.buffer_id}
        if plain.status == "ok" and exact and not uses_atomics:
            _update_chained_after_plain(wstate, d, plain, writable)
            wforget([*d.pointer_targets(), *_tex_resources(d),
                     *(bid for bid in _tex_bids(d) if bid not in bound_bids)])
        else:
            wforget([*d.buffers, *d.pointer_targets(), *_tex_resources(d), *_tex_bids(d)])
        if prod_icbs:
            step = IcbProducerStep(
                dispatch=d, rd=rd, code=code, inputs=dict(inputs),
                inputs_exact=exact, plain_ok=(plain.status == "ok"),
                sure=sure, uses_atomics=uses_atomics,
                seq=d.seq, command_buffer=d.command_buffer, key=d.key(),
            )
            for iid in prod_icbs:
                st = wicb.setdefault((d.pid, d.epoch, iid), IcbChainState())
                st.producers.append(step)
        return (d, rd, code, inputs, exact, plain, None, out_spec, None)

    def run_wave_plain(wave: list, prev_key: tuple | None) -> list:
        """Run phase-1 plain chaining for one independent command-buffer wave."""
        wstate: dict = {}
        wicb: dict[tuple[int, int, str], IcbChainState] = {}
        wprev = prev_key
        out = []
        for d in wave:
            if deadline is not None and time.monotonic() >= deadline:
                break
            out.append(_step_phase1(wstate, wicb, d, wprev))
            wprev = d.key()
        return out

    waves = _cb_waves(ordered, events)
    p1_workers = min(workers, 4) if (workers > 1 and len(waves) > 1) else 1
    p1_ex = cf.ThreadPoolExecutor(p1_workers) if p1_workers > 1 else None
    p1_futs: dict[int, cf.Future] = {}

    def _finish_phase1_item(d, rd, code, inputs, exact, plain, why, out_spec, icb_ctx, drain_p1) -> None:
        nonlocal done_a
        done_a += 1
        if stage_cb is not None:
            stage_cb("stage A", done_a, total_a, "launches")
        if why == "__duplicate_exact__":
            put(GpuCheck(d, "duplicate-exact", False, inputs=inputs))
            return
        if why:
            put(GpuCheck(d, "not-replayable", exact, error=why))
            return
        use_dedupe = dedupe and icb_ctx is None
        sig = launch_signature(d) if use_dedupe else None
        if (validate and use_dedupe and not exact and not keep_outputs
                and (only is None or d.key() in only) and sig in seen_exact):
            put(GpuCheck(d, "duplicate-exact", False, inputs=inputs))
            return
        if not validate or (only is not None and d.key() not in only):
            put(GpuCheck(d, plain.status, exact, inputs=inputs,
                         outputs=dict(plain.buffers_out) if keep_outputs else {}))
            return
        if use_dedupe:
            if sig in seen_exact:
                if exact:
                    dup_exact_keys.append((sig, d.key()))
                    if d.command_buffer:
                        dup_exact_cb.append((sig, (d.pid, d.epoch, d.command_buffer), d.seq))
                put(GpuCheck(d, "duplicate" if exact else "duplicate-exact", exact, inputs=inputs))
                return
            if not exact and sig in seen_inexact:
                put(GpuCheck(d, "duplicate", False, inputs=inputs))
                return
            (seen_exact if exact else seen_inexact).add(sig)

        # 3) nondeterminism (race / uninitialised-read evidence)
        nondet = []
        nondet_incomplete = False
        nondet_reason = ""
        ll = None
        if icb_ctx is None and repeats > 1 and exact and plain.status == "ok":
            # the repeats run only where verdictcheck can confirm a race (no atomics); the
            # AIR is that of the code the replays run (including linked pipelines)
            ll = str(code) if code and str(code).endswith(".ll") else None if code else _ll_of(d)
            if _atomics(ll) is False:
                # Timing-sensitive: drain any concurrent phase-1 plain waves before repeats.
                drain_p1()
                patched = _patched_bytes(rd)
                patched_before = _patched_bytes_before(rd)
                checked_bufs = [b for b in d.buffers if b.index in plain.buffers_out]
                first = {b.index: _masked(plain.buffers_out.get(b.index), patched.get(b.index))
                         for b in checked_bufs}
                plain_before = getattr(plain, "buffers_before", None) or {}
                first_before = {
                    b.index: _masked(plain_before.get(b.index), patched_before.get(b.index))
                    for b in checked_bufs if b.index in plain_before
                }
                for rep_i in range(repeats - 1):
                    if _expired():
                        nondet_incomplete = True
                        nondet_reason = (
                            f"deadline expired after {rep_i} of {repeats - 1} nondeterminism repeat(s)"
                        )
                        break
                    again = run_on_gpu(rd, code=code, inputs=inputs, timeout_s=_rem_timeout(),
                                       isolate=plain_isolate,
                                       outputs=True if out_spec is None else out_spec)
                    if again.status != "ok":
                        nondet_incomplete = True
                        err_detail = f" ({again.error})" if getattr(again, "error", None) else ""
                        nondet_reason = (
                            f"nondeterminism repeat {rep_i + 1} of {repeats - 1} failed with "
                            f"status {again.status!r}{err_detail}"
                        )
                        break
                    again_before = getattr(again, "buffers_before", None) or {}
                    diff = [b.index for b in checked_bufs
                            if _masked(again.buffers_out.get(b.index), patched.get(b.index))
                            != first[b.index]
                            or (b.index in first_before and b.index in again_before
                                and _masked(again_before.get(b.index), patched_before.get(b.index))
                                != first_before[b.index])]
                    if diff:
                        fixed = bool(rd.pointer_fixups)
                        nondet.append(Finding(
                            kind="race", tier=SUSPECT, kernel=d.kernel,     # nondet_tier decides
                            message=(f"nondeterministic output in buffer(s) {diff} across "
                                     f"identical replays of a kernel without atomics"
                                     + ("; the replay rewrites GPU addresses stored in its "
                                        "inputs, which may differ between runs" if fixed else "")),
                            dispatch_origin=d.origin,
                            details=dict(source="gpu-nondeterminism", inputs_exact=exact,
                                         plain_ok=(plain.status == "ok"), buffers=diff,
                                         pointer_fixups=fixed)))
                        break
        if icb_ctx is None and exact and plain.status == "ok" and apple_origin(d) and not _expired():
            if code is not None:
                nondet += guard_findings(rd, inputs, _rem_timeout(), plain_isolate, code=code)
            else:
                nondet += guard_findings(rd, inputs, _rem_timeout(), plain_isolate)
        if icb_ctx is None and exact and plain.status == "ok" and (d.extra or {}).get("views") and not _expired():
            from airlean.gpu.noninterference import check_dispatch_noninterference
            if code is not None:
                nondet += check_dispatch_noninterference(
                    d, inputs, plain.buffers_out, inputs_exact=exact, timeout_s=_rem_timeout(), code=code)
            else:
                nondet += check_dispatch_noninterference(
                    d, inputs, plain.buffers_out, inputs_exact=exact, timeout_s=_rem_timeout())
        if _expired():
            if nondet_incomplete:
                put(GpuCheck(d, "timeout", exact, findings=list(nondet), error=nondet_reason,
                             inputs=inputs, nondet_incomplete=True, nondet_reason=nondet_reason))
            return
        slots.append(None)
        validate_later((len(slots) - 1, rd, code, inputs, exact, plain.status, nondet, d, ll, sig, icb_ctx,
                        nondet_incomplete, nondet_reason))

    drained = True
    try:
        if p1_ex is not None:
            prev_keys = [None, *(w[-1].key() for w in waves[:-1])]
            next_sub = 0
            window = 2 * p1_workers

            def submit_more() -> None:
                nonlocal next_sub
                while next_sub < len(waves) and len(p1_futs) < window:
                    if _expired():
                        break
                    p1_futs[next_sub] = p1_ex.submit(run_wave_plain, waves[next_sub], prev_keys[next_sub])
                    next_sub += 1

            def drain_p1() -> None:
                if p1_futs:
                    wait_t = max(0.0, deadline - time.monotonic()) if deadline is not None else None
                    cf.wait(list(p1_futs.values()), timeout=wait_t)

            submit_more()
            for wi in range(len(waves)):
                if wi not in p1_futs or _expired():
                    break
                fut = p1_futs.pop(wi)
                if deadline is not None:
                    rem_w = deadline - time.monotonic()
                    if rem_w <= 0:
                        break
                    try:
                        wave_out = fut.result(timeout=rem_w)
                    except cf.TimeoutError:
                        break
                else:
                    wave_out = fut.result()
                submit_more()
                for item in wave_out:
                    if _expired():
                        break
                    _finish_phase1_item(*item, drain_p1)
                if _expired():
                    break
        else:
            prev = None
            for d in ordered:
                if _expired():
                    break
                item = _step_phase1(state, icb_state, d, prev, skip_dup_exact=True)
                prev = d.key()
                _finish_phase1_item(*item, lambda: None)

        if _expired():
            val_queue.clear()
        else:
            flush_val(force=True)
        drained = collect(0)
    finally:
        wait_shutdown = drained and not _expired()
        if not wait_shutdown:
            for w in pool_workers:
                w.close()
        if p1_ex is not None:
            p1_ex.shutdown(wait=wait_shutdown, cancel_futures=True)
        if ex is not None:
            ex.shutdown(wait=wait_shutdown, cancel_futures=True)
        for w in pool_workers:
            w.close()
    results = [s for s in slots if s is not None]
    for dup_sig, dup_key in dup_exact_keys:
        if dup_sig in faulted_sigs:
            faulted_keys.add(dup_key)
    for dup_sig, cb_key, seq in dup_exact_cb:
        if dup_sig in faulted_sigs:
            prev_s = cb_fault_seq.get(cb_key)
            if prev_s is None or seq < prev_s:
                cb_fault_seq[cb_key] = seq
    if cb_fault_seq or faulted_keys:
        for chk in results:
            d = chk.dispatch
            fault_s = None
            if d.command_buffer and d.key() in consumed_chain:
                fs = cb_fault_seq.get((d.pid, d.epoch, d.command_buffer))
                if fs is not None and d.seq > fs:
                    fault_s = fs
            if fault_s is None and d.key() in icb_producer_keys:
                hit_prods = [pk[2] for pk in icb_producer_keys[d.key()] if pk in faulted_keys]
                if hit_prods:
                    fault_s = min(hit_prods)
            if fault_s is not None:
                chk.inputs_exact = False
                for f in chk.findings:
                    if f.tier == CONFIRMED:
                        f.tier = SUSPECT
                        f.details = dict(f.details or {}, inputs_exact=False,
                                         upstream_validation_fault=fault_s)
    return results


# --------------------------------------------------------------------------- neighbour fill
# GPU validation is silent for some out-of-bounds accesses (a kernel reading
# past a 4-byte buffer, for one), but the GPU still reads or writes the bytes past the
# buffer. The replay buffer is extended past the end of the MTLBuffer, the claimed bytes are set
# to a sentinel and every other new byte to 0, and the launch runs (no validation) with fill A,
# fill B, A, B. A read is observed when the outputs differ between A and B while the two runs of
# each fill agree; a write when the claimed bytes no longer hold the sentinel after a run.

FILL_A, FILL_B = 0xA5, 0x5A
FILL_MAX_PAD = 1 << 24          # extend a buffer by at most 16 MiB


def _fill_request(d: Dispatch, index: int, offset: int, nbytes: int, write: bool,
                  *, line: int | None = None, rule: str = "") -> dict | None:
    """verdictcheck's `fill` request (Verdict.fill) for binding `index` of d, without runs."""
    b = d.buffer(index)
    if b is None:
        return None
    return {"op": "fill", "kind": "oob-write" if write else "oob-read", "kernel": d.kernel,
            "line": line, "rule": rule,
            "write": write, "offset": offset, "nbytes": nbytes, "length": b.length,
            "binding_offset": b.offset, "alloc_length": b.alloc_length or 0, "exact": b.exact(),
            "sentinels": [FILL_A, FILL_B], "runs": []}


def _has_sibling_past_end(d: Dispatch, b, end: int) -> bool:
    """Whether any sibling binding or resource shares `b`'s MTLBuffer and extends past `b.offset + end`."""
    if b is None or not b.buffer_id:
        return False
    b_end = b.offset + end
    for o in (*d.buffers, *(getattr(d, "resources", None) or ())):
        if o is b or o.buffer_id != b.buffer_id:
            continue
        if max(o.offset + o.length, o.alloc_length or 0) > b_end:
            return True
    return False


def fill_applies(d: Dispatch, index: int, offset: int, nbytes: int) -> bool:
    """Whether the neighbour fill can check bytes [offset, offset + nbytes) after the start of
    binding `index` of d (verdictcheck, Verdict.fillApplies)."""
    rd = replay_view(d)[0]
    b = rd.buffer(index)
    if b is None or _has_sibling_past_end(rd, b, b.length):
        return False
    req = _fill_request(rd, index, offset, nbytes, False)
    return req is not None and verdict.decide("the neighbour fill", req)["applies"]


def neighbour_fill(d: Dispatch, index: int, offset: int, nbytes: int, write: bool,
                   timeout_s: float = 60, *, line: int | None = None, rule: str = "") -> dict | None:
    """Whether the GPU accessed bytes [offset, offset + nbytes) after the start of binding
    `index` of d, which lie past the end of its MTLBuffer: {"observed": bool, ...}, or None when
    the check does not apply (the bytes are not past the end, the binding's bytes are not all
    known, the extension would be too large) or a run failed. d must carry the exact inputs."""
    import dataclasses

    from airlean.gpu.runner import run_on_gpu
    d = replay_view(d)[0]
    req = _fill_request(d, index, offset, nbytes, write, line=line, rule=rule)
    b = d.buffer(index)
    end = b.length if b is not None else 0      # first byte past the MTLBuffer, from the binding start
    if req is None or _has_sibling_past_end(d, b, end) \
            or not verdict.decide("the neighbour fill", req)["applies"] \
            or offset + nbytes - end > FILL_MAX_PAD:
        return None

    def run(fill: int):
        ext = bytearray(offset + nbytes - end)
        ext[offset - end:] = bytes([fill]) * nbytes
        size = b.offset + offset + nbytes
        bufs = [dataclasses.replace(x, length=offset + nbytes, alloc_length=size, data=None,
                                    data_valid=False) if x is b else x for x in d.buffers]
        r = run_on_gpu(dataclasses.replace(d, buffers=bufs), inputs={index: bytes(b.data[:end]) + ext},
                       timeout_s=timeout_s, isolate=False)
        if r.status != "ok":
            return None
        own = r.buffers_out.pop(index)
        return own[:end], own[offset:offset + nbytes], r.buffers_out

    runs = [run(x) for x in (FILL_A, FILL_B, FILL_A, FILL_B)]
    if any(x is None for x in runs):
        return None
    import tempfile
    with tempfile.TemporaryDirectory(prefix="airlean-fill-") as tmp:
        for k, (own, claimed, others) in enumerate(runs):
            p = Path(tmp) / str(k)
            p.mkdir()
            (p / "claimed").write_bytes(claimed)
            (p / "own").write_bytes(own)
            outs = [[index, str(p / "own")]]
            for i in sorted(others):
                (p / f"b{i}").write_bytes(others[i])
                outs.append([i, str(p / f"b{i}")])
            req["runs"].append({"claimed": str(p / "claimed"), "outputs": sorted(outs)})
        ans = verdict.decide("the neighbour fill", req)
    if ans["observed"] is None:
        return None
    if write:
        return {"observed": ans["observed"], "access": "write", "sentinels": [FILL_A, FILL_B]}
    return {"observed": ans["observed"], "access": "read", "stable": ans["stable"], "differs": ans["differs"],
            "sentinels": [FILL_A, FILL_B]}


# --------------------------------------------------------------------------- sentinel guards
# Stage A is the only check of Apple code without --apple-air.
# Besides its validation replay, a launch of Apple code with exact inputs runs four more times
# without validation, each bound MTLBuffer followed by GUARD bytes of sentinel A, B, A, B (as the
# neighbour fill): a write past a buffer is observed when its guard no longer holds the
# sentinel, a read when the bound bytes differ between A and B while the two runs of each agree.
# It does not depend on what validation instruments (binary archives).

GUARD = 1 << 14             # sentinel bytes after each bound MTLBuffer
GUARD_MAX = 1 << 28         # no guarded replay of a launch that binds more bytes
GUARD_SOURCE = "sentinel-guard"


def guard_findings(d: Dispatch, inputs: dict, timeout_s: float = 60, isolate: bool = False,
                   *, code=None) -> list:
    """The SUSPECT oob-write (one per buffer) and oob-read findings of the guarded replays of
    launch d (above), each run in a worker process with `isolate`; inputs: its reconstructed
    inputs (check_dispatches), all exact. [] when
    nothing was observed or the replay does not apply: pointers stored in buffers (their
    targets get no guard), more than GUARD_MAX bytes bound, a run that failed."""
    import dataclasses
    import hashlib

    from airlean.gpu.runner import run_on_gpu
    if d.pointer_fixups or d.resources:
        return []
    end: dict = {}          # MTLBuffer (as the runner groups bindings) -> its length
    for b in d.buffers:
        k = b.buffer_id or b.index
        end[k] = max(end.get(k, 0), b.offset + b.length, b.alloc_length or 0)
    if sum(end.values()) > GUARD_MAX:
        return []
    vis, bufs = {}, []      # binding that carries its buffer's guard -> bytes before the guard
    for b in d.buffers:
        k = b.buffer_id or b.index
        if k in end:
            vis[b.index] = n = end.pop(k) - b.offset
            b = dataclasses.replace(b, length=n + GUARD, alloc_length=b.offset + n + GUARD)
        bufs.append(b)
    d2 = dataclasses.replace(d, buffers=bufs)
    base = {i: bytes((inputs.get(i) or d.buffer(i).data or b"")[:n]) for i, n in vis.items()}
    if any(len(base[i]) < n for i, n in vis.items()):
        return []

    def run(fill: int):
        pad = bytes([fill]) * GUARD
        r = run_on_gpu(d2, code=code, inputs={**inputs, **{i: x + pad for i, x in base.items()}},
                       timeout_s=timeout_s, isolate=isolate)
        if r.status != "ok":
            return None
        h, hit = hashlib.sha256(), {}
        for i, out in sorted(r.buffers_out.items()):
            n = vis.get(i, len(out))
            h.update(out[:n])
            g = out[n:]
            if g != pad[:len(g)]:
                hit[i] = (len(g) - len(g.lstrip(pad[:1])), len(g) - g.count(fill))
        return h.digest(), hit

    runs = [run(x) for x in (FILL_A, FILL_B, FILL_A, FILL_B)]
    if any(x is None for x in runs):
        return []
    det = dict(source=GUARD_SOURCE, inputs_exact=True, guard=GUARD, sentinels=[FILL_A, FILL_B])
    out = []
    for i in sorted({i for _, hit in runs for i in hit}):
        first = min(hit[i][0] for _, hit in runs if i in hit)
        n = max(hit[i][1] for _, hit in runs if i in hit)
        out.append(Finding(
            kind="oob-write", tier=SUSPECT, kernel=d.kernel, dispatch_origin=d.origin,
            message=(f"sentinel guard: the launch wrote past the end of buffer({i}): {n} of the "
                     f"{GUARD} guard bytes after it changed, the first at byte {first} past its end"),
            address=f"buffer({i}) offset {vis[i] + first}; bound: {vis[i]}B",
            details=dict(det, binding=i, offset=vis[i] + first, changed=n)))
    (a1, _), (b1, _), (a2, _), (b2, _) = runs
    if a1 == a2 and b1 == b2 and a1 != b1:
        out.append(Finding(
            kind="oob-read", tier=SUSPECT, kernel=d.kernel, dispatch_origin=d.origin,
            message=("sentinel guard: the launch read past the end of a bound buffer: its "
                     "outputs differ between two sentinels after the buffers, each run twice "
                     "with the same outputs"),
            details=dict(det)))
    return out


def with_reconstructed_inputs(d: Dispatch, chk: GpuCheck) -> Dispatch:
    """A copy of `d` whose buffers carry the inputs the chained GPU replay reconstructed, so the
    interpreter runs on the real data instead of generated (tainted) data. The bindings hold
    the inputs as SharedBytes: reading them gives bytes, holding them copies nothing."""
    import copy

    from airlean.dispatch import LazyBytes, SharedBytes
    resolved_indirect = (d.dispatch_kind == "indirect"
                         and chk.dispatch.dispatch_kind in ("threads", "threadgroups"))
    if not resolved_indirect and (not chk.inputs_exact or not chk.inputs):
        return d
    d2 = copy.copy(d)
    if resolved_indirect:
        d2.dispatch_kind = chk.dispatch.dispatch_kind
        d2.grid = chk.dispatch.grid
        d2.threads_per_threadgroup = chk.dispatch.threads_per_threadgroup
        d2.origin = chk.dispatch.origin
    if not chk.inputs_exact or not chk.inputs:
        return d2
    bufs = []
    for b in d.buffers:
        b2 = copy.copy(b)
        if b.index in chk.inputs and not b.exact():
            v = chk.inputs[b.index]
            b2.data = v if isinstance(v, LazyBytes) else SharedBytes(memoryview(v))
            b2.data_valid = True
        if ("before", b.index) in chk.inputs and b.offset > 0:
            vb = chk.inputs[("before", b.index)]
            b2.data_before = vb if isinstance(vb, LazyBytes) else SharedBytes(memoryview(vb))
        bufs.append(b2)
    d2.buffers = bufs
    res = []
    for r in d.resources:
        # buffers reached through stored pointers: reconstructed by buffer_id
        r2 = copy.copy(r)
        if r.buffer_id and r.buffer_id in chk.inputs and not r.exact():
            v = chk.inputs[r.buffer_id]
            r2.data = v if isinstance(v, LazyBytes) else SharedBytes(memoryview(v))
            r2.data_valid = True
        res.append(r2)
    d2.resources = res
    return d2


# --------------------------------------------------------------------------- warm workers
# Validation replays need MTL_SHADER_VALIDATION in the environment before Metal initialises,
# so they cannot run in the analysing process. Starting a fresh interpreter + Metal device per
# replay costs ~0.5 s; a warm worker keeps one process (validation on) and runs many replays.
# The validation layer writes its reports to fd 2 *asynchronously*, after the command buffer
# has completed (observed: a report could show up during the next job), so the worker
# captures its own fd 2 through a pipe and, after each job, commits an empty command buffer and
# waits until fd 2 has been quiet for QUIET seconds before it returns the job's text. The drain
# is a heuristic: a report that comes later still lands in the next job. One naming another
# kernel is SUSPECT (`about`); one that could be about an earlier replay in the same process
# (it names this kernel, which ran there before, or no function) is decided by a replay in a
# fresh process, and kept as SUSPECT (GpuResult.late) when that replay reports nothing. A worker
# that crashes (debug-layer assertion), hangs or times out is discarded and replaced. Results
# are compared with fresh-process runs in tests/recorder/test_gpucheck_parallel.py.

QUIET = 0.25
MAX_DRAIN = 3.0
VAL_BATCH = 8



class ValidationWorker:
    def __init__(self, validation: bool = True):
        self.p = None
        self.ran: set = set()   # kernels replayed in the current process
        # False: start the worker without the validation layer (the canary test of
        # airlean.gpu.canary, AIRLEAN_CANARY_BREAK=validation)
        self.validation = validation

    def _start(self):
        import subprocess
        import sys

        from airlean.gpu.runner import REPO, VALIDATION_ENV, worker_env
        env = worker_env()
        for k in VALIDATION_ENV:
            env.pop(k, None)
        if self.validation:
            env.update(VALIDATION_ENV)
        self.ran = set()
        self.p = subprocess.Popen([sys.executable, "-m", "airlean.gpu.check", "--val-worker"],
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  stderr=subprocess.DEVNULL, env=env, cwd=str(REPO), text=True,
                                  bufsize=1)

    def close(self):
        p = self.p
        self.p = None
        if p is not None:
            try:
                p.kill()
            except OSError:
                pass
            try:
                p.wait(timeout=5)
            except (OSError, subprocess.TimeoutExpired):
                pass
            for pipe in (p.stdin, p.stdout):
                if pipe is not None:
                    try:
                        pipe.close()
                    except OSError:
                        pass

    def run(self, d: Dispatch, code=None, inputs=None, timeout_s: float = 120):
        import json
        import select
        import tempfile
        import time

        from airlean.gpu.runner import (
            GPU_TMP,
            GpuResult,
            _add_stderr,
            _norm_input_key,
            _request,
            resolve_code,
            run_on_gpu,
        )
        try:
            kind, payload = resolve_code(d, code)
        except Exception as e:  # noqa: BLE001
            return GpuResult(status="error", error=f"code: {e}")
        inputs = {
            _norm_input_key(k): (v if isinstance(v, LazyBytes) else memoryview(v))
            for k, v in (inputs or {}).items()
        }
        GPU_TMP.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=GPU_TMP) as td:
            req, resp = Path(td) / "req.json", Path(td) / "resp.json"
            # outputs: unused by every caller, and as large as the bindings
            with open(req, "w") as fh:
                json.dump(_request(d, kind, payload, inputs, timeout_s, True, False, blob_dir=Path(td)), fh)

            def fresh():
                # in a fresh process, so that the captured stderr and status match run_on_gpu
                return run_on_gpu(d, code=code, inputs=inputs, timeout_s=timeout_s,
                                  validation=True, isolate=True, outputs=False)
            for _attempt in (0, 1):
                if self.p is None or self.p.poll() is not None:
                    self._start()
                try:
                    self.p.stdin.write(json.dumps([str(req), str(resp)]) + "\n")
                    self.p.stdin.flush()
                    break
                except (BrokenPipeError, OSError):
                    self.close()
            else:
                return fresh()          # no worker took the job
            earlier = set(self.ran)
            self.ran.update(_dispatch_function_names(d))
            ok = False
            deadline = time.monotonic() + timeout_s + 15 + MAX_DRAIN
            while time.monotonic() < deadline:
                r_, _, _ = select.select([self.p.stdout], [], [], max(0.0, deadline - time.monotonic()))
                if not r_:
                    continue
                line = self.p.stdout.readline()
                ok = line.strip() == "done"
                break
            if not ok or not resp.exists():
                timed_out = time.monotonic() >= deadline
                self.close()            # crashed, hung, or killed itself after a timeout
                if not resp.exists():
                    if timed_out:
                        return GpuResult(status="timeout", error=f"worker killed after {timeout_s + 15}s")
                    return fresh()      # crashed (e.g. a debug layer assertion): once more
            try:
                raw = json.loads(resp.read_text())
            except (OSError, ValueError):
                raw = None
            if not isinstance(raw, dict):
                self.close()
                return fresh()
            text = raw.pop("_stderr", "")
            r = GpuResult.from_dict(raw)
            if r.status == "timeout":
                self.close()            # the GPU work may still be running
            _add_stderr(r, text)
            if r.status == "validation" and earlier and any(
                    about(v, d) and (v["function"] is None or v["function"] in earlier)
                    for v in _parse_validation(r.validation_messages)):
                # possibly a late report of an earlier replay in this process
                f = fresh()
                if f.status == "validation":
                    return f
                r.late = True
            return r

    def run_batch(self, jobs: list) -> list:
        """Run a batch of `(d, code, inputs, timeout_s)` validation jobs in one warm worker with
        a single QUIET drain at the end of the batch (paying QUIET once per clean batch instead
        of once per clean launch). Any late or cross-attributed validation report is re-verified
        in a fresh process so attribution stays exact."""
        if len(jobs) <= 1:
            return [self.run(*jobs[0])] if jobs else []
        import json
        import select
        import tempfile
        import time

        from airlean.gpu.runner import (
            GPU_TMP,
            GpuResult,
            _add_stderr,
            _norm_input_key,
            _request,
            resolve_code,
            run_on_gpu,
        )

        results: list = [None] * len(jobs)
        prepared: list = []     # (orig_idx, d, code, norm_inputs, timeout_s, req_path, resp_path)
        GPU_TMP.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=GPU_TMP) as td:
            td_path = Path(td)
            for idx, (d, code, inputs, timeout_s) in enumerate(jobs):
                try:
                    kind, payload = resolve_code(d, code)
                except Exception as e:  # noqa: BLE001
                    results[idx] = GpuResult(status="error", error=f"code: {e}")
                    continue
                norm_in = {
                    _norm_input_key(k): (v if isinstance(v, LazyBytes) else memoryview(v))
                    for k, v in (inputs or {}).items()
                }
                sub = td_path / f"j{idx}"
                sub.mkdir(parents=True, exist_ok=True)
                req_p, resp_p = sub / "req.json", sub / "resp.json"
                with open(req_p, "w") as fh:
                    json.dump(_request(d, kind, payload, norm_in, timeout_s, True, False, blob_dir=sub), fh)
                prepared.append((idx, d, code, norm_in, timeout_s, req_p, resp_p))

            if not prepared:
                return results

            def fresh_of(d, code, norm_in, timeout_s):
                return run_on_gpu(d, code=code, inputs=norm_in, timeout_s=timeout_s,
                                  validation=True, isolate=True, outputs=False)

            earlier_before = set(self.ran)
            payload_line = json.dumps({"batch": [[str(p[5]), str(p[6])] for p in prepared]}) + "\n"
            for _attempt in (0, 1):
                if self.p is None or self.p.poll() is not None:
                    self._start()
                    earlier_before = set(self.ran)
                try:
                    self.p.stdin.write(payload_line)
                    self.p.stdin.flush()
                    break
                except (BrokenPipeError, OSError):
                    self.close()
            else:
                for idx, d, code, norm_in, timeout_s, _rp, _sp in prepared:
                    results[idx] = fresh_of(d, code, norm_in, timeout_s)
                return results

            for _idx, d, *_ in prepared:
                self.ran.update(_dispatch_function_names(d))

            total_timeout = sum(p[4] for p in prepared) + 15 + MAX_DRAIN * len(prepared)
            deadline = time.monotonic() + total_timeout
            done_msg = None
            while time.monotonic() < deadline:
                r_, _, _ = select.select([self.p.stdout], [], [], max(0.0, deadline - time.monotonic()))
                if not r_:
                    continue
                line = self.p.stdout.readline()
                if line.strip():
                    try:
                        done_msg = json.loads(line)
                    except ValueError:
                        done_msg = {"done": line.strip() == "done", "tail_stderr": ""}
                break

            if not (isinstance(done_msg, dict) and done_msg.get("done")):
                timed_out = time.monotonic() >= deadline
                self.close()
                for idx, d, code, norm_in, timeout_s, _rp, resp_p in prepared:
                    raw = None
                    if resp_p.exists():
                        try:
                            raw = json.loads(resp_p.read_text())
                        except (OSError, ValueError):
                            raw = None
                    if isinstance(raw, dict):
                        raw.pop("_stderr", "")
                        r = GpuResult.from_dict(raw)
                        if r.status == "timeout":
                            results[idx] = r
                            continue
                    if timed_out and not resp_p.exists():
                        results[idx] = GpuResult(status="timeout", error=f"worker killed after {total_timeout:.0f}s")
                    else:
                        results[idx] = fresh_of(d, code, norm_in, timeout_s)
                return results

            tail_stderr = done_msg.get("tail_stderr", "")
            batch_res: list = []
            any_stderr = bool(tail_stderr)
            all_extra_msgs: list = list(_add_stderr(GpuResult(), tail_stderr).validation_messages)
            for idx, d, code, norm_in, timeout_s, _rp, resp_p in prepared:
                if not resp_p.exists():
                    batch_res.append((idx, d, code, norm_in, timeout_s, fresh_of(d, code, norm_in, timeout_s), False))
                    continue
                try:
                    raw = json.loads(resp_p.read_text())
                except (OSError, ValueError):
                    raw = None
                if not isinstance(raw, dict):
                    batch_res.append((idx, d, code, norm_in, timeout_s, fresh_of(d, code, norm_in, timeout_s), False))
                    continue
                text = raw.pop("_stderr", "")
                if text:
                    any_stderr = True
                r = GpuResult.from_dict(raw)
                _add_stderr(r, text)
                if r.validation_messages:
                    any_stderr = True
                    all_extra_msgs.extend(r.validation_messages)
                batch_res.append((idx, d, code, norm_in, timeout_s, r, True))

            if not any_stderr:
                for idx, _d, _c, _in, _tl, r, _from_w in batch_res:
                    results[idx] = r
                return results

            # At least one validation message appeared in this batch or its tail drain: re-verify
            # every potentially matching launch in a fresh process for exact attribution.
            parsed_all = _parse_validation(all_extra_msgs)
            tail_msgs = _add_stderr(GpuResult(), tail_stderr).validation_messages
            unclassified_batch = (
                _has_unclassified_validation(all_extra_msgs)
                or (bool(tail_stderr.strip()) and not _parse_validation(tail_msgs))
            )
            seen_kernels = set(earlier_before)
            for idx, d, code, norm_in, timeout_s, r, from_w in batch_res:
                if not from_w:
                    results[idx] = r
                    seen_kernels.update(_dispatch_function_names(d))
                    continue
                own_parsed = _parse_validation(r.validation_messages)
                # Re-verify if:
                # 1. this launch has reports that could be late/cross-attributed, OR
                # 2. another report in this batch / tail_stderr matches this launch's kernel (or None), OR
                # 3. this batch or tail_stderr had unclassified validation messages / stderr.
                needs_fresh = (
                    unclassified_batch
                    or (r.status == "validation" and bool(seen_kernels) and any(
                        about(v, d) and (v["function"] is None or v["function"] in seen_kernels)
                        for v in own_parsed
                    ))
                    or any(not about(v, d) for v in own_parsed)
                    or (r.status != "validation" and any(about(v, d) for v in parsed_all))
                )
                if needs_fresh:
                    f = fresh_of(d, code, norm_in, timeout_s)
                    if f.status == "validation" or r.status != "validation":
                        results[idx] = f
                    else:
                        r.late = True
                        results[idx] = r
                else:
                    results[idx] = r
                seen_kernels.update(_dispatch_function_names(d))
            return results


_ORIG_VALIDATION_RUN = ValidationWorker.run


def _val_worker_main() -> int:
    import json
    import os
    import sys
    import threading
    import time

    from airlean.gpu.runner import _execute_request, _flush_validation_queues, _metal
    # capture our own fd 2 (where the validation layer writes)
    rfd, wfd = os.pipe()
    os.dup2(wfd, 2)
    if wfd != 2:
        os.close(wfd)
    cap = {"buf": [], "t": time.monotonic()}
    lock = threading.Lock()

    def reader():
        while True:
            b = os.read(rfd, 65536)
            if not b:
                return
            with lock:
                cap["buf"].append(b)
                cap["t"] = time.monotonic()
    threading.Thread(target=reader, daemon=True).start()

    def _flush_cb():
        try:                       # let the layer flush: one more (empty) command buffer
            _flush_validation_queues(_metal())
        except Exception:  # noqa: BLE001
            pass

    def _drain_quiet() -> str:
        t_end = time.monotonic()
        while True:
            time.sleep(0.02)
            now = time.monotonic()
            with lock:
                quiet = now - max(cap["t"], t_end)
            if quiet >= QUIET or now - t_end > MAX_DRAIN:
                break
        with lock:
            text = b"".join(cap["buf"]).decode(errors="replace")
            cap["buf"] = []
        return text

    out = sys.stdout
    for line in sys.stdin:
        if not line.strip():
            continue
        msg = json.loads(line)
        if isinstance(msg, dict) and "batch" in msg:
            batch = msg["batch"]
            drained_last = False
            for j_idx, (req_path, resp_path) in enumerate(batch):
                r = _execute_request(json.loads(Path(req_path).read_text()), blob_dir=Path(req_path).parent)
                if r.status == "timeout":
                    Path(resp_path).write_text(json.dumps(r.to_dict()))
                    os._exit(3)
                _flush_cb()
                with lock:
                    has_err = bool(cap["buf"])
                if has_err or r.validation_messages:
                    text = _drain_quiet()
                    drained_last = (j_idx == len(batch) - 1)
                else:
                    text = ""
                    drained_last = False
                dd = r.to_dict()
                dd["_stderr"] = text
                Path(resp_path).write_text(json.dumps(dd))
            tail_text = "" if drained_last else _drain_quiet()
            out.write(json.dumps({"done": True, "tail_stderr": tail_text}) + "\n")
            out.flush()
            continue
        req_path, resp_path = msg
        r = _execute_request(json.loads(Path(req_path).read_text()), blob_dir=Path(req_path).parent)
        if r.status == "timeout":
            Path(resp_path).write_text(json.dumps(r.to_dict()))
            os._exit(3)
        _flush_cb()
        text = _drain_quiet()
        dd = r.to_dict()
        dd["_stderr"] = text
        Path(resp_path).write_text(json.dumps(dd))
        out.write("done\n")
        out.flush()
    return 0


if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1 and _sys.argv[1] == "--val-worker":
        _sys.exit(_val_worker_main())
