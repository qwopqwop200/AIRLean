"""Property tests of the readers of untrusted input: Dispatch.from_json, the
recording reader (recording.read_dispatches), the event parser (hazard.load_traces) and the AIR
parser (air.parse.parse_module). On any input each returns or raises its documented error, never
another exception. Inputs are random, and mutations of valid lines or of a small real kernel."""
from __future__ import annotations

import gzip
import json
import string
import tempfile
from pathlib import Path

import pytest
from air_ref.ast import Unsupported
from air_ref.parse import parse_module
from hypothesis import HealthCheck, example, given, settings
from hypothesis import strategies as st

from airlean.dispatch import Dispatch
from airlean.errors import ToolError
from airlean.hazard import load_traces
from airlean.record.reader import meta_images, read_dispatches

FIX = Path(__file__).parents[1] / "fixtures"
DISPATCH = json.loads((FIX / "hazard/mlx_two_streams.jsonl").read_text().splitlines()[0])
EVENTS = [json.loads(x) for x in
          (FIX / "hazard/mlx_two_streams.jsonl.events.jsonl").read_text().splitlines()[:40]]
PID = DISPATCH["pid"]
META = [{"phase": "start", "pid": PID, "epoch": 0, "format": "airlean-recording", "format_version": "1.1",
         "dispatches": 0},
        {"phase": "extent", "pid": PID, "epoch": 0, "buffer": DISPATCH["buffers"][0]["buffer_id"],
         "seq_lo": 0, "seq_hi": 5, "nbytes": 64},
        {"phase": "note", "pid": PID, "epoch": 0, "what": "write-failed", "file": "events", "n": 3},
        {"phase": "exit", "pid": PID, "epoch": 0, "dispatches": 3}]
AIR = gzip.decompress((FIX / "regress/mlx4807_sort_partition.buggy.ll.gz").read_bytes()).decode()
AIR_LINES = AIR.splitlines()

FAST = settings(max_examples=150, deadline=None, database=None,
                suppress_health_check=[HealthCheck.too_slow])

json_values = st.recursive(
    st.none() | st.booleans() | st.integers(-(1 << 70), 1 << 70) | st.floats(allow_nan=False)
    | st.text(max_size=12),
    lambda inner: st.lists(inner, max_size=4) | st.dictionaries(st.text(max_size=8), inner, max_size=4),
    max_leaves=12)


def mutate_json(draw, obj, n: int):
    """`obj` with n random edits: a key or list element deleted, or a value replaced by a random
    JSON value, at a random depth."""
    for _ in range(n):
        obj = _edit(draw, obj)
    return obj


def _edit(draw, x):
    if isinstance(x, dict) and x:
        k = draw(st.sampled_from(sorted(x)))
        op = draw(st.sampled_from(("del", "set", "down")))
        if op == "del":
            return {a: b for a, b in x.items() if a != k}
        return {**x, k: draw(json_values) if op == "set" else _edit(draw, x[k])}
    if isinstance(x, list) and x:
        i = draw(st.integers(0, len(x) - 1))
        op = draw(st.sampled_from(("del", "set", "down")))
        if op == "del":
            return x[:i] + x[i + 1:]
        return x[:i] + [draw(json_values) if op == "set" else _edit(draw, x[i])] + x[i + 1:]
    return draw(json_values)


def mutate_text(draw, text: str) -> str:
    """A character-level edit: cut, delete, insert or replace at a random position."""
    i = draw(st.integers(0, len(text)))
    op = draw(st.sampled_from(("cut", "del", "ins", "rep")))
    c = draw(st.text(alphabet=string.printable, min_size=1, max_size=3))
    return {"cut": text[:i], "del": text[:i] + text[i + 1:], "ins": text[:i] + c + text[i:],
            "rep": text[:i] + c + text[i + len(c):]}[op]


@st.composite
def dispatch_objects(draw):
    if draw(st.integers(0, 3)) == 0:
        return draw(json_values)
    return mutate_json(draw, DISPATCH, draw(st.integers(1, 4)))


@st.composite
def event_lists(draw):
    evs = [mutate_json(draw, e, 1) if draw(st.integers(0, 7)) == 0 else e for e in EVENTS]
    if draw(st.booleans()):
        evs.append(draw(st.dictionaries(st.sampled_from(("ev", "n", "pid", "epoch", "cb", "enc", "uid",
                                                         "fence", "bufs", "dst", "src", "resources",
                                                         "scope", "status", "seq")),
                                        json_values, max_size=6)))
    return evs


def file_text(lines: list) -> str:
    return "".join(json.dumps(x) + "\n" for x in lines)


@st.composite
def file_lines(draw, lines: list):
    """Text of a JSONL file of `lines`, one of them possibly replaced by a mutation of its text, a
    JSON mutation or a random JSON value."""
    out = [json.dumps(x) for x in lines]
    i, op = draw(st.integers(0, len(out) - 1)), draw(st.sampled_from(("none", "text", "json", "random")))
    if op == "text":
        out[i] = mutate_text(draw, out[i])
    elif op == "json":
        out[i] = json.dumps(mutate_json(draw, lines[i], draw(st.integers(1, 3))))
    elif op == "random":
        out[i] = json.dumps(draw(json_values))
    return "\n".join(out) + draw(st.sampled_from(("\n", "", "\n\n")))


@st.composite
def air_texts(draw):
    if draw(st.integers(0, 4)) == 0:
        return draw(st.text(alphabet=string.printable, max_size=200))
    lines = list(AIR_LINES)
    for _ in range(draw(st.integers(1, 4))):
        i = draw(st.integers(0, len(lines) - 1))
        op = draw(st.sampled_from(("del", "dup", "swap", "text", "tok")))
        if op == "del":
            del lines[i]
        elif op == "dup":
            lines.insert(i, lines[i])
        elif op == "swap":
            j = draw(st.integers(0, len(lines) - 1))
            lines[i], lines[j] = lines[j], lines[i]
        elif op == "text":
            lines[i] = mutate_text(draw, lines[i])
        else:   # a token of the line replaced by a token of another line
            a, b = lines[i].split(" "), draw(st.sampled_from(AIR_LINES)).split(" ")
            a[draw(st.integers(0, len(a) - 1))] = draw(st.sampled_from(b))
            lines[i] = " ".join(a)
    return "\n".join(lines) + "\n"


# --------------------------------------------------------------------------- properties

@FAST
@given(dispatch_objects())
def test_dispatch_from_json(obj):
    try:
        Dispatch.from_json(obj if isinstance(obj, dict) else json.dumps(obj))
    except (KeyError, TypeError, ValueError):   # what read_dispatches turns into ToolError
        pass


@FAST
@given(st.data())
def test_read_dispatches(data):
    lines = [DISPATCH, {**DISPATCH, "seq": 1}, {**DISPATCH, "seq": 2, "fmt": 1}]
    mutate_meta = data.draw(st.booleans())
    with tempfile.TemporaryDirectory() as tmp:
        rec = Path(tmp) / "r.jsonl"
        rec.write_text(data.draw(file_lines(lines)) if not mutate_meta else file_text(lines),
                       encoding="utf-8", errors="surrogateescape")
        Path(f"{rec}.meta.jsonl").write_text(data.draw(file_lines(META)) if mutate_meta else file_text(META),
                                             encoding="utf-8", errors="surrogateescape")
        for read in (read_dispatches, meta_images):
            try:
                read(rec, notes=[])
            except ToolError:
                pass


def test_read_dispatches_source_not_a_string(tmp_path):
    """Found by test_read_dispatches: a list as `source` crashed the source interning."""
    rec = tmp_path / "r.jsonl"
    rec.write_text(file_text([{**DISPATCH, "source": [None]}]), encoding="utf-8")
    Path(f"{rec}.meta.jsonl").write_text(file_text(META), encoding="utf-8")
    with pytest.raises(ToolError, match="source is not a string"):
        read_dispatches(rec, notes=[])


@pytest.mark.parametrize("bad", [{"compile_options": [None]}, {"compile_options": {"libraries": 1}},
                                 {"preloaded_libraries": {"a": 1}},
                                 {"preloaded_libraries": [{"compile_options": True}]}])
def test_read_dispatches_dynamic_libraries_malformed(tmp_path, bad):
    """Found by test_read_dispatches: a list as `compile_options` crashed the dynamic library
    walk (format 2.1) with an AttributeError instead of a ToolError."""
    rec = tmp_path / "r.jsonl"
    rec.write_text(file_text([{**DISPATCH, **bad}]), encoding="utf-8")
    Path(f"{rec}.meta.jsonl").write_text(file_text(META), encoding="utf-8")
    with pytest.raises(ToolError, match="not a dispatch"):
        read_dispatches(rec, notes=[])


@FAST
@given(st.binary(max_size=300))
def test_read_dispatches_bytes(raw):
    with tempfile.TemporaryDirectory() as tmp:
        rec = Path(tmp) / "r.jsonl"
        rec.write_bytes(raw)
        try:
            read_dispatches(rec, notes=[])
        except ToolError:
            pass


@FAST
@given(st.data())
def test_load_traces(data):
    evs = data.draw(event_lists())
    text = data.draw(file_lines(evs))
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "r.jsonl.events.jsonl"
        p.write_text(text, encoding="utf-8", errors="surrogateescape")
        try:
            load_traces(p, notes=[])
        except ToolError:
            pass


# found by the property: a kernel argument's integer operand replaced by a metadata reference
# or a float (AttributeError in parse._kernel_arg)
_BAD_MD = [AIR.replace('!"air.location_index", i32 0,', f'!"air.location_index", {v},', 1)
           for v in ("!5", "float 0.5")]


@FAST
@given(air_texts())
@example(_BAD_MD[0])
@example(_BAD_MD[1])
def test_air_parse(text):
    try:
        parse_module(text, "t.ll")
    except Unsupported:
        pass


def test_seeds_are_valid(tmp_path):
    """The unmutated inputs parse, so the properties exercise more than the first error path."""
    assert Dispatch.from_json(DISPATCH).kernel
    p = tmp_path / "e.events.jsonl"
    p.write_text("".join(json.dumps(e) + "\n" for e in EVENTS))
    assert load_traces(p)
    assert parse_module(AIR, "t.ll").kernels


# --------------------------------------------------------------------------- crashes found

B0 = DISPATCH["buffers"][0]


@pytest.mark.parametrize("obj", [None, [], {**DISPATCH, "function_constants": [{}]}, {**DISPATCH, "origin": 1.5},
                                 {**DISPATCH, "seq": {}}, {**DISPATCH, "buffers": [{**B0, "buffer_id": {}}]},
                                 {**DISPATCH, "buffers": [{**B0, "alloc_length": "1"}]}])
def test_dispatch_from_json_crashes(obj):
    with pytest.raises(TypeError):
        Dispatch.from_json(json.dumps(obj))


@pytest.mark.parametrize("meta", [{"phase": "start", "pid": [1]},
                                  {"phase": "extent", "buffer": "b", "seq_lo": float("inf"), "seq_hi": 1,
                                   "nbytes": 1}])
def test_meta_crashes(tmp_path, meta):
    rec = tmp_path / "r.jsonl"
    rec.write_text(file_text([DISPATCH]))
    Path(f"{rec}.meta.jsonl").write_text(file_text([meta]))
    with pytest.raises(ToolError, match="corrupt recording"):
        read_dispatches(rec, notes=[])


@pytest.mark.parametrize("ev", [{"ev": "cb", "n": 0}, {"ev": "cb", "cb": [1], "n": 0}, {"ev": "enc", "n": [0]},
                                {"ev": "dispatch", "n": 0, "bufs": [[1, 2, 3]]}])
def test_load_traces_crashes(tmp_path, ev):
    p = tmp_path / "r.jsonl.events.jsonl"
    p.write_text(file_text([{"ev": "cb", "cb": 1, "n": 1}, ev]))
    with pytest.raises(ToolError, match="corrupt recording"):
        load_traces(p, notes=[])


@pytest.mark.parametrize("text", ["target triple = x\n", "define i0 @f() {\n  ret void\n}\n",
                                  "define void @f() {\n  br label x\n}\n", "define void @f() {\n  br label %\n}\n",
                                  "define void @f(i32 addrspace(x)* %0) {\n  ret void\n}\n",
                                  "define void @f() {\n  %1 = add i32 s0x, 1\n  ret void\n}\n",
                                  "define void @f() {\n  %1 = add i32 u0xZZ, 1\n  ret void\n}\n"])
def test_air_parse_crashes(text):
    with pytest.raises(Unsupported):
        parse_module(text, "t.ll")
