"""What Lean reads from a recording for the inter-dispatch verdicts and the coverage block
(lean/AIRLean/Rec/Trace.lean, Launches.lean).

`hazardcheck` reads the trace of a process image from the recording's events file itself; Python
sends only the rows that come from the AIR. `recread trace` prints what Lean reads; it must equal
the rows airlean/hazard/trace.py (`load_traces`) and airlean/hazard/lean.py (`lean_trace`) give,
on every events file under tests/fixtures and out/, on random traces and on one case per reader
rule. A recording one reader refuses the other must refuse. Where an id repeats (an exec recorded
before format 1.1), Lean lists it once per line that creates it and Python once.

`coveragecheck` reads each launch's grid and `skipped` from the recording: `recread launches`
must equal `_tg_total` below (Python's count before Lean's) and the line's `skipped` of every
launch `load_jsonl` reads, on the recordings the tests ship and those under out/.

`apicheck` reads the Metal API table and the residency rows, and `hazardcheck` the recorded parts
of its questions (lean/AIRLean/Rec/Api.lean, Observe.lean): `recread obs`, `recread before` and
`apicheck`'s residency answers must equal Python's reads; a row the recording contradicts is
decided from the recording or left undecided. Set AIRLEAN_OUT to compare on another out/ (read
only).
"""
from __future__ import annotations

import base64
import json
import random
import struct
import subprocess
from collections import Counter
from pathlib import Path

import pytest
from bindings_ref import trace_rows
from conftest import lean_bin
from test_hazard import TraceBuilder, _concurrent
from test_lean import _random_events
from test_lean_rec import FIX, START, VERSIONS, _unzip, corpus
from test_lean_rec import same_as_python as same_dump
from test_recording import ICB_RANGES, icb_rec

from airlean import hazard
from airlean.dispatch import BufferBinding, Dispatch, load_jsonl
from airlean.engine.pipeline import apple_origin, launch_signature
from airlean.errors import ToolError
from airlean.hazard import apicheck, lean
from airlean.hazard.access import _input_bytes
from airlean.hazard.gpu_error import check_gpu_errors
from airlean.hazard.launch import launch_row
from airlean.hazard.trace import INDIRECT_READ_KINDS, events_path, load_traces
from airlean.lean import covcheck
from airlean.paths import OUT
from airlean.record.reader import meta_images, read_without_snapshots

pytestmark = pytest.mark.lean
FIXTURES = Path(__file__).resolve().parents[1] / "fixtures"
SORTED = ("barriers", "fence_updates", "untracked")     # lists whose order Lean does not read


@pytest.fixture(scope="module")
def bins() -> Path:
    return lean_bin("recread", "hazardcheck")


def _null(x) -> bool:
    return x is None or isinstance(x, list) and any(map(_null, x))


def py_traces(rec) -> dict:
    """{(pid, epoch): rows} from the Python reader, or {"error": ...}: load_traces refuses the
    events, or hazardcheck would refuse the rows (a null where it reads a number; only a command
    buffer's event positions may be null)."""
    try:
        out = {}
        for k, t in load_traces(events_path(rec), imgs=meta_images(rec)).items():
            r = lean.lean_trace(t)
            r["ops"] = [o[:4] + [(1 << 27) if (o[4] or op.kind in INDIRECT_READ_KINDS) else (1 << 28)]
                        for o, op in zip(r["ops"], t.ops)]  # stage matches Rec/Trace.lean
            if any(_null(c[:2]) for c in r["cbs"]) or any(_null(v) for x, v in r.items() if x != "cbs"):
                return {"error": "a null where hazardcheck reads a number"}
            out[k] = dict(r, blits=[op.n for op in t.ops
                                    if op.kind != "dispatch" and op.kind not in INDIRECT_READ_KINDS],
                          mtl4=t.mtl4, efault=bool(t.guard_efaults),
                          opaque=bool(t.opaque_passes or t.ml_dispatches),
                          lost=[list(x) for x in t.lost])
        return out
    except Exception as e:      # noqa: BLE001 - the messages are not compared
        return {"error": f"{type(e).__name__}: {e}"}


def lean_traces(bins: Path, recs: list) -> dict:
    r = subprocess.run([str(bins / "recread"), "trace", *map(str, recs)], capture_output=True,
                       text=True, timeout=600)
    assert r.returncode == 0, r.stderr
    out, cur = {}, None
    for line in r.stdout.splitlines():
        x = json.loads(line)
        if "recording" in x:
            cur = out.setdefault(x["recording"], {})
        elif "error" in x:
            cur.clear()
            cur["error"] = x["error"]
        else:
            cur[tuple(x["image"])] = x["trace"]
    return out


def _once(rows: list) -> list:
    """The rows of the first line of each id (Python's dict keeps that position)."""
    seen: set = set()
    return [r for r in rows if not (r[0] in seen or seen.add(r[0]))]


def _canonical(rows: dict) -> dict:
    return dict(rows, cbs=_once(rows["cbs"]), encs=_once(rows["encs"]),
                **{k: sorted(rows[k], key=json.dumps) for k in SORTED})


def same_as_python(bins: Path, recs: list) -> int:
    """Both readers agree on every recording of `recs`; the number with a repeated id."""
    got, repeated = lean_traces(bins, recs), 0
    for rec in recs:
        want, have = py_traces(rec), got[str(rec)]
        if "error" in want or "error" in have:
            assert ("error" in want) == ("error" in have), (rec, want, have)
            continue
        assert want.keys() == have.keys(), rec
        for k, rows in have.items():
            assert _canonical(rows) == _canonical(want[k]), (rec, k)
            repeated += rows["cbs"] != _once(rows["cbs"]) or rows["encs"] != _once(rows["encs"])
    return repeated


def test_shipped_and_out_recordings(bins):
    """Every events file under tests/fixtures (read in place; local out/ runs under @pytest.mark.corpus)."""
    recs = sorted(str(p)[:-len(".events.jsonl")] for p in FIXTURES.rglob("*.events.jsonl"))
    assert len(recs) >= 13
    # the v0 and v1.0 corpus recordings run an exec without epochs: two images under one pid
    assert same_as_python(bins, recs) >= 2


def _write(path: Path, events: list) -> Path:
    events_path(path).write_text("".join(e if isinstance(e, str) else json.dumps(e) + "\n" for e in events))
    return path


def test_random_traces(bins, tmp_path):
    """Random traces (tests/lean/test_lean.py), two images each, the lines out of `n` order, with
    Metal 4, EFAULT, host traps, a buffer declared twice, and lines missing (some of them noted
    as not written by the recorder; zero to two start lines per image)."""
    rng = random.Random(20)
    recs = []
    for i in range(150):
        evs, meta = [], []
        for epoch in (0, 1):
            es, _ = _random_events(rng)
            es += rng.sample([{"ev": "mtl4"}, {"ev": "guard_efault"}, {"ev": "opaque_pass", "cb": 1, "kind": "render"},
                              {"ev": "buffer", "uid": 1, "hazard": "tracked"},
                              {"ev": "host_access", "uid": 1, "off": 0, "write": True, "cbs": [[1, 2]]}],
                             rng.randint(0, 3))
            im = {"pid": 5, **({"epoch": epoch} if epoch else {})}
            gone = set(rng.sample(range(len(es)), rng.choice([0, 0, 1, 3])))
            evs += [dict(e, n=n, **im) for n, e in enumerate(es) if n not in gone]
            meta += [dict(START, **im)] * rng.randint(0, 2)
            meta += [dict(phase="note", what="write-failed", file="events", n=n, **im) for n in gone
                     if rng.random() < 0.5]
        rng.shuffle(evs)
        recs.append(_write(tmp_path / f"r{i}.jsonl", evs))
        Path(f"{recs[-1]}.meta.jsonl").write_text("".join(json.dumps(m) + "\n" for m in meta))
    assert same_as_python(bins, recs) == 0
    assert sum(bool(t["lost"]) for x in lean_traces(bins, recs).values() for t in x.values()) > 50
    assert same_obs(bins, recs)[0] > 20


CASES = {
    # a barrier before its encoder's line is dropped; one with resources orders those only
    "barrier": [{"ev": "barrier", "enc": 3, "scope": 1}, {"ev": "enc", "enc": 3, "cb": 1},
                {"ev": "barrier", "enc": 3, "scope": 3}, {"ev": "barrier", "enc": 3, "scope": 1,
                                                          "resources": [["a", 4], ["b", 2], ["c", 4]]},
                {"ev": "barrier", "enc": 3}, {"ev": "barrier", "enc": 9, "scope": 1}],
    # an encoder of a command buffer without a line creates it; q null is 0; the first commit,
    # enqueue, completion and host wait count; events of unknown command buffers are dropped
    "cbs": [{"ev": "enc", "enc": 3, "cb": 4, "kind": "blit", "concurrent": 0}, {"ev": "cb", "cb": 5, "q": None},
            {"ev": "commit", "cb": 5}, {"ev": "commit", "cb": 5}, {"ev": "enqueue", "cb": 4},
            {"ev": "complete", "cb": 5, "status": 5}, {"ev": "host_wait", "cb": 5}, {"ev": "host_wait", "cb": 5},
            {"ev": "commit", "cb": 9}, {"ev": "commit"}, {"ev": "end", "enc": 3}],
    # bindings: uid 0 is not a buffer, repeats count once; a blit's destination comes first
    "ops": [{"ev": "dispatch", "enc": 3, "cb": 1, "bufs": [["a", 2], ["b", 0], ["c", 1], ["d", 2]]},
            {"ev": "dispatch"}, {"ev": "blit", "op": "copy", "src": ["a", 2], "dst": ["b", 1]},
            {"ev": "blit", "op": "fill", "dst": ["b", 3]}, {"ev": "blit", "src": ["a", 2], "dst": ["a", 2]},
            {"ev": "blit", "dst": None, "src": ["a", 0]}],
    "sync": [{"ev": "fence_update", "enc": 3, "fence": 8}, {"ev": "fence_wait", "enc": 4, "fence": 8},
             {"ev": "signal", "cb": 1, "event": 7}, {"ev": "wait", "cb": 2, "event": 7, "value": 3},
             {"ev": "host_event", "event": 7, "value": 2}, {"ev": "host_signal", "event": 7},
             {"ev": "release", "uid": 1}, {"ev": "unknown"}, {"no": "ev"}],
    # indirect command buffer calls: the first and last command of each (call, encoder)
    "icb calls": [{"ev": "enc", "enc": 3, "cb": 1}, {"ev": "enc", "enc": 4, "cb": 1},
                  {"ev": "dispatch", "enc": 3, "icb_call": 2}, {"ev": "dispatch", "enc": 3, "icb_call": 2},
                  {"ev": "dispatch", "enc": 4, "icb_call": 1}, {"ev": "dispatch", "enc": 3},
                  {"ev": "dispatch", "enc": 3, "icb_call": 2}, {"ev": "dispatch", "enc": 3, "icb_call": None}],
    # Metal 4 ordering events: cb/enc mtl4, commit q patching, stage barriers, queue barriers/events, fence stages
    "mtl4 order": [{"ev": "mtl4", "q": 10}, {"ev": "cb", "cb": 1, "q": 0, "unretained": 1, "mtl4": 1},
                   {"ev": "enc", "enc": 3, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
                   {"ev": "barrier", "enc": 3, "after": 1 << 27, "before": 1 << 27, "vis": 1},
                   {"ev": "barrier", "enc": 3, "after": 1 << 27, "before": 1 << 27, "vis": 0},
                   {"ev": "q_barrier", "enc": 3, "cb": 1, "kind": "producer", "after": 1 << 27, "before": 1 << 27, "vis": 1},
                   {"ev": "q_barrier", "enc": 99, "cb": 1, "kind": "consumer", "after": 1 << 27, "before": 1 << 27, "vis": 1},
                   {"ev": "fence_update", "enc": 3, "fence": 8, "stages": 1 << 27},
                   {"ev": "fence_wait", "enc": 3, "fence": 8, "stages": 1},
                   {"ev": "commit", "cb": 1, "q": 10},
                   {"ev": "q_signal", "q": 10, "event": 7, "value": 1},
                   {"ev": "q_wait", "q": 20, "event": 7, "value": 1}],
    # refused by both
    "icb_call not a number": [{"ev": "dispatch", "icb_call": True}],
    "q_barrier bad kind": [{"ev": "enc", "enc": 3, "cb": 1}, {"ev": "q_barrier", "enc": 3, "kind": "other"}],
    "q_signal without q": [{"ev": "q_signal", "event": 7, "value": 1}],
    "cb without id": [{"ev": "cb", "q": 1}],
    "enc without id": [{"ev": "enc", "cb": 1}],
    "buffer without uid": [{"ev": "buffer", "hazard": "untracked"}],
    "fence without id": [{"ev": "fence_update", "enc": 3}],
    "signal without cb": [{"ev": "signal", "event": 7}],
    "trap without offset": [{"ev": "host_access", "uid": 1, "write": False}],
    "bufs not pairs": [{"ev": "dispatch", "bufs": [[1]]}],
    "n not a number": [{"ev": "mtl4", "n": "x"}],
    "corrupt line": ["{\n", {"ev": "mtl4"}],
}


@pytest.mark.filterwarnings("ignore:.*torn last line dropped:airlean.record.reader.RecordingWarning")
def test_reader_rules(bins, tmp_path):
    recs = []
    for i, (name, evs) in enumerate(CASES.items()):
        evs = [e if isinstance(e, str) else {"n": n, "pid": 3, **e} for n, e in enumerate(evs)]
        recs.append(_write(tmp_path / f"c{i}.jsonl", evs))
    recs.append(_write(tmp_path / "torn.jsonl", [{"ev": "mtl4", "n": 0}, '{"ev": "cb']))
    assert same_as_python(bins, recs) == 0
    got = lean_traces(bins, recs)
    assert sum("error" in got[str(r)] for r in recs) == 12
    assert got[str(recs[4])][(3, 0)]["icb_calls"] == [[3, 2, 6], [4, 4, 4]]


def test_hazardcheck_reads_the_recording(bins, tmp_path):
    """With `events`, hazardcheck answers from the recording's trace: the same answers as from
    Python's rows, and rows the request gives besides are not used."""
    tb = TraceBuilder(tmp_path)
    tb.buffer("X")
    for cb, q in ((1, 100), (2, 200)):
        tb.e(ev="cb", cb=cb, q=q, unretained=1)
        tb.e(ev="enc", enc=10 * cb, cb=cb, kind="compute", concurrent=False)
        tb.dispatch(10 * cb, cb, "k", ["X"])
        tb.e(ev="end", enc=10 * cb, cb=cb)
        tb.e(ev="commit", cb=cb)
    rec = tb.write()
    (t,) = load_traces(events_path(rec)).values()
    assert t.rec == str(rec)
    a, b = [op.n for op in t.ops]
    mw = lambda op, u: True                                         # noqa: E731
    q = {"order": [[a, b, 1]], "race": [[a, b, 1, []]]}
    by_rows = lean._run(dict(q, trace=trace_rows(t, mw, {}), ctx={}))
    by_rec = lean._run(dict(q, **lean._trace_query(t, {}, {})))
    assert by_rows["order"] == by_rec["order"] == ["u"] and by_rows["race"] == by_rec["race"]
    # rows saying the CPU waited for the first command buffer before committing the second would
    # order them; the recording has no such wait
    forged = dict(lean._trace_query(t, {}, {}), trace=trace_rows(t, mw, {}))
    forged["trace"]["cbs"] = [[1, 100, 5, 6, 6, None], [2, 200, 10, None, None, None]]
    assert lean._run(dict(q, **forged))["order"] == ["u"]
    assert lean._run(dict(q, trace=dict(trace_rows(t, mw, {}), cbs=forged["trace"]["cbs"]),
                          ctx={}))["order"] == ["o"]


# --------------------------------------------------------------------------- launches

def _tg_total(d) -> int:
    """The threadgroups of a launch, as Python counted them before Lean did."""
    x, y, z = (list(d.threadgroups_per_grid()) + [1, 1, 1])[:3]
    return x * y * z


def py_launches(rec):
    try:
        return [[*d.key(), _tg_total(d), bool(d.extra.get("skipped"))] for d in load_jsonl(str(rec))]
    except Exception:       # noqa: BLE001 - the messages are not compared
        return "error"


def _recordings(tmp_path, *, include_out: bool = False) -> list:
    """The format corpus, the v0.1 golden recordings, and the regression/hazard fixtures
    (local out/ is included only when `include_out=True`, under @pytest.mark.corpus)."""
    recs = []
    for v in VERSIONS:
        (tmp_path / v).mkdir()
        recs.append(corpus(tmp_path / v, v))
    for d in sorted((FIX / "golden-v0.1").iterdir()):
        _unzip(d, tmp_path / "golden" / d.name)
        recs.append(tmp_path / "golden" / d.name / "r.jsonl")
    for d in ("regress", "hazard"):
        _unzip(FIX / d, tmp_path / d)
        recs += sorted(p for p in (tmp_path / d).glob("*.jsonl") if p.name.count(".") == 1
                       or p.name.endswith(".dispatch.jsonl"))
    if include_out and OUT.is_dir():
        recs += sorted(p for p in OUT.rglob("*.jsonl") if p.name.count(".") == 1)
    return recs


@pytest.mark.filterwarnings("ignore:.*is gone:airlean.record.reader.RecordingWarning")
def test_launches(bins, tmp_path):
    """The recordings of _recordings and the grid rules (threads, indirect, missing axes,
    skipped)."""
    recs = _recordings(tmp_path)
    line = {"kernel": "k", "seq": 0, "pid": 3}
    for i, extra in enumerate([
            {"dispatch_kind": "threads", "grid": [10, 3, 1], "threads_per_threadgroup": [4, 2, 1]},
            {"dispatch_kind": "threads", "grid": [10, 3], "threads_per_threadgroup": [0, 2]},
            {"grid": [5, 2, 3], "skipped": "budget"}, {"skipped": ""}, {"skipped": 0}, {"pid": None},
            {"dispatch_kind": "indirect", "grid": [8, 1, 1], "threads_per_threadgroup": [4, 1, 1]},
            {"origin": "rec:pid=9 x"}, {"kernel": None}]):
        p = tmp_path / f"g{i}.jsonl"
        p.write_text(json.dumps(dict(line, **extra)) + "\n" + json.dumps(dict(line, seq=1)) + "\n")
        recs.append(p)
    r = subprocess.run([str(bins / "recread"), "launches", *map(str, recs)], capture_output=True,
                       text=True, timeout=600)
    got = {x["recording"]: x.get("launches", "error") for x in map(json.loads, r.stdout.splitlines())}
    for rec in recs:
        assert got[str(rec)] == py_launches(rec), rec
    assert sum(got[str(r)] != "error" for r in recs) >= len(VERSIONS) + 4 + 9 + 3 + 7



def py_sigs(rec):
    """Python's launch signatures (pipeline.launch_signature, numbered in file order) and Apple
    flags (pipeline.apple_origin) of each launch."""
    try:
        sigs = {}
        return [[sigs.setdefault(launch_signature(d), len(sigs)), apple_origin(d) is not None]
                for d in load_jsonl(str(rec))]
    except Exception:       # noqa: BLE001 - the messages are not compared
        return "error"


# one line per pair: the second differs from the first in one part of the signature (or not)
SIG_BASE = {"kernel": "k", "pid": 3, "grid": [4, 1, 1], "threads_per_threadgroup": [2, 1, 1],
            "source": "kernel void k() {}", "library_kind": "source",
            "buffers": [{"index": 1, "length": 8, "offset": 0, "buffer_id": "a"},
                        {"index": 0, "length": 8, "offset": 8, "buffer_id": "b"}],
            "bytes_args": [{"index": 2, "data": "AQID"}],
            "function_constants": {"c": {"type": "int", "value": 1}},
            "threadgroup_memory": {"0": 64}}
SIG_CHANGES = [
    {}, {"kernel": "j"}, {"source": "kernel void k() { }"}, {"source": None, "library_path": "/a.metallib"},
    {"source": "", "library_path": "/a.metallib"}, {"linked_functions": [{"name": "f"}]},
    {"linked_functions": [], "linked_groups": {"g": 1}}, {"dispatch_kind": "threads"},
    {"grid": [4, 2, 1]}, {"threads_per_threadgroup": [1, 1, 1]}, {"threadgroup_memory": {"0": 32}},
    {"threadgroup_memory": {}}, {"bytes_args": [{"index": 2, "data": "AQIE"}]},
    {"bytes_args": [{"index": 3, "data": "AQID"}]}, {"buffers": [{"index": 1, "length": 8, "offset": 0, "buffer_id": "x"},
                                                              {"index": 0, "length": 8, "offset": 8, "buffer_id": "y"}]},
    {"buffers": [{"index": 0, "length": 8, "offset": 8, "buffer_id": "b"},
                 {"index": 1, "length": 8, "offset": 0, "buffer_id": "a"}]},
    {"buffers": [{"index": 1, "length": 16, "offset": 0, "buffer_id": "a"}]},
    {"nil_buffers": [5, 4]}, {"resources": [{"index": -1, "length": 4, "offset": 0, "buffer_id": "r"},
                                            {"index": -1, "length": 4, "offset": 0, "buffer_id": "s"}]},
    {"resources": [{"index": -1, "length": 4, "offset": 4, "buffer_id": "r"}]},
    {"pointer_fixups": [{"in": "buffer", "index": 1, "offset": 0, "target": "a", "target_offset": 4}]},
    {"pointer_fixups": [{"in": "bytes", "index": 1, "offset": 0, "target": "a"}]},
    {"buffers": [{"index": 1, "length": 8, "offset": 0, "buffer_id": "a", "extent": [0, 4], "extent_src": "x"}]},
    {"function_constants": {"c": {"type": "int", "value": 2}}}, {"function_constants": {"c": {"type": "float", "value": "nan"}}},
    {"textures": [{"index": 0, "type": 2, "width": 4}]}, {"textures": [{"index": 0, "type": 2, "width": 8, "usage": 1}]},
    {"origin": "rec:pid=3 textures(unsupported) heap(unsupported)"}, {"origin": "rec:pid=3 a b"},
    {"library_path": "/System/Library/x.metallib", "source": None}, {"caller_image": ["/usr/lib/x", "/System/y"]},
    {"caller_image": "/System/z"}, {"linked_libraries": "/System/l"}, {"skipped": "dedupe", "command_buffer": 7},
    {"compile_options": {"preprocessorMacros": {"N": "4"}}}, {"compile_options": {}},
    {"preloaded_libraries": [{"install_name": "a.metallib"}]}, {"preloaded_libraries": []},
]


@pytest.mark.filterwarnings("ignore:.*is gone:airlean.record.reader.RecordingWarning")
def test_launch_signatures(bins, tmp_path):
    """coveragecheck's launch signatures and Apple flags (lean/AIRLean/Rec/Signature.lean) equal
    Python's on the recordings of _recordings and on lines that differ in one part each: the
    same partition of the launches, so no report stands for a launch Python would not give it."""
    recs = _recordings(tmp_path)
    for i, ch in enumerate(SIG_CHANGES):
        p = tmp_path / f"s{i}.jsonl"
        lines = [dict(SIG_BASE, seq=0), dict(SIG_BASE, seq=1, **ch), dict(SIG_BASE, seq=2), dict(SIG_BASE, seq=3, **ch)]
        p.write_text("".join(json.dumps(x) + "\n" for x in lines))
        recs.append(p)
    r = subprocess.run([str(bins / "recread"), "sigs", *map(str, recs)], capture_output=True,
                       text=True, timeout=1800)
    got = {x["recording"]: x.get("sigs", "error") for x in map(json.loads, r.stdout.splitlines())}
    for rec in recs:
        assert got[str(rec)] == py_sigs(rec), rec
    assert sum(got[str(r)] != "error" for r in recs) >= len(VERSIONS) + len(SIG_CHANGES)
    # 11 changes are not parts of a signature: none, empty linked functions, buffer ids, the
    # buffers' order, origin words, the three Apple-only fields, skipped, empty compile_options,
    # empty preloaded_libraries
    assert sum(len({s for s, _ in got[str(r)]}) == 2 for r in recs[-len(SIG_CHANGES):]) == len(SIG_CHANGES) - 11
    assert sum(any(a for _, a in got[str(r)]) for r in recs[-len(SIG_CHANGES):]) == 4


def test_g1_compile_options_and_function_tables_split_signatures(bins, tmp_path):
    """G1: differing compile_options (#define), function_tables, or preloaded_libraries never
    collapse into the same launch_signature / code_id (no silent false clean)."""
    from airlean import analyze
    from airlean.dispatch import BufferBinding, Dispatch
    from airlean.engine.findings import DEFINITE
    from airlean.engine.pipeline import code_id

    src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void macro_k(device int *a [[buffer(0)]], uint i [[thread_position_in_grid]]) {\n"
        "    a[i + OFFSET] = 1;\n"
        "}\n"
    )
    d_safe = Dispatch(
        kernel="macro_k", seq=0, pid=1, library_kind="source", source=src,
        compile_options={"preprocessorMacros": {"OFFSET": "0"}},
        grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
        buffers=[BufferBinding(index=0, length=4, data=b"\x00" * 4)],
    )
    d_bug = Dispatch(
        kernel="macro_k", seq=1, pid=1, library_kind="source", source=src,
        compile_options={"preprocessorMacros": {"OFFSET": "4"}},
        grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
        buffers=[BufferBinding(index=0, length=4, data=b"\x00" * 4)],
    )
    assert code_id(d_safe) != code_id(d_bug)
    assert launch_signature(d_safe) != launch_signature(d_bug)

    rec = tmp_path / "macro.jsonl"
    rec.write_text(d_safe.to_json() + "\n" + d_bug.to_json() + "\n")
    res = analyze.run_pipeline([d_safe, d_bug], rec=rec, opts=analyze.Options(gpu=False, sem=True, hazard=False))
    assert any(f.tier == DEFINITE and f.kind == "oob-write" for f in res.findings), res.findings

    # function_tables kept under snapshot-validity split signatures identically in Python & Lean
    ft_rec = tmp_path / "ft.jsonl"
    ft_meta = tmp_path / "ft.jsonl.meta.jsonl"
    ft_meta.write_text(json.dumps({
        "phase": "start", "pid": 3, "epoch": 0, "format_version": "2.1",
        "requires": ["snapshot-validity"],
    }) + "\n")
    l0 = dict(SIG_BASE, seq=0, origin="rec:pid=3 function-table(unsupported)",
              function_tables=[{"index": 0, "size": 1, "entries": ["safe_fn"]}])
    l1 = dict(SIG_BASE, seq=1, origin="rec:pid=3 function-table(unsupported)",
              function_tables=[{"index": 0, "size": 1, "entries": ["buggy_fn"]}])
    ft_rec.write_text(json.dumps(l0) + "\n" + json.dumps(l1) + "\n")
    r = subprocess.run([str(bins / "recread"), "sigs", str(ft_rec)], capture_output=True, text=True, timeout=60)
    assert r.returncode == 0, r.stderr
    lean_sigs = json.loads(r.stdout.splitlines()[0])["sigs"]
    assert lean_sigs == py_sigs(ft_rec)
    assert len({s for s, _ in lean_sigs}) == 2, lean_sigs

def test_coverage_takes_the_grid_from_the_recording(tmp_path):
    """coveragecheck counts a launch's threadgroups as the recording gives them, whatever the
    facts say, and refuses launches that are not the recording's."""
    rec = tmp_path / "r.jsonl"
    rec.write_text(json.dumps({"kernel": "k", "pid": 1, "seq": 0, "grid": [8, 1, 1]}) + "\n" +
                   json.dumps({"kernel": "k", "pid": 1, "seq": 1, "grid": [4, 1, 1], "skipped": "dedupe"}) + "\n")
    rep = ["", "", "", True, True, 4, 4, False, True]       # 4 of 4 threadgroups ran, exact inputs
    facts = [["chosen", rep, False, None], ["chosen", rep, False, None]]
    keys = [(1, 0, 0), (1, 0, 1)]

    def claims(facts, rec=None, keys=None):
        q = {"sem": True, "launches": facts}
        if rec is not None:
            q.update(recording=str(rec), keys=[list(k) for k in keys])
        return covcheck.ask([q])[0]
    assert claims(facts)["full"] == 2
    c = claims(facts, rec, keys)
    # seq 0 has 8 threadgroups, seq 1 was recorded without snapshots
    assert c["full"] == 0 and c["sampled"] == [0] and c["generated"] == 1
    for bad in (keys[:1], keys[::-1], [(1, 0, 0), (1, 0, 2)]):
        with pytest.raises(ToolError, match="not the recording"):
            claims(facts[:len(bad)], rec, bad)


# --------------------------------------------------------------------------- observations

def _dmap(rec, traces: dict) -> tuple:
    """(dmap, full) as hazard.check_recording reads them, and how many lines have each key."""
    if not Path(rec).exists():
        return {}, None, Counter()
    ds, full = read_without_snapshots(rec)
    one = len(traces) == 1 and not any(d.key()[0] for d in ds)
    return hazard._dispatch_map(ds, traces), full, Counter(
        (*next(iter(traces)), d.seq) if one else d.key() for d in ds)


def py_obs(rec) -> dict:
    """{(pid, epoch): what `recread obs` prints} from the Python readers (apicheck.table without
    the AIR's facts, the indirect commands of hazard.lean._with_trace, the observations of
    check_gpu_errors, the host traps), or {"error": ...}."""
    try:
        imgs = meta_images(rec)
        traces = load_traces(events_path(rec), imgs=imgs)
        dmap, _full, lines = _dmap(rec, traces)
        out = {}
        for k, t in traces.items():
            out[k] = dict(
                api=apicheck.table(t, {}, imgs.get(k)),
                icb=[op.n for op in t.ops if op.kind == "dispatch"
                     and " icb(" in (getattr(dmap.get((*k, op.seq)), "origin", "") or "")],
                errors=[f.obs["gpu_error"] for f in check_gpu_errors(t, dmap)],
                traps=[[h["n"], h["uid"], h["off"], h["write"], [list(c) for c in h["cbs"]]]
                       for h in t.host_accesses],
                launches=[[op.n, launch_row(op, dmap[(*k, op.seq)])[:5]] for op in t.ops
                          if op.kind == "dispatch" and lines[(*k, op.seq)] == 1])
        return out
    except Exception as e:      # noqa: BLE001 - the messages are not compared
        return {"error": f"{type(e).__name__}: {e}"}


def lean_obs(bins: Path, recs: list) -> dict:
    r = subprocess.run([str(bins / "recread"), "obs", *map(str, recs)], capture_output=True,
                       text=True, timeout=600)
    assert r.returncode == 0, r.stderr
    out, cur = {}, None
    for line in r.stdout.splitlines():
        x = json.loads(line)
        if "recording" in x:
            cur = out.setdefault(x["recording"], {})
        elif "error" in x:
            cur.clear()
            cur["error"] = x["error"]
        else:
            cur[tuple(x.pop("image"))] = x
    return out


def same_obs(bins: Path, recs: list) -> int:
    """Both readers agree on the observations of every recording of `recs`; the number of
    process images with any (a table row, an indirect command, a failure or a trap) and of
    launch rows."""
    got, some, launches = lean_obs(bins, recs), 0, 0
    for rec in recs:
        want, have = py_obs(rec), got[str(rec)]
        if "error" in want or "error" in have:
            assert ("error" in want) == ("error" in have), (rec, want, have)
            continue
        assert want.keys() == have.keys(), rec
        for k, v in have.items():
            assert json.loads(json.dumps(want[k])) == v, (rec, k)
            some += any(v[x] for x in ("icb", "errors", "traps")) or any(v["api"].values())
            launches += len(v["launches"])
    return some, launches


OBS_CASES = {
    # releases: pending entries, an empty copy, a blit, unretained 1 / true / 0, a dispatch
    "api": [{"ev": "cb", "cb": 1, "q": 4, "unretained": 1}, {"ev": "cb", "cb": 2, "unretained": True},
            {"ev": "enc", "enc": 3, "cb": 9}, {"ev": "cb", "cb": 1, "q": 5, "unretained": 0},
            {"ev": "dispatch", "enc": 3, "cb": 9, "seq": 0, "bufs": [["a", 7], ["b", 8]]},
            {"ev": "blit", "op": "copy", "enc": 3, "cb": 1, "src": ["a", 7], "dst": ["c", 9], "size": 64},
            {"ev": "blit", "op": "fill", "enc": 3, "cb": 2, "dst": ["a", 7], "size": 0},
            {"ev": "signal", "cb": 2, "event": 1}, {"ev": "commit", "cb": 1},
            {"ev": "release", "uid": 7, "how": "free", "pending": [[1, 2, True], [2, 3, 0], [9, -1, 1]]},
            {"ev": "release", "uid": 8, "pending": None},
            {"ev": "concurrent", "enc": 3, "tid": 11, "other_tid": None, "sel": "a", "other_sel": "b"}],
    # the status of the first completion or host wait, or of a later one with status Error
    "errors": [{"ev": "cb", "cb": 1}, {"ev": "cb", "cb": 2}, {"ev": "cb", "cb": 3}, {"ev": "cb", "cb": 4},
               {"ev": "complete", "cb": 1, "status": 5, "code": 3},
               {"ev": "host_wait", "cb": 2, "status": 4}, {"ev": "complete", "cb": 2, "status": 5,
                                                           "code": 9, "domain": "Other"},
               {"ev": "complete", "cb": 3, "status": 5, "domain": None, "code": "x"},
               {"ev": "complete", "cb": 4, "status": 5, "code": 2},
               {"ev": "host_wait", "cb": 4, "status": 4}],
    "traps": [{"ev": "cb", "cb": 1}, {"ev": "host_access", "uid": 3, "off": 20, "write": 0, "tid": 1,
                                      "cbs": [[1, 2], [1, None]]},
              {"ev": "host_access", "uid": 4, "off": 0, "write": True}],
    "release without uid": [{"ev": "release", "pending": []}],
    "pending not a list": [{"ev": "release", "uid": 1, "pending": 3}],
}


def test_observations(bins, tmp_path):
    """The Metal API table, indirect commands, failed command buffers and host traps Lean reads
    equal Python's on every shipped recording under tests/fixtures and on one case per reader
    rule; API-validation notes and indirect commands come from the meta and dispatch files."""
    recs = sorted(str(p)[:-len(".events.jsonl")] for p in FIXTURES.rglob("*.events.jsonl"))
    for i, (name, evs) in enumerate(OBS_CASES.items()):
        evs = [{"n": n, "pid": 3, **e} for n, e in enumerate(evs)]
        recs.append(_write(tmp_path / f"o{i}.jsonl", evs))
    rec = _write(tmp_path / "icb.jsonl", [{"ev": "dispatch", "n": n, "pid": 3, "seq": n, "cb": 1}
                                          for n in range(3)])
    rec.write_text("".join(json.dumps({"kernel": "k", "seq": n, "origin": o}) + "\n" for n, o in
                           enumerate(["rec:pid=3", "rec:pid=3 icb(5)[0]", "rec:pid=3 icb(5)[1]"])))
    Path(f"{rec}.meta.jsonl").write_text(json.dumps({"phase": "note", "what": "api-validation", "pid": 3,
                                                     "message": "m"}) + "\n")
    recs += [rec, _indirect(tmp_path / "ind.jsonl")]
    some, launches = same_obs(bins, recs)
    assert some >= len(OBS_CASES) - 2 + 1 and launches > 50
    got = lean_obs(bins, [rec])[str(rec)]
    assert got[(3, 0)]["icb"] == [1, 2] and got[(3, 0)]["api"]["validation"] == ["m"]
    # an indirect dispatch whose arguments the GPU copied is a grid dispatch
    assert lean_obs(bins, [recs[-1]])[recs[-1]][(1, 0)]["launches"] == [[0, [[4, 1, 1], 1024, True, 0, 0]]]


def test_gpu_written_icb_ranges(bins, tmp_path):
    """Format 2.3: Lean keeps the same candidate commands and events as Python (test_recording's
    test_gpu_written_icb_ranges) in every reader: the dispatches, the trace, the observations,
    the launches and their signatures."""
    recs = [icb_rec(tmp_path / "a", ICB_RANGES), icb_rec(tmp_path / "b", {1: {"range": (0, 3)}}),
            icb_rec(tmp_path / "c", {1: {"range": (0, 2), "status": 5}}),
            icb_rec(tmp_path / "d", {1: {"range": (1, 1), "cmds": [[0]]}})]
    same_dump(bins, recs)
    assert same_as_python(bins, recs) == 0
    assert same_obs(bins, recs)[1] == 2 + 4 + 1
    for cmd, py in (("launches", py_launches), ("sigs", py_sigs)):
        r = subprocess.run([str(bins / "recread"), cmd, *map(str, recs)], capture_output=True, text=True,
                           timeout=600)
        got = {x["recording"]: x.get(cmd, "error") for x in map(json.loads, r.stdout.splitlines())}
        assert [got[str(rec)] for rec in recs] == [py(rec) for rec in recs]
    assert [len(x) if x != "error" else x for x in map(py_launches, recs)] == [2, 4, 1, "error"]


def _indirect(path: Path) -> str:
    """A recording of one indirect dispatch whose arguments the GPU copied (format 1.3)."""
    line = json.loads(Dispatch(kernel="k", pid=1, seq=0, dispatch_kind="indirect", grid=(1, 1, 1),
                               threads_per_threadgroup=(4, 1, 1), origin="rec:pid=1 indirect(unresolved)").to_json())
    path.write_text(json.dumps({**line, "indirect_args": {"buffer": "0xi", "offset": 4}, "fmt": 2}) + "\n")
    Path(f"{path}.meta.jsonl").write_text(json.dumps(dict(START, requires=["snapshot-validity"])) + "\n")
    Path(f"{path}.gpu.jsonl").write_text(json.dumps(
        {"seq": 0, "pid": 1, "epoch": 0, "buffer": "0xi", "start": 4, "status": 4,
         "data": base64.b64encode(struct.pack("<3I", 2, 3, 4)).decode()}) + "\n")
    _write(path, [{"ev": "dispatch", "n": 0, "pid": 1, "seq": 0, "cb": 1, "pso": {"max_threads": 1024}}])
    return str(path)


def _snapshots(path: Path) -> str:
    """A recording whose snapshots are valid (format 1.2 requires snapshot-validity) except one
    the recorder marked stale; random bytes, a binding at an offset, one with the bytes before
    its offset (`data_before`) and two bindings of one buffer."""
    rng = random.Random(5)
    ds = [Dispatch(kernel="k", seq=s, command_buffer=1, pid=3, epoch=0, origin="rec:pid=3", grid=(1, 1, 1),
                   threads_per_threadgroup=(1, 1, 1), buffers=[
                       BufferBinding(index=0, length=16, buffer_id="A", alloc_length=40, offset=8,
                                     data=rng.randbytes(16), data_valid=True, data_before=rng.randbytes(8)),
                       BufferBinding(index=1, length=24, buffer_id="B", alloc_length=24, data=rng.randbytes(24),
                                     data_valid=True),
                       BufferBinding(index=2, length=8, buffer_id="A", alloc_length=40, offset=30,
                                     data=rng.randbytes(8), data_valid=True)]) for s in range(3)]
    path.write_text("".join(d.to_json() + "\n" for d in ds))
    Path(f"{path}.meta.jsonl").write_text("".join(json.dumps(m) + "\n" for m in (
        dict(phase="start", pid=3, epoch=0, dispatches=0, format="airlean-recording", format_version="1.2",
             requires=["snapshot-validity"]),
        dict(phase="invalid", pid=3, epoch=0, seq=1, buffer="B"),
        dict(phase="exit", pid=3, epoch=0, dispatches=3))))
    _write(path, [{"ev": "dispatch", "n": s, "pid": 3, "seq": s, "cb": 1} for s in range(3)])
    return str(path)


def test_bytes_before(bins, tmp_path):
    """The byte a dispatch saw before it ran equals hazard.access._input_bytes of its snapshots,
    at offsets around every binding of the dispatches of the shipped recordings and `_snapshots`."""
    recs = sorted(str(p)[:-len(".events.jsonl")] for p in FIXTURES.rglob("*.events.jsonl")) + [
        _snapshots(tmp_path / "s.jsonl")
    ]
    rng, checked, not_valid = random.Random(3), 0, 0
    for rec in recs:
        try:
            dmap, full, _lines = _dmap(rec, load_traces(events_path(rec), imgs=meta_images(rec)))
        except Exception:       # noqa: BLE001 - a recording Python cannot read is not compared
            continue
        qs, want = [], []
        for key, d in list(dmap.items())[:40]:
            fd = full(d) if full else d
            for b in fd.buffers + fd.resources:
                if not b.buffer_id or " " in b.buffer_id:
                    continue
                n = max(b.alloc_length or 0, b.offset + b.length) + 1
                for off in {0, b.offset, b.offset + b.length - 1, n - 2, n - 1, rng.randrange(n)}:
                    if off < 0:
                        continue
                    data, valid = _input_bytes(fd, b.buffer_id, off + 1)
                    qs.append(f"{key[0]} {key[1]} {key[2]} {off} {b.buffer_id}")
                    want.append(f"{data[off]} {valid[off]}" if off < len(data) else "0 0")
        if not qs:
            continue
        r = subprocess.run([str(bins / "recread"), "before", rec], input="".join(q + "\n" for q in qs),
                           capture_output=True, text=True, timeout=600)
        assert r.returncode == 0, r.stderr
        assert r.stdout.splitlines() == want, rec
        checked += sum(w.endswith(" 1") for w in want)
        not_valid += sum(w.endswith(" 0") for w in want)
    assert checked > 20 and not_valid


def test_hazardcheck_reads_the_observations(bins, tmp_path):
    """With `events`, the recorded parts of a question are Lean's read: the bytes before a race's
    writer, a failed command buffer's code, a host trap, the indirect commands. A row that the
    recording contradicts is undecided or decided from the recording."""
    def race(before: int, origin=""):
        tb = TraceBuilder(tmp_path)
        tb.snapshots = True
        _concurrent(tb)
        tb.ds[0].buffers[0].data = bytes([before]) + bytes(4095)
        tb.ds[1].origin += origin
        rec = tb.write()
        (t,) = load_traces(events_path(rec)).values()
        a, b = [op.n for op in t.ops]
        # RAW at byte 0: a writes 1 exactly, b reads it; the row claims the byte before was 0
        q = {"race": [[a, b, 1, [[0, 1, 0, 1, 0, 0, True, True, 1, 1, 0, 0, 0, 1, 0, 0, 0]]]]}
        return lean._run(dict(q, **lean._trace_query(t, {}, {})))["race"][0][2]
    assert race(0) == "definite"
    assert race(1) == "suspect"                     # the recorded byte was 1 already
    assert race(0, " icb(2)[0]") == "suspect"       # an indirect command, from the dispatch line

    tb = TraceBuilder(tmp_path)
    tb.buffer("X", length=32)
    for cb, status, code in ((1, 5, 3), (2, 4, None), (3, 5, 2)):
        tb.e(ev="cb", cb=cb, q=100, unretained=0)
        tb.e(ev="enc", enc=10 * cb, cb=cb, kind="compute", concurrent=False)
        d = tb.dispatch(10 * cb, cb, "k", ["X"])
        d.buffers[0].data, d.buffers[0].data_valid = bytes(32), True
        tb.e(ev="end", enc=10 * cb, cb=cb)
        tb.e(ev="commit", cb=cb)
        if cb == 1:
            tb.e(ev="host_access", uid=1, off=20, write=False, tid=1, cbs=[[1, 3]])
        tb.e(ev="complete", cb=cb, status=status, code=code)
    rec = tb.write()
    (t,) = load_traces(events_path(rec)).values()
    trap, op = t.host_accesses[0]["n"], t.ops[0].n
    exact = [trap, op, 1, 3, False, True, 1, True, True, 7, 1, 7, 1, False, 1, 20]
    q = {"gpu_error": [[1, 3, True], [2, 3, True], [3, 3, True]],
         "host": [exact, exact[:15] + [21], exact[:3] + [2] + exact[4:], exact[:15]]}
    ans = lean._run(dict(q, **lean._trace_query(t, {}, {})))
    # cb 1 failed with code 3 and its buffer was used later; cb 2 did not fail; cb 3's code is 2
    assert ans["gpu_error"] == ["confirmed", "!the recording shows no failure of command buffer 2",
                                "suspect"]
    # the byte before was 0, not the 7 the row says; another offset or status is not the trap
    assert ans["host"][0] == "definite" and all(a.startswith("!") for a in ans["host"][1:])


def test_apicheck_reads_the_table(tmp_path):
    """With `events`, apicheck decides from the table it reads; a table the request gives is not
    used, and a repeated command buffer id leaves a use-after-free SUSPECT."""
    def ask(evs, quiet=(), use=3, **forged):
        p = tmp_path / "r.jsonl.events.jsonl"
        p.write_text("".join(json.dumps({"pid": 1, "n": n, **e}) + "\n" for n, e in enumerate(evs)))
        (t,) = load_traces(p).values()
        (dec,) = apicheck.decide([dict(apicheck.request(t, {}), quiet=list(quiet), uses=[[use, 7]], **forged)])
        return dec
    evs = [{"ev": "cb", "cb": 1, "q": 1, "unretained": 1}, {"ev": "enc", "enc": 2, "cb": 1, "kind": "compute"},
           {"ev": "dispatch", "seq": 0, "enc": 2, "cb": 1, "bufs": [["0xb", 7]]}, {"ev": "commit", "cb": 1},
           {"ev": "release", "uid": 7, "how": "free", "pending": [[1, 2, True]]}]
    evs.insert(3, evs.pop(2))       # the dispatch is event 3
    dec = ask(evs, cbs=[], releases=[])
    assert [r[2] for r in dec["uaf"]] == ["s"]      # no `quiet`: the kernel may hand data to the CPU
    dec = ask(evs, quiet=[3])
    assert [r[2] for r in dec["uaf"]] == ["d"] and dec["trusted"] and dec["table"]["cbs"][0][2] is True
    dec = ask([evs[0]] + evs, quiet=[4], use=4)
    assert [r[2] for r in dec["uaf"]] == ["s"] and not dec["trusted"]


def test_residency_rows(tmp_path):
    """apicheck reads a launch's census and late residency from the meta file: the same answers
    as from recording.meta_images' rows, on synthetic censuses and every shipped and out/ meta."""
    m = tmp_path / "r.jsonl"
    m.write_text("")
    calls = [["MTLComputeCommandEncoder", "useResource:usage:", 2], ["X", "useResidencySet:", 1],
             ["X", "useResidencySet:", 4]]
    lines = [{"phase": "exit", "pid": 1, "census": {"calls": [["X", "y", 1]], "complete": True}},
             {"phase": "note", "what": "late-residency", "pid": 1, "seqs": [3, True, "4"]},
             {"phase": "exit", "pid": 2, "census": {"calls": calls, "complete": True}},
             {"phase": "exit", "pid": 3, "census": {"calls": [], "complete": 1}},
             {"phase": "exit", "pid": 4, "census": {"calls": [], "complete": True}},
             {"phase": "exec", "pid": 4},
             {"phase": "exit", "pid": 5, "census": {"calls": [["X", "y"]], "complete": True}},
             {"phase": "exit", "pid": 6, "census": {"calls": [], "complete": True}},
             {"phase": "exec-failed", "pid": 6}]
    Path(f"{m}.meta.jsonl").write_text("".join(json.dumps(x) + "\n" for x in lines))
    recs = [m] + sorted(Path(str(p)[:-len(".meta.jsonl")]) for p in FIXTURES.rglob("*.meta.jsonl"))
    seen = set()
    for rec in recs:
        imgs = meta_images(rec)
        keys = [[p, e, s] for p, e in imgs for s in range(5)]
        if not keys:
            continue
        rows = [[apicheck._census(imgs[(p, e)]), s in imgs[(p, e)]["late_residency"]] for p, e, s in keys]
        (want,) = apicheck.decide([dict(cbs=[], releases=[], residency=rows)])
        (got,) = apicheck.decide([dict(cbs=[], releases=[], recording=str(rec), residency_at=keys)])
        assert got["residency"] == want["residency"], rec
        seen |= {w[0] for w in got["residency"]}
    assert seen == {"complete", "late", "unhooked", "incomplete", "no-census"}


@pytest.mark.corpus
def test_out_recordings_corpus(bins):
    """L7: compare Lean vs Python readers on any local recordings under out/ (corpus-only)."""
    if not OUT.is_dir():
        pytest.skip("no local out/ directory")
    ev_recs = sorted(str(p)[:-len(".events.jsonl")] for p in OUT.rglob("*.events.jsonl"))
    if ev_recs:
        same_as_python(bins, ev_recs)
        same_obs(bins, ev_recs)
    all_recs = sorted(p for p in OUT.rglob("*.jsonl") if p.name.count(".") == 1)
    if all_recs:
        for cmd, py in (("launches", py_launches), ("sigs", py_sigs)):
            r = subprocess.run([str(bins / "recread"), cmd, *map(str, all_recs)],
                               capture_output=True, text=True, timeout=1800)
            got = {x["recording"]: x.get(cmd, "error") for x in map(json.loads, r.stdout.splitlines())}
            for rec in all_recs:
                assert got[str(rec)] == py(rec), rec
