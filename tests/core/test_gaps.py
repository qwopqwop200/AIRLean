"""Gaps in a recording: lines lost without a note
are found by the dispatch `seq` and event `n` counters, no ordering verdict is drawn across a gap
in the events, chaining does not cross a missing dispatch, and operations dropped for "no
commit" in a process that may have been cut are counted. Property: any truncation or corruption
of a small recording gives exit 4 or a coverage note, and a CONFIRMED/DEFINITE may disappear only
with such a note, never appear."""
import contextlib
import functools
import io
import json
import tempfile
import warnings
from pathlib import Path

import pytest
from hypothesis import HealthCheck, given, settings
from hypothesis import strategies as st

from airlean import cli, hazard
from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, BufferBinding, Dispatch, load_jsonl
from airlean.errors import FINDINGS, TOOL, UNTRUSTED
from airlean.record.reader import gaps, missing, runs

PID, EPOCH = 7, 5


# --------------------------------------------------------------------------- a small recording

def recording() -> dict:
    """File suffix -> lines of a recording (each binding a valid zero snapshot) with three bugs
    the GPU-free pipeline reports (with `definite_races`): a race in a concurrent encoder (seq 0, 1), a launch over the thread limit
    (seq 2, DEFINITE) whose command buffer fails with a page fault, and a later dispatch on its
    buffer (seq 3), which makes the gpu-error CONFIRMED."""
    ev, ds = [], []

    def e(**kw):
        ev.append(dict(kw, n=len(ev), pid=PID, epoch=EPOCH))

    def dispatch(enc, cb, kernel, bufs, tpt=4):
        seq = len(ds)
        ds.append(Dispatch(kernel=kernel, seq=seq, command_buffer=cb, pid=PID, epoch=EPOCH,
                           origin=f"rec:pid={PID}", grid=(4, 1, 1), threads_per_threadgroup=(tpt, 1, 1),
                           buffers=[BufferBinding(index=i, length=64, buffer_id=b, alloc_length=64,
                                                  data=bytes(64), data_valid=True)
                                    for i, b in enumerate(bufs)]))
        e(ev="dispatch", seq=seq, enc=enc, cb=cb, bufs=[[b, "XYZ".index(b) + 1] for b in bufs],
          pso={"max_threads": 1024, "exec_width": 32, "static_tg": 0})

    for uid, b in enumerate("XYZ", 1):
        e(ev="buffer", buf=b, uid=uid, len=64, storage=0, heap=False, hazard="untracked")
    e(ev="cb", cb=1, q=100, unretained=1)
    e(ev="enc", enc=10, cb=1, kind="compute", concurrent=True)
    dispatch(10, 1, "writer", ["X"])
    dispatch(10, 1, "reader", ["X", "Y"])
    e(ev="end", enc=10, cb=1)
    e(ev="commit", cb=1)
    e(ev="complete", cb=1, status=4)
    for cb, kernel, tpt, status in ((2, "big", 2048, 5), (3, "after", 4, 4)):
        e(ev="cb", cb=cb, q=100, unretained=1)
        e(ev="enc", enc=10 * cb, cb=cb, kind="compute", concurrent=False)
        dispatch(10 * cb, cb, kernel, ["Z"], tpt)
        e(ev="end", enc=10 * cb, cb=cb)
        e(ev="commit", cb=cb)
        e(ev="complete", cb=cb, status=status, **({"code": 3, "error": "page fault"} if status == 5 else {}))
    meta = [dict(phase="start", pid=PID, epoch=EPOCH, dispatches=0, format="airlean-recording",
                 format_version="1.2", requires=["snapshot-validity"]),
            dict(phase="exit", pid=PID, epoch=EPOCH, dispatches=len(ds))]
    return {"": [d.to_json() for d in ds], ".events.jsonl": [json.dumps(x) for x in ev],
            ".meta.jsonl": [json.dumps(m) for m in meta]}


def write(rec: Path, files: dict) -> Path:
    for suffix, text in files.items():
        Path(str(rec) + suffix).write_text(text if isinstance(text, str) else
                                           "".join(x + "\n" for x in text))
    return rec


@contextlib.contextmanager
def definite_races():
    """Every candidate pair conflicts exactly at byte 0 (a buffer-level trace has no access
    sets); the dispatches' snapshots hold the bytes before them (Lean reads them there)."""
    from airlean.tools import doctor
    with pytest.MonkeyPatch.context() as mp:
        mp.setattr(doctor, "current_build", lambda: ("Apple9", "27.2", "26B123", "Apple M4 Pro"))
        mp.setattr(hazard.races, "decide", lambda *a, **k: hazard.Verdict(
            DEFINITE, "write/read", [(0, 4)], directions=["RAW"],
            witness=[[0, 1, 0, 1, 0, 0, True, True, 1, 1, 0, 0, 0, 1, 0, 1, 0]]))
        yield


def analyze(rec: Path) -> tuple:
    """(exit code, {finding identity: tier} at CONFIRMED/DEFINITE, coverage notes) of
    `airlean analyze --no-gpu --no-sem` (None, None for a run that ended before its report). A
    finding is named by its kind and dispatches (seq) or command buffer."""
    js = rec.with_suffix(".out.json")
    js.unlink(missing_ok=True)
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()), \
            warnings.catch_warnings():
        warnings.simplefilter("ignore")
        code = cli.main(["analyze", str(rec), "--no-gpu", "--no-sem", "--json", str(js)])
    if not js.exists():
        return code, None, None
    doc = json.loads(js.read_text())
    bugs = {(f["kind"], *(f["details"].get(k) for k in ("seq", "seq_a", "seq_b", "cb"))):
            f["tier"] for f in doc["findings"] if f["tier"] in (CONFIRMED, DEFINITE)}
    return code, bugs, doc["coverage"]["recording"]


def test_the_recording_shows_its_bugs(tmp_path):
    with definite_races():
        code, bugs, notes = analyze(write(tmp_path / "r.jsonl", recording()))
    assert code == FINDINGS and notes == []
    assert bugs == {("dispatch-race", None, 0, 1, None): DEFINITE,
                    ("launch-limit", 2, None, None, None): DEFINITE,
                    ("gpu-error", None, None, None, 2): CONFIRMED}


# --------------------------------------------------------------------------- the counters

def test_missing_and_runs():
    assert missing([2, 3, 6, 9]) == [(4, 5), (7, 8)]
    assert missing([2, 3], lo=0, hi=6) == [(0, 1), (4, 5)]
    assert missing([], lo=0, hi=3) == [(0, 2)] and missing([]) == []
    assert runs([1, 2, 3, 5, 7, 8]) == [(1, 3), (5, 5), (7, 8)]


def _drop(files, suffix, *idx):
    return {**files, suffix: [x for i, x in enumerate(files[suffix]) if i not in idx]}


def test_recording_gaps(tmp_path):
    rec = tmp_path / "r.jsonl"
    f = recording()
    ds = lambda: load_jsonl(str(rec))  # noqa: E731
    write(rec, f)
    assert gaps(rec, ds()) == []
    write(rec, _drop(f, "", 1))                       # inside
    assert gaps(rec, ds()) == [
        "1 dispatch line(s) of process 7 (epoch 5) are missing (seq 1); those dispatches were not analysed"]
    write(rec, _drop(f, "", 0, 3))                    # before the first (start line) and after the last (exit line)
    assert "2 dispatch line(s) of process 7 (epoch 5) are missing (seq 0, 3)" in gaps(rec, ds())[0]
    # lines the recorder said it could not write: one reason (write_failures), not a gap
    note = json.dumps(dict(phase="note", what="write-failed", file="dispatches", pid=PID, epoch=EPOCH, seq=1))
    write(rec, {**_drop(f, "", 1), ".meta.jsonl": f[".meta.jsonl"] + [note]})
    assert gaps(rec, ds()) == ["the recorder could not write 1 line(s) of the dispatches file (seq 1); "
                               "the recording is incomplete"]
    # GPU work the recorder saw but did not record (Metal 4); recorded launches it could not
    # analyse (linked functions) are counted in the coverage block instead
    start, end = f[".meta.jsonl"][0], json.loads(f[".meta.jsonl"][1])
    m4 = "MTL4CommandQueue (Metal 4 dispatches are not recorded)"
    end["unsupported"] = ["compute pipeline with linkedFunctions", m4]
    write(rec, {**f, ".meta.jsonl": [start, json.dumps(end)]})
    assert gaps(rec, ds()) == ["the program used GPU features the recorder does not record, so that "
                               f"GPU work was not recorded: {m4}"]
    # a dispatch recorded after the exit line was written (another thread, while the image ended)
    write(rec, {**f, ".meta.jsonl": [start, json.dumps(dict(json.loads(f[".meta.jsonl"][1]), dispatches=3))]})
    assert gaps(rec, ds()) == ["1 dispatch line(s) of process 7 (epoch 5) come after its exit line "
                               "(seq 3); they may not have run as recorded"]
    # no exit line: the last dispatches may be missing unseen; not after an exec of the same pid
    write(rec, _drop(f, ".meta.jsonl", 1))
    assert gaps(rec, ds()) == [
        "process 7 (epoch 5) has no exit line (it crashed, was killed or its recording was cut): "
        "dispatches after seq 3 may be missing"]
    # (a recorder before format 1.2 wrote no exec line)
    old = json.dumps(dict(json.loads(f[".meta.jsonl"][0]), format_version="1.1", requires=[]))
    later = [json.dumps(dict(phase=ph, pid=PID, epoch=EPOCH + 1, dispatches=0)) for ph in ("start", "exit")]
    write(rec, {".meta.jsonl": [old] + later})
    assert gaps(rec, ds()) == []
    # every process writes a start line first: a meta file without one was cut
    write(rec, {"": f[""], ".meta.jsonl": f[".meta.jsonl"][1:]})
    assert gaps(rec, ds())[0] == ("the meta file has no start line (it was cut or damaged): lost "
                                  "lines cannot all be found")
    # a hand-made recording without a meta file: only gaps between its dispatches
    Path(str(rec) + ".meta.jsonl").unlink()
    write(rec, {"": f[""][1:3]})
    assert gaps(rec, ds()) == []


def _notes(rec):
    out: list = []
    fs = hazard.check_recording(rec, sem=False, gpu=False, notes=out)
    return fs, out


def test_no_ordering_verdict_across_an_events_gap(tmp_path):
    f = recording()
    with definite_races():
        rec = write(tmp_path / "r.jsonl", _drop(f, ".events.jsonl", 9))    # cb 1's "complete"
        fs, notes = _notes(rec)
    (race,) = [x for x in fs if x.kind == "dispatch-race" and x.details["seq_a"] == 0]
    assert race.tier == SUSPECT and race.details["events_gap"] == "9"
    assert "no ordering verdict across them" in race.message
    assert notes == [("1 events line(s) of process 7 (epoch 5) are missing (n 9); its dispatch "
                      "races are capped at SUSPECT", True)]
    # counted from 0 in an image with a start line
    rec = write(tmp_path / "r.jsonl", _drop(f, ".events.jsonl", 0))
    assert _notes(rec)[1][0][0].startswith("1 events line(s) of process 7 (epoch 5) are missing (n 0)")


def test_events_and_dispatch_lines_are_matched(tmp_path):
    f = recording()
    rec = write(tmp_path / "r.jsonl", {**f, "": f[""][:3]})              # dispatch file cut
    assert ("the events of process 7 (epoch 5) name 1 dispatch(es) whose lines are missing (seq 3); "
            "they were not analysed", True) in _notes(rec)[1]
    rec = write(tmp_path / "r.jsonl", {**f, ".events.jsonl": f[".events.jsonl"][:16]})   # cut after cb 2
    assert _notes(rec)[1] == [("1 dispatch(es) of process 7 (epoch 5) have no events (seq 3); they "
                               "were not checked against other GPU operations", True)]
    # a Metal 4 dispatch writes no events on purpose (interpose.m "Metal 4"): not a loss
    m4 = f[""][:3] + [f[""][3].replace(f'"rec:pid={PID}"', f'"rec:pid={PID} mtl4"')]
    rec = write(tmp_path / "r.jsonl", {**f, "": m4, ".events.jsonl": f[".events.jsonl"][:16]})
    assert _notes(rec)[1] == [("1 Metal 4 dispatch(es) of process 7 (epoch 5) (seq 3) were not "
                               "checked against other GPU operations: Metal 4 ordering is not "
                               "modelled", False)]


@pytest.mark.parametrize("exit_line", [True, False])
def test_uncommitted_operations_are_counted(tmp_path, exit_line):
    f = recording()
    ev = [x for x in f[".events.jsonl"] if '"commit", "cb": 1' not in x]
    ev = [json.dumps(dict(json.loads(x), n=i)) for i, x in enumerate(ev)]
    meta = f[".meta.jsonl"] if exit_line else f[".meta.jsonl"][:1]
    rec = write(tmp_path / "r.jsonl", {**f, ".events.jsonl": ev, ".meta.jsonl": meta})
    (note,) = _notes(rec)[1]
    assert note[0].startswith("2 GPU operation(s) of process 7 (epoch 5) in command buffers never "
                              "committed were not checked (dispatch seq 0-1)")
    assert note[1] == (not exit_line) and ("may have run" in note[0]) == (not exit_line)


def test_corrupt_events_line_is_a_tool_error(tmp_path):
    f = recording()
    ev = list(f[".events.jsonl"])
    ev[5] = ev[5][:20]
    assert analyze(write(tmp_path / "r.jsonl", {**f, ".events.jsonl": ev}))[0] == TOOL


def test_gap_notes_make_the_run_untrusted(tmp_path, capsys):
    rec = write(tmp_path / "r.jsonl", _drop(recording(), "", 3))
    assert cli.main(["analyze", str(rec), "--no-gpu", "--no-sem", "--no-hazard"]) == UNTRUSTED
    out, err = capsys.readouterr()
    assert "  recording: 1 dispatch line(s) of process 7 (epoch 5) are missing (seq 3)" in out
    assert "run not trustworthy: 1 dispatch line(s)" in err
    code, _bugs, notes = analyze(rec)       # with the ordering checker: its note as well
    assert code == FINDINGS and len(notes) == 2 and all("seq 3" in n for n in notes)


def test_chaining_does_not_cross_a_missing_dispatch(monkeypatch):
    """gpucheck feeds a dispatch the bytes an earlier replay of its command buffer produced; a
    missing dispatch between them may have written that buffer, so the input is not exact."""
    from airlean.gpu import check as gpucheck
    from airlean.gpu.runner import GpuResult

    def d(seq, valid):
        return Dispatch(kernel="k", library_kind="source", source="//", seq=seq, command_buffer=1,
                        pid=PID, epoch=EPOCH, buffers=[BufferBinding(
                            index=0, length=8, buffer_id="B", data=b"\1" * 8, data_valid=valid)])
    monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", lambda d, **kw: GpuResult(
        buffers_out={b.index: b"\7" * b.length for b in d.buffers}))
    from airlean.hazard import Op, Trace
    for later, exact in ((1, True), (2, False)):
        events = {(PID, EPOCH): Trace(PID, EPOCH, ops=[Op(n, PID, 0, 1, "dispatch", seq=s)
                                                       for n, s in enumerate(range(later + 1))])}
        res = gpucheck.check_dispatches([d(0, True), d(later, False)], validate=False, workers=1,
                                        events=events)
        assert res[1].inputs_exact is exact


# --------------------------------------------------------------------------- property

FILES = ("", ".events.jsonl", ".meta.jsonl")
mutation = st.tuples(st.sampled_from(FILES), st.sampled_from(("cut", "drop", "garble")),
                     st.integers(0, 1 << 16), st.integers(0, 1 << 16))


def mutate(files: dict, m) -> dict:
    """cut: the file ends at some byte; drop: a line is gone; garble: a line is replaced by a
    strict prefix of itself (a torn write)."""
    suffix, op, i, j = m
    text = "".join(x + "\n" for x in files[suffix]) if isinstance(files[suffix], list) else files[suffix]
    if op == "cut":
        return {**files, suffix: text[:i % (len(text) + 1)]}
    lines = text.splitlines()
    if not lines:
        return files
    k = i % len(lines)
    lines[k:k + 1] = [] if op == "drop" else [lines[k][:j % max(len(lines[k]), 1)]]
    return {**files, suffix: "".join(x + "\n" for x in lines)}


@settings(max_examples=50, deadline=None, database=None, suppress_health_check=[HealthCheck.too_slow])
@given(st.lists(mutation, min_size=1, max_size=3))
def test_truncation_or_corruption_never_passes_silently(ms):
    check_mutations(ms)


@functools.cache
def _unmutated() -> tuple:
    """The CONFIRMED/DEFINITE findings of the intact recording, computed once."""
    with tempfile.TemporaryDirectory() as tmp, definite_races():
        return tuple(analyze(write(Path(tmp) / "r.jsonl", recording()))[1].items())


def check_mutations(ms):
    want = dict(_unmutated())
    with tempfile.TemporaryDirectory() as tmp, definite_races():
        rec = Path(tmp) / "r.jsonl"
        files = recording()
        for m in ms:
            files = mutate(files, m)
        code, got, notes = analyze(write(rec, files))
    if code == TOOL:
        return
    assert got is not None
    assert set(got.items()) <= set(want.items()), "a CONFIRMED/DEFINITE appeared"
    if got != want:
        assert notes, f"a CONFIRMED/DEFINITE disappeared without a note: {sorted(set(want) - set(got))}"


# --------------------------------------------------------------------------- V61b-xs: synthetic CB-error / eviction & binary sidecar fuzz

def test_synthetic_cb_error_and_eviction_trace_cpu_ci(tmp_path):
    """CPU-CI synthetic trace covering MTLCommandBufferStatusError (status=5) and buffer eviction
    (non-resident use after residency end): verifies deterministic findings without GPU."""
    rec = tmp_path / "evict.jsonl"
    ev = []

    def e(**kw):
        ev.append(dict(kw, n=len(ev), pid=PID, epoch=EPOCH))

    ds = [
        Dispatch(kernel="k_err", seq=0, command_buffer=1, pid=PID, epoch=EPOCH, origin=f"rec:pid={PID}",
                 grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
                 buffers=[BufferBinding(index=0, length=64, buffer_id="A", alloc_length=64,
                                        data=bytes(64), data_valid=True)]),
        Dispatch(kernel="k_after", seq=1, command_buffer=2, pid=PID, epoch=EPOCH, origin=f"rec:pid={PID}",
                 grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
                 buffers=[BufferBinding(index=0, length=64, buffer_id="A", alloc_length=64,
                                        data=bytes(64), data_valid=True)]),
    ]
    e(ev="buffer", buf="A", uid=1, len=64, storage=0, heap=False, hazard="untracked")
    e(ev="cb", cb=1, q=100, unretained=1)
    e(ev="enc", enc=10, cb=1, kind="compute", concurrent=False)
    e(ev="dispatch", seq=0, enc=10, cb=1, bufs=[["A", 1]],
      pso={"max_threads": 1024, "exec_width": 32, "static_tg": 0})
    e(ev="end", enc=10, cb=1)
    e(ev="commit", cb=1)
    e(ev="complete", cb=1, status=5, code=3, error="GPU page fault (synthetic)")
    # Buffer A freed/evicted while unretained CB 2 is still in flight
    e(ev="cb", cb=2, q=100, unretained=1)
    e(ev="enc", enc=20, cb=2, kind="compute", concurrent=False)
    e(ev="dispatch", seq=1, enc=20, cb=2, bufs=[["A", 1]],
      pso={"max_threads": 1024, "exec_width": 32, "static_tg": 0})
    e(ev="end", enc=20, cb=2)
    e(ev="commit", cb=2)
    e(ev="release", uid=1, how="free", pending=[[2, 2, True]])
    e(ev="complete", cb=2, status=4)
    meta = [
        dict(phase="start", pid=PID, epoch=EPOCH, dispatches=0, format="airlean-recording",
             format_version="1.2", requires=["snapshot-validity"]),
        dict(phase="exit", pid=PID, epoch=EPOCH, dispatches=len(ds)),
    ]
    files = {"": [d.to_json() for d in ds], ".events.jsonl": [json.dumps(x) for x in ev],
             ".meta.jsonl": [json.dumps(m) for m in meta]}
    code, bugs, notes = analyze(write(rec, files))
    assert code == FINDINGS and notes == []
    assert any(k[0] == "gpu-error" for k in bugs), bugs
    doc = json.loads(rec.with_suffix(".out.json").read_text())
    assert any(f["kind"] == "use-after-free" for f in doc["findings"]), doc["findings"]


@settings(max_examples=25, deadline=None, database=None, suppress_health_check=[HealthCheck.too_slow])
@given(
    sidecar=st.sampled_from((".gpu.jsonl", ".blobs", ".after.jsonl")),
    payload=st.binary(min_size=1, max_size=128),
)
def test_binary_sidecar_corruption_never_crashes_or_fabricates(sidecar, payload):
    """Binary garbage / NUL bytes / non-UTF8 in `.gpu.jsonl`, `.blobs`, or `.after.jsonl`
    never causes an unhandled exception or fabricates a CONFIRMED/DEFINITE finding."""
    want = dict(_unmutated())
    with tempfile.TemporaryDirectory() as tmp, definite_races():
        rec = write(Path(tmp) / "r.jsonl", recording())
        Path(str(rec) + sidecar).write_bytes(payload)
        code, got, _notes = analyze(rec)
    if code == TOOL:
        return
    assert got is not None
    assert set(got.items()) <= set(want.items()), f"fabricated finding from {sidecar}: {got}"
