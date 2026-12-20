"""The recording validator (airlean/record/validate.py)."""
import base64
import json
import tempfile
from pathlib import Path

import pytest
from hypothesis import HealthCheck, given, settings
from hypothesis import strategies as st
from test_gaps import EPOCH, FILES, PID, analyze, definite_races, mutate, mutation, recording, write

from airlean import cli
from airlean.dispatch import BufferBinding, Dispatch
from airlean.errors import OK, TOOL, UNTRUSTED, ToolError
from airlean.record.validate import MAX_BYTES, MAX_STR, validate


def b64(n: int) -> str:
    return base64.b64encode(bytes(n)).decode()


def edit(files: dict, suffix: str, i: int, fn) -> dict:
    """`files` with line i of the file `suffix` changed by fn(obj) (in place)."""
    lines = list(files[suffix])
    obj = json.loads(lines[i])
    fn(obj)
    lines[i] = json.dumps(obj)
    return {**files, suffix: lines}


def binding(**kw):
    return lambda d: d["buffers"][0].update(kw)


@pytest.mark.parametrize("fn, problem", [
    (lambda d: d.update(kernel=5), "kernel is not a name"),
    (lambda d: d.update(kernel="k" * (MAX_STR + 1)), "kernel is not a name"),
    (lambda d: d.update(grid="1,1,1"), "grid '1,1,1' is not 3 sizes below 2^64"),
    (lambda d: d.update(grid=[1, -1, 1]), "grid [1, -1, 1] is not 3 sizes"),
    (lambda d: d.update(threads_per_threadgroup=[1 << 64, 1, 1]), "threads_per_threadgroup"),
    (lambda d: d.update(dispatch_kind="mesh"), "dispatch_kind 'mesh'"),
    (lambda d: d.update(library_kind="x"), "library_kind 'x'"),
    (lambda d: d.update(seq=-1), "seq -1 is not a non-negative integer"),
    (lambda d: d.update(threadgroup_memory={"0": -1}), "threadgroup_memory"),
    (binding(data_valid="yes"), "buffers[0]: data_valid 'yes' is not true or false"),
    (binding(offset=8), "buffers[0]: offset 8 + length 64 exceed alloc_length 64"),
    (binding(data=b64(65)), "buffers[0]: 65 snapshot bytes for length 64"),
    (binding(data="!!!!"), "buffers[0]: data is not base64"),
    (binding(offset=4, length=60, data=b64(60), data_before=b64(8)), "buffers[0]: 8 data_before bytes for offset 4"),
    (binding(length=MAX_BYTES + 1, alloc_length=None), f"length {MAX_BYTES + 1} is not a byte count"),
    (binding(extent=[0, 128]), "buffers[0]: extent [0, 128] is not a byte range within the allocation"),
    (binding(index="0"), "buffers[0]: index '0' is not a buffer index"),
    (lambda d: d["buffers"].append(dict(d["buffers"][0])), "two buffers at index 0"),
    (lambda d: d.update(bytes_args=[{"index": 0, "data": b64(4)}],
                        pointer_fixups=[{"in": "bytes", "index": 0, "offset": 0, "target": "X",
                                         "target_offset": 0}]),
     "pointer_fixups[0]"),
    (binding(resident=123), "buffers[0]: resident 123 is not a string"),
    (lambda d: d.update(textures=[{"index": -1}]), "textures[0] is not an object with a valid texture index"),
    (lambda d: d.update(textures=[{"index": 0, "width": -4}]), "textures[0]: width -4 is not a non-negative integer"),
    (lambda d: d.update(samplers="bad"), "samplers is not a list"),
    (lambda d: d.update(function_tables=[{"index": 0, "size": 1, "entries": [123]}]), "function_tables[0]"),
    (lambda d: d.update(preloaded_libraries=["bad"]), "preloaded_libraries is not a list of objects"),
    (lambda d: d.update(nil_buffers=[-1]), "nil_buffers is not a list of buffer indices"),
    (lambda d: d.update(indirect_args={"buffer": "b0", "offset": -1}), "indirect_args"),
])
def test_dispatch_line_problems(tmp_path, fn, problem):
    r = validate(write(tmp_path / "r.jsonl", edit(recording(), "", 1, fn)))
    assert r.exit_code() == TOOL and r.n_problems == 1
    assert r.problems[0].startswith(f"{tmp_path / 'r.jsonl'}:2: ") and problem in r.problems[0]


def test_unknown_fields_are_not_problems(tmp_path):
    f = edit(recording(), "", 1, lambda d: d.update(new_field=[1], buffers=[{**d["buffers"][0], "x": 1}]))
    assert validate(write(tmp_path / "r.jsonl", f)).exit_code() == OK


@pytest.mark.parametrize("suffix, i, fn, problem", [
    (".meta.jsonl", 0, lambda m: m.update(dispatches="0"), ".meta.jsonl:1: start line: dispatches '0'"),
    (".events.jsonl", 3, lambda e: e.update(n="3"), ".events.jsonl:4: an event needs"),
    (".events.jsonl", 3, lambda e: e.update(n=2), ".events.jsonl:4: a second event n 2 of process 7"),
    ("", 1, lambda d: d.update(seq=0), "r.jsonl:2: a second dispatch line seq 0 of process 7"),
])
def test_other_problems(tmp_path, suffix, i, fn, problem):
    r = validate(write(tmp_path / "r.jsonl", edit(recording(), suffix, i, fn)))
    assert r.exit_code() == TOOL and any(problem in p for p in r.problems), r.problems


def test_meta_and_after_lines(tmp_path):
    f = recording()
    meta = f[".meta.jsonl"] + [json.dumps(m) for m in (
        dict(phase="library", path="/x.metallib", size=1, sha256="nothex", pid=PID, epoch=EPOCH),
        dict(phase="extent", buffer="X", nbytes=4, seq_lo=3, seq_hi=1, pid=PID, epoch=EPOCH),
        dict(phase="newer-minor-phase", anything=[1], pid=PID, epoch=EPOCH))]
    after = [json.dumps(dict(seq=0, index=0, data=b64(65), status=4, pid=PID, epoch=EPOCH)),
             json.dumps(dict(seq=0, index=0, data=b64(64), status=4, pid=PID, epoch=EPOCH))]
    r = validate(write(tmp_path / "r.jsonl", {**f, ".meta.jsonl": meta, ".after.jsonl": after}))
    assert [p.split(".jsonl", 1)[1] for p in r.problems] == [
        ".meta.jsonl:3: library line: sha256 'nothex' is not valid",
        ".meta.jsonl:4: extent line: seq_lo is above seq_hi",
        ".after.jsonl:1: 65 bytes after completion for a binding of length 64"]


def test_exit_codes(tmp_path):
    f = recording()
    rec = tmp_path / "r.jsonl"
    assert validate(write(rec, f)).exit_code() == OK
    r = validate(write(rec, {**f, "": f[""][:1] + f[""][2:]}))             # a lost dispatch line
    assert r.exit_code() == UNTRUSTED and r.gaps[0].startswith("1 dispatch line(s) of process 7")
    r = validate(write(rec, {**f, "": f[""][:1] + ["{x"] + f[""][2:]}))     # a corrupt one
    assert r.exit_code() == TOOL and len(r.problems) == 1
    assert r.problems[0].startswith(f"corrupt recording: {rec}:2: not JSON")
    r = validate(write(rec, {**f, ".events.jsonl": f[".events.jsonl"] + ['{"ev": "cb", "n"']}))
    assert r.exit_code() == UNTRUSTED and len(r.gaps) == 1
    assert r.gaps[0].startswith(f"{rec}.events.jsonl:23: torn last line dropped")
    with pytest.raises(ToolError, match="no recording"):
        validate(tmp_path / "missing.jsonl")


def test_validity_provenance(tmp_path):
    """Why each binding's snapshot is or is not exact."""
    def line(pid, epoch, bindings, fmt=1):
        d = Dispatch(kernel="k", pid=pid, epoch=epoch, buffers=[
            BufferBinding(i, 8, buffer_id=f"b{i}", alloc_length=8, data=data, data_valid=valid)
            for i, (data, valid) in enumerate(bindings)])
        return json.dumps({**json.loads(d.to_json()), **({"fmt": fmt} if fmt else {})})
    full, part = bytes(8), bytes(4)
    lines = [line(1, 5, [(full, True), (part, True), (None, False), (full, False), (full, True)]),
             line(2, 0, [(full, True)]), line(3, 0, [(full, True)]), line(4, 0, [(full, True)], fmt=None)]
    meta = [dict(phase="start", pid=1, epoch=5, format_version="1.2", requires=["snapshot-validity"]),
            dict(phase="invalid", pid=1, epoch=5, seq=0, buffer="b4"),
            dict(phase="start", pid=2, format_version="1.1")]
    rec = write(tmp_path / "r.jsonl", {"": lines, ".meta.jsonl": [json.dumps(m) for m in meta]})
    assert validate(rec).validity == {"exact": 2, "window": 1, "not captured": 1, "stale when encoded": 1,
                                      "changed before commit": 1, "older recorder": 1, "no start line": 1}


def test_gpu_snapshot_provenance_and_bounds(tmp_path):
    """GPU-side snapshots (format 1.3): marked bindings are exact or windows from their GPU line,
    or "GPU copy missing"; a GPU line past the buffer's allocation or not base64 is a problem."""
    from test_recording import _gpu_rec
    raw = bytes(16)
    r = validate(_gpu_rec(tmp_path, [(0, raw, 4), (8, raw[:4], 4)], [(0, 0), (1, 8), (2, 4)]))
    assert (r.problems, r.validity) == ([], {"exact (GPU)": 2, "window (GPU)": 1})
    r = validate(_gpu_rec(tmp_path, [(0, raw, 5)], [(0, 0)]))
    assert (r.problems, r.validity) == ([], {"GPU copy missing": 1})
    r = validate(_gpu_rec(tmp_path, [(0, raw, 4)], [(0, 0)], unordered=[2]))
    assert (r.problems, r.validity) == ([], {"GPU copy unordered": 1})
    assert "not a list of seqs" in validate(_gpu_rec(tmp_path, [(0, raw, 4)], [(0, 0)], unordered=[-2])).problems[0]
    assert "beyond alloc_length 16" in validate(_gpu_rec(tmp_path, [(8, raw, 4)], [(0, 0)])).problems[0]
    p = _gpu_rec(tmp_path, [(0, raw, 4)], [(0, 0)])
    Path(str(p) + ".gpu.jsonl").write_text('{"seq": 0, "pid": 1, "buffer": "0xa", "start": 0, "status": 4, "data": "@@"}\n')
    assert validate(p).problems[0].endswith("r.jsonl.gpu.jsonl:1: data is not base64")


@pytest.mark.parametrize("version, validity", [("v1.2", {"exact": 5, "stale when encoded": 1}),
                                               ("v1.3", {"exact": 5, "exact (GPU)": 1}),
                                               ("v2.0", {"exact": 5, "exact (GPU)": 1})])
def test_corpus_is_valid(tmp_path, version, validity):
    from test_recording import corpus
    r = validate(corpus(tmp_path, version))
    assert (r.exit_code(), r.problems, r.gaps) == (OK, [], [])
    assert r.validity == validity and "is gone" in r.notes[0]


# --------------------------------------------------------------------------- airlean rec

def test_rec_info(tmp_path, capsys):
    from test_recording import corpus
    rec = corpus(tmp_path, "v1.2")
    assert cli.main(["rec", "info", str(rec)]) == OK
    out = capsys.readouterr().out
    for line in ("format: 1.2 (requires snapshot-validity, 2 image(s))", "processes: 1 (2 image(s))",
                 "3 dispatch(es), ended", "dispatches: 4, 4 kernel(s)", "custom_kernel_twice_float_float",
                 "snapshots: 6 binding(s), 5 exact (83%)", "1  stale when encoded",
                 "libraries: 1\n  /corpus/site-packages/mlx/lib/mlx.metallib (204.2 MiB)",
                 "is gone", "validate: clean"):
        assert line in out, line
    assert "size: " in out and "dispatches 59.3 KiB" in out


def test_rec_validate_exit_codes(tmp_path, capsys):
    f = recording()
    rec = tmp_path / "r.jsonl"
    assert cli.main(["rec", "validate", str(write(rec, f))]) == OK
    assert capsys.readouterr().out.endswith(f"{rec}: valid (4 dispatch lines checked)\n")
    assert cli.main(["rec", "validate", str(write(rec, {**f, "": f[""][:3]}))]) == UNTRUSTED
    assert "gap: 1 dispatch line(s) of process 7 (epoch 5) are missing (seq 3)" in capsys.readouterr().out
    assert cli.main(["rec", "validate", str(write(rec, edit(f, "", 0, binding(offset=8))))]) == TOOL
    out = capsys.readouterr().out
    assert f"problem: {rec}:1: buffers[0]: offset 8 + length 64 exceed alloc_length 64" in out
    assert f"{rec}: corrupt, 1 problem(s)" in out
    assert cli.main(["rec", "info", str(rec)]) == OK      # describes it anyway
    assert "validate: 1 problem(s)" in capsys.readouterr().out


def caught(ms) -> None:
    """`rec validate` flags whatever `analyze` flags after the mutations `ms` of test_gaps:
    exit 4 alike, and every coverage note of analyze is a gap or a note of
    validate. So a CONFIRMED/DEFINITE that the mutations remove (which analyze explains by a
    note, test_gaps) is never behind a silent `rec validate`."""
    with tempfile.TemporaryDirectory() as tmp, definite_races():
        rec = Path(tmp) / "r.jsonl"
        files = recording()
        for m in ms:
            files = mutate(files, m)
        code, _bugs, notes = analyze(write(rec, files))
        r = validate(rec)
    assert (r.exit_code() == TOOL) == (code == TOOL), (ms, r.problems)
    if code != TOOL:
        assert set(notes) <= set(r.gaps + r.notes), (ms, notes, r.gaps, r.notes)


@pytest.mark.parametrize("suffix", FILES)
def test_validate_catches_every_lost_or_torn_line(suffix):
    for i in range(len(recording()[suffix])):
        for op in ("drop", "garble"):
            caught([(suffix, op, i, 7)])


@settings(max_examples=25, deadline=None, database=None, suppress_health_check=[HealthCheck.too_slow])
@given(st.lists(mutation, min_size=1, max_size=3))
def test_validate_catches_the_m0_28_corruptions(ms):
    caught(ms)


def test_blob_references_are_checked(tmp_path):
    """Format 2: every blob id a line names is a record of the store, of the length it gives."""
    from test_recording import _blob_rec
    p = _blob_rec(tmp_path, bytes(range(16)), 5, 6)
    r = validate(p)
    assert (r.problems, r.validity) == ([], {"exact": 1})
    line = json.loads(p.read_text())
    line["buffers"][0]["blob"]["len"] = 17
    p.write_text(json.dumps(line) + "\n")
    assert validate(p).problems == [f"{p}:1: buffers[0]: blob {line['buffers'][0]['blob']['id']} holds 16 "
                                    f"bytes, not 17", f"{p}:1: buffers[0]: blob ends at 17, beyond alloc_length 16"]
    Path(str(p) + ".blobs").write_bytes(b"")
    assert "is not in the blob store" in validate(p).problems[0]


def test_validate_commit_recheck_and_cb_checked(tmp_path):
    """Format 2.5 `start.commit_recheck` and `cb-checked` meta lines validate cleanly and catch bad types."""
    rec = tmp_path / "r.jsonl"
    rec.write_text("")
    meta = Path(str(rec) + ".meta.jsonl")
    meta.write_text(
        json.dumps({"phase": "start", "pid": 1, "epoch": 1, "format": "airlean-recording",
                    "format_version": "2.5", "commit_recheck": True, "dispatches": 0, "command_buffers": 1}) + "\n"
        + json.dumps({"phase": "cb-checked", "pid": 1, "epoch": 1, "cb": 42}) + "\n"
        + json.dumps({"phase": "exit", "pid": 1, "epoch": 1, "dispatches": 0, "command_buffers": 1}) + "\n"
    )
    r = validate(rec)
    assert r.problems == []

    meta.write_text(
        json.dumps({"phase": "start", "pid": 1, "epoch": 1, "commit_recheck": "yes"}) + "\n"
        + json.dumps({"phase": "cb-checked", "pid": 1, "epoch": 1, "cb": "bad"}) + "\n"
    )
    r2 = validate(rec)
    assert any("commit_recheck" in x for x in r2.problems)
    assert any("cb-checked line: cb" in x for x in r2.problems)


@settings(max_examples=25, deadline=None, database=None, suppress_health_check=[HealthCheck.too_slow])
@given(
    sidecar=st.sampled_from((".gpu.jsonl", ".blobs", ".after.jsonl")),
    payload=st.binary(min_size=1, max_size=128),
)
def test_validate_binary_safe_on_sidecars(sidecar, payload):
    """`validate()` handles arbitrary raw bytes in `.gpu.jsonl`, `.blobs`, and `.after.jsonl`
    without unhandled exceptions (returns a valid exit code in {OK, UNTRUSTED, TOOL})."""
    with tempfile.TemporaryDirectory() as tmp:
        rec = write(Path(tmp) / "r.jsonl", recording())
        Path(str(rec) + sidecar).write_bytes(payload)
        r = validate(rec)
        assert r.exit_code() in (OK, UNTRUSTED, TOOL)
