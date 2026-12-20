"""The recording reader (airlean/record/reader.py): one error policy for every file of a recording."""
import base64
import gzip
import json
import math
import re
import struct
import warnings
from pathlib import Path

import pytest

from airlean import cli
from airlean.dispatch import BufferBinding, Dispatch, load_jsonl, stored
from airlean.errors import TOOL, UNTRUSTED, ToolError
from airlean.gpu.diffexec import iter_recording
from airlean.hazard import _dispatch_index, load_traces, trace_notes
from airlean.record.reader import (
    FORMAT,
    FORMAT_VERSION,
    RecordingWarning,
    gaps,
    meta_images,
    read_after,
    read_dispatches,
    read_without_snapshots,
    write_failures,
)
from airlean.record.recorder import load_after, load_meta, marks

REG = Path(__file__).parents[1] / "fixtures" / "regress"


def _lines(n=3):
    return [Dispatch(kernel=f"k{i}", seq=i, buffers=[BufferBinding(0, 4, data=b"abcd")]).to_json()
            for i in range(n)]


def _rec(tmp_path, lines, meta=None, end="\n"):
    p = tmp_path / "r.jsonl"
    p.write_text("\n".join(lines) + end)
    if meta is not None:
        Path(str(p) + ".meta.jsonl").write_text("".join(json.dumps(m) + "\n" for m in meta))
    return p


def test_torn_last_line_is_dropped_with_a_note(tmp_path):
    lines = _lines()
    p = _rec(tmp_path, lines[:2] + [lines[2][:40]], end="")
    notes = []
    ds = load_jsonl(str(p), notes)
    assert [d.kernel for d in ds] == ["k0", "k1"]
    assert len(notes) == 1 and "r.jsonl:3: torn last line" in notes[0]
    with pytest.warns(RecordingWarning):        # without a notes list: a Python warning
        assert len(load_jsonl(str(p))) == 2


def test_read_without_snapshots_then_whole(tmp_path):
    """The hazard checker's reader: no snapshot bytes in memory, and any dispatch read again
    whole, with the validity and extents read_dispatches gives it."""
    ds = [Dispatch(kernel="k", seq=i, source="kernel void k() {}", buffers=[
        BufferBinding(0, 4, offset=4, buffer_id="0xa", alloc_length=8, data=bytes([i] * 4),
                      data_before=b"pre!", data_valid=True)]) for i in range(3)]
    meta = [{"phase": "start", "pid": 0, "requires": ["snapshot-validity"]},
            {"phase": "invalid", "pid": 0, "seq": 1, "buffer": "0xa"},
            {"phase": "extent", "pid": 0, "buffer": "0xa", "nbytes": 6, "seq_lo": 0, "seq_hi": 3}]
    p = _rec(tmp_path, ["  ", *(d.to_json() for d in ds)], meta=meta)
    want = read_dispatches(p)
    bare, full = read_without_snapshots(p)
    assert [b.data for d in bare for b in d.buffers] == [None] * 3
    assert all(b.data_before is None for d in bare for b in d.buffers)
    assert [d.to_json() for d in map(full, bare)] == [d.to_json() for d in want]
    assert [d.buffers[0].data_valid for d in want] == [True, False, True]
    assert want[0].buffers[0].extent == [0, 6]
    assert want[0].source is want[2].source          # one string for a repeated source


def test_snapshots_are_read_when_used(tmp_path, monkeypatch):
    """Reading a recording decodes no snapshot; a binding's bytes are read from the file
    when used (len() without reading), kept in a bounded cache, and refused when the file changed."""
    import pickle

    from airlean.record import reader as recording
    p = _rec(tmp_path, [Dispatch(kernel="k", seq=i, buffers=[
        BufferBinding(0, 8, offset=4, alloc_length=12, data=bytes([i]) * 8, data_before=b"pre!", data_valid=True)
        ]).to_json() for i in range(3)])
    monkeypatch.setattr(recording, "CACHE_BYTES", 16)
    recording._cache.clear()
    recording._cached[0] = 0
    ds = read_dispatches(p)
    assert all(isinstance(stored(b, f), recording.Blob) for d in ds for b in d.buffers for f in ("data", "data_before"))
    assert not recording._cache and all(b.exact() for d in ds for b in d.buffers)
    assert [(b.data, b.data_before) for d in ds for b in d.buffers] == [(bytes([i]) * 8, b"pre!") for i in range(3)]
    assert recording._cached[0] <= 16
    b = pickle.loads(pickle.dumps(ds[1].buffers[0]))   # what a worker process gets
    assert stored(b).n == 8 and b.data == bytes([1]) * 8
    p.write_text(p.read_text().replace("AQEB", "AgIC") + "\n")
    recording._cache.clear()
    with pytest.raises(ToolError, match="changed while it was read"):
        assert ds[0].buffers[0].data


@pytest.mark.parametrize("bad", ['{"kernel": "k", "se', "[1, 2]", '{"seq": 1}',
                                 pytest.param('{"a": ' + "[" * 10 ** 5 + "]" * 10 ** 5 + "}", id="deep")])
def test_corrupt_middle_line_is_a_tool_error(tmp_path, bad):
    lines = _lines()
    p = _rec(tmp_path, [lines[0], bad, lines[2]])
    with pytest.raises(ToolError, match=r"r\.jsonl:2"):
        load_jsonl(str(p))


def test_unknown_keys_are_kept_and_written_back(tmp_path):
    d = json.loads(_lines(1)[0])
    d["new_field"], d["buffers"][0]["new_buffer_field"] = [1, 2], "x"
    (got,) = load_jsonl(str(_rec(tmp_path, [json.dumps(d)])))
    assert got.extra == {"new_field": [1, 2]} and got.buffers[0].extra == {"new_buffer_field": "x"}
    assert json.loads(got.to_json()) == d


@pytest.mark.parametrize("start, msg", [
    ({"requires": ["timeline-v9"]}, "requires timeline-v9"),
    ({"format_version": "3.0"}, "format version 3.0 is newer"),
    ({"format": "something-else"}, "something-else"),
])
def test_unreadable_format_is_refused(tmp_path, start, msg):
    p = _rec(tmp_path, _lines(), meta=[{"phase": "start", "pid": 1, **start}])
    with pytest.raises(ToolError, match=msg):
        read_dispatches(p)
    with pytest.raises(ToolError, match=msg):
        load_meta(p)


def test_current_and_older_formats_are_read(tmp_path):
    major = int(FORMAT_VERSION.split(".")[0])
    for v in (FORMAT_VERSION, f"{major}.99", None):        # None: a v0 recording
        start = {"phase": "start", "pid": 1, "format": FORMAT, "format_version": v, "requires": []}
        assert len(read_dispatches(_rec(tmp_path, _lines(), meta=[start]))) == 3


def test_side_files_share_the_policy(tmp_path):
    p = _rec(tmp_path, _lines(), meta=[{"phase": "start", "pid": 1},
                                       {"phase": "mark", "label": "op", "seq": 2, "pid": 1}])
    with open(str(p) + ".meta.jsonl", "a") as f:
        f.write('{"phase": "ex')                                   # torn exit line
    after = Path(str(p) + ".after.jsonl")
    after.write_text('{"seq": 0, "index": 0, "data": "YWJjZA=="}\n{"seq": 1}\n')
    events = Path(str(p) + ".events.jsonl")
    events.write_text('{"ev": "cb", "cb": 1, "pid": 1, "n": 0}\nnot json\n{"ev": "commit", "cb": 1, "pid": 1, "n": 1}\n')
    notes = []
    assert len(load_meta(p, notes)) == 2 and len(notes) == 1
    with pytest.warns(RecordingWarning):
        assert marks(p) == {"op": (1, 0, 2)}
    with pytest.raises(ToolError, match=r"after\.jsonl:2"):
        load_after(p)
    with pytest.raises(ToolError, match=r"events\.jsonl:2"):
        load_traces(events)
    after.write_text('{"seq": 0, "index": 0, "data": "YWJjZA=="}\n')
    assert load_after(p) == {(0, 0, 0): {0: b"abcd"}}


def _kept(raw, out):
    """Every key and value of `raw` is in `out` (which may add defaults of newer fields)."""
    if isinstance(raw, dict):
        return all(k in out and _kept(v, out[k]) for k, v in raw.items())
    if isinstance(raw, list):
        return len(raw) == len(out) and all(_kept(a, b) for a, b in zip(raw, out))
    return raw == out


def test_v0_fixtures_read_losslessly(tmp_path):
    """Every line of a v0 regression fixture becomes a Dispatch that writes its JSON back."""
    fixtures = sorted(REG.glob("*.dispatch.jsonl.gz"))
    assert fixtures
    for fx in fixtures:
        p = tmp_path / fx.name[:-3]
        p.write_bytes(gzip.decompress(fx.read_bytes()))
        raw = [json.loads(line) for line in p.read_text().splitlines() if line.strip()]
        ds = load_jsonl(str(p))
        assert len(ds) == len(raw)
        for d, r in zip(ds, raw):
            assert not d.extra and not any(b.extra for b in d.buffers + d.resources)
            assert _kept(r, json.loads(d.to_json())), fx.name


def test_recorder_writes_this_format_version():
    src = (Path(__file__).parents[2] / "airlean" / "record" / "interpose.m").read_text()
    assert re.search(r'#define MTLREC_FORMAT "([^"]+)"', src).group(1) == FORMAT
    assert re.search(r'#define MTLREC_FORMAT_VERSION "([^"]+)"', src).group(1) == FORMAT_VERSION


def test_dispatch_format_tag(tmp_path):
    major = int(FORMAT_VERSION.split(".")[0])
    d = json.loads(_lines(1)[0])
    (got,) = read_dispatches(_rec(tmp_path, [json.dumps({**d, "fmt": major})]))
    assert not got.extra                                   # the tag is not dispatch data
    with pytest.raises(ToolError, match=rf"r\.jsonl:2: format version {major + 1} is newer"):
        read_dispatches(_rec(tmp_path, [json.dumps(d), json.dumps({**d, "fmt": major + 1})]))


def test_non_finite_function_constants_are_decoded(tmp_path):
    d = json.loads(_lines(1)[0])
    d["function_constants"] = {"0": {"type": "float", "value": "inf", "raw": "AACAfw=="},
                               "1": {"type": "half2", "value": ["-inf", 1.5]},
                               "2": {"type": "float", "value": "nan"}}
    (got,) = read_dispatches(_rec(tmp_path, [json.dumps(d)]))
    fc = got.function_constants
    assert fc["0"] == {"type": "float", "value": math.inf, "raw": "AACAfw=="}
    assert fc["1"]["value"] == [-math.inf, 1.5] and math.isnan(fc["2"]["value"])


def test_lost_lines_make_the_run_untrusted(tmp_path):
    start = {"phase": "start", "pid": 1, "format": FORMAT, "format_version": FORMAT_VERSION}
    notes = [{"phase": "note", "what": "write-failed", "file": "dispatches", "pid": 1, "seq": s}
             for s in range(7)] + [{"phase": "note", "what": "write-failed", "file": "events",
                                    "pid": 1, "n": 4}, {"phase": "note", "what": "write-failed", "file": "meta",
                                                        "pid": 1}]
    p = _rec(tmp_path, _lines(2), meta=[start] + notes)
    assert write_failures(p) == [
        "the recorder could not write 7 line(s) of the dispatches file (seq 0, 1, 2, 3, 4, ...); "
        "the recording is incomplete",
        "the recorder could not write 1 line(s) of the events file (n 4); the recording is incomplete",
        "the recorder could not write 1 line(s) of the meta file; the recording is incomplete"]
    assert cli.main(["analyze", str(p), "--no-gpu", "--no-sem", "--no-hazard"]) == UNTRUSTED
    assert write_failures(_rec(tmp_path, _lines(2), meta=[start])) == []


def test_changed_library_is_refused(tmp_path, capsys):
    """The meta file's library manifest; a library file that changed since the
    recording is refused with exit 4 naming it, a file that is gone is only noted."""
    import hashlib
    lib = tmp_path / "copy.metallib"
    lib.write_bytes(bytes(range(256)) * 64)
    line = {"phase": "library", "pid": 1, "path": str(lib), "size": lib.stat().st_size,
            "mtime_ns": lib.stat().st_mtime_ns, "sha256": hashlib.sha256(lib.read_bytes()).hexdigest()}
    p = _rec(tmp_path, _lines(1), meta=[line, dict(line, pid=2)])
    assert len(read_dispatches(p)) == 1
    data = bytearray(lib.read_bytes())
    data[100] ^= 1
    lib.write_bytes(data)
    with pytest.raises(ToolError, match="copy.metallib changed since it was recorded"):
        read_dispatches(p)
    assert cli.main(["analyze", str(p), "--no-gpu", "--no-sem", "--no-hazard"]) == TOOL
    assert f"{lib} changed since it was recorded" in capsys.readouterr().err
    lib.unlink()
    notes = []
    assert len(read_dispatches(p, notes)) == 1
    assert len(notes) == 1 and "copy.metallib, a library of the recorded program, is gone" in notes[0]


def test_snapshot_validity(tmp_path):
    """A meta "invalid" line makes one binding inexact; snapshots of an image
    recorded without the "snapshot-validity" feature, and recorder-written dispatch lines whose
    image has no start line, are all inexact; other lines are read as written."""
    def lines(fmt):
        return [json.dumps({**json.loads(Dispatch(
            kernel="k", seq=i, pid=1, buffers=[BufferBinding(0, 4, data=b"abcd", data_valid=True,
                                                             buffer_id=f"0x{i}")]).to_json()),
            **({"fmt": fmt} if fmt else {})}) for i in range(2)]

    def valid(meta, fmt=1):
        Path(tmp_path / "r.jsonl.meta.jsonl").unlink(missing_ok=True)
        p = _rec(tmp_path, lines(fmt), meta)
        got = [d.buffers[0].data_valid for d in read_dispatches(p)]
        assert [d.buffers[0].data_valid for d in iter_recording(p)] == got    # the streaming reader
        return got

    start = {"phase": "start", "pid": 1, "format": FORMAT, "format_version": FORMAT_VERSION,
             "requires": ["snapshot-validity"]}
    assert valid([start, {"phase": "invalid", "pid": 1, "seq": 1, "buffer": "0x1"},
                  {"phase": "invalid", "pid": 1, "seq": 0, "buffer": "0x1"},       # another buffer
                  {"phase": "invalid", "pid": 2, "seq": 0, "buffer": "0x0"}]) == [True, False]
    assert valid([{**start, "format_version": "1.1", "requires": []}]) == [False, False]
    assert valid([{**start, "pid": 2}]) == [False, False]      # no start line for pid 1
    assert valid(None) == [False, False]                        # the meta file is missing
    assert valid(None, fmt=None) == [True, True]                # format 0 or written back


def _gpu_rec(tmp_path, copies, bindings, requires=("snapshot-validity",), invalid=(), unordered=()):
    """A recording of one dispatch (pid 1, seq 0) whose `bindings` ((index, offset), buffer 0xa
    of 16 bytes) the recorder copied on the GPU, with GPU lines `copies` ((start, data, status))."""
    bs = [{**json.loads(Dispatch(kernel="k", pid=1, buffers=[BufferBinding(
        i, 16 - off, offset=off, buffer_id="0xa", alloc_length=16)]).to_json())["buffers"][0], "snap": "gpu"}
        for i, off in bindings]
    line = {**json.loads(Dispatch(kernel="k", pid=1).to_json()), "buffers": bs, "fmt": 1}
    meta = [{"phase": "start", "pid": 1, "format": FORMAT, "format_version": FORMAT_VERSION,
             "requires": list(requires)}, *({"phase": "invalid", "pid": 1, "seq": 0, "buffer": b} for b in invalid)]
    p = _rec(tmp_path, [json.dumps(line)], meta)
    Path(str(p) + ".gpu.jsonl").write_text("".join(json.dumps(
        {"seq": 0, "pid": 1, "buffer": "0xa", "start": st, "status": status,
         **({"unordered": list(unordered)} if unordered else {}),
         "data": base64.b64encode(data).decode() if data is not None else None}) + "\n"
        for st, data, status in copies))
    return p


def _put(f, content: bytes, kind: int = 0, codec: int = 0) -> str:
    """Append one blob store record (record/interpose.m, put_record); its id in hex."""
    import hashlib
    import zlib
    bid = hashlib.sha256(bytes([kind]) + content).digest()[:16]
    body = zlib.compress(content, 1) if codec else content
    f.write(bid + struct.pack("<IIBB2x", len(content), len(body), kind, codec) + body)
    return bid.hex()


def _blob_rec(tmp_path, raw: bytes, chunk: int, offset: int) -> Path:
    """A format-2 recording of one dispatch whose binding of a 16-byte buffer at `offset` holds a
    snapshot of the whole buffer: `raw` in chunks of `chunk` bytes (a manifest when several),
    every other one compressed, and a source in the store."""
    with open(tmp_path / "r.jsonl.blobs", "wb") as f:
        ids = [_put(f, raw[i:i + chunk], codec=i // chunk % 2) for i in range(0, len(raw), chunk)]
        _put(f, raw[:chunk])                                       # stored twice: harmless
        bid = ids[0] if len(ids) == 1 else _put(f, b"".join(bytes.fromhex(i) for i in ids), kind=1)
        src = _put(f, b"kernel void k() {}")
    b = {**json.loads(Dispatch(kernel="k", buffers=[BufferBinding(0, 16 - offset, offset=offset, buffer_id="0xa",
                                                                 alloc_length=16, data_valid=True)]).to_json())["buffers"][0],
         "blob": {"id": bid, "start": 0, "len": len(raw)}}
    line = {**json.loads(Dispatch(kernel="k").to_json()), "buffers": [b], "source": None, "source_blob": src, "fmt": 2}
    meta = [{"phase": "start", "pid": 0, "format": FORMAT, "format_version": "2.0",
             "requires": ["snapshot-validity", "blob-store"]}]
    return _rec(tmp_path, [json.dumps(line)], meta)


@pytest.mark.parametrize("chunk", [16, 5])
def test_blob_store_is_read(tmp_path, chunk):
    """Format 2: snapshots and long sources are records of `<rec>.blobs`, by
    content id; a binding takes [offset, ...) of its blob and data_before [0, offset), each read
    when used (of a manifest, only the chunks it spans); a record that does not match its id is
    refused when read, a torn last record is dropped with a note."""
    from airlean.record.reader import Blob, _cache
    raw = bytes(range(16))
    p = _blob_rec(tmp_path, raw, chunk, 6)
    (d,) = read_dispatches(p)
    assert d.source == "kernel void k() {}" and not d.extra
    b = d.buffers[0]
    assert isinstance(stored(b), Blob) and b.exact() and not b.extra
    assert (b.data, b.data_before) == (raw[6:], raw[:6])
    _cache.clear()
    assert stored(b).sub(4, 3).get() == raw[10:13]
    with open(str(p) + ".blobs", "ab") as f:
        f.write(b"\0" * 20)                                        # a torn last record
    notes = []
    assert read_dispatches(p, notes)[0].buffers[0].data == raw[6:]
    assert notes == [f"{p}.blobs: torn last blob record dropped (byte {Path(str(p) + '.blobs').stat().st_size - 20})"]
    store = Path(str(p) + ".blobs")
    store.write_bytes(store.read_bytes()[:-20].replace(raw[2:4], b"!!", 1))
    _cache.clear()
    with pytest.raises(ToolError, match="does not match its id"):
        assert read_dispatches(p)[0].buffers[0].data_before


def test_manifest_chunk_missing_from_the_store_is_corruption(tmp_path):
    """A manifest naming a chunk the store lacks is refused: its length is unknown, so are the
    positions of the chunks after it (the reader used to take it as empty and return the next
    chunk's bytes for its range, without an error). Found by the Lean reader
    (lean/AIRLean/Rec/Blobs.lean), which refuses it."""
    from airlean.record.reader import _cache, _stamp, store
    p = tmp_path / "r.jsonl.blobs"
    with open(p, "wb") as f:
        b = _put(f, b"B" * 8)
        m = _put(f, bytes(16) + bytes.fromhex(b), kind=1)       # chunk 0 is not in the store
    _cache.clear()
    with pytest.raises(ToolError, match="has no blob"):
        store((str(p), _stamp(p))).read(bytes.fromhex(m), 0, 8)


def test_blob_store_decompresses_no_more_than_the_record_says(tmp_path):
    """A forged compressed record (64 MiB of zeros in 64 KiB, its header claiming 16 bytes) is
    refused after inflating at most the claimed length, not after inflating all of it."""
    import tracemalloc
    import zlib

    from airlean.record.reader import _cache, _stamp, store
    bomb = zlib.compress(bytes(64 << 20), 9)
    p = tmp_path / "r.jsonl.blobs"
    bid = bytes(16)
    p.write_bytes(bid + struct.pack("<IIBB2x", 16, len(bomb), 0, 1) + bomb)
    _cache.clear()
    tracemalloc.start()
    try:
        with pytest.raises(ToolError, match="does not match its id"):
            store((str(p), _stamp(p))).read(bid, 0, 16)
        peak = tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()
    assert peak < 8 << 20


def icb_rec(root: Path, ranges: dict) -> Path:
    """A format-2.3 recording (pid 1) of executeCommandsInBuffer:indirectBuffer: calls whose range
    the GPU wrote: seq 0 a direct dispatch, then the candidates of calls 1 (seqs 1-3: commands
    0-2), 2 (seqs 4-5: commands 0-1) and 3 (seq 6: command 0), each with its dispatch event and
    call 1 with barrier events for commands 1 and 2. `ranges`: call -> the GPU line's fields
    besides the call's own ("range" (location, length) is stored as the copy's blob). Seq 0's GPU
    copy ran unordered with seq 3."""
    cands = {1: [(1, 0), (2, 1), (3, 2)], 2: [(4, 0), (5, 1)], 3: [(6, 0)]}
    root.mkdir(exist_ok=True)
    lines = [{**json.loads(Dispatch(kernel="w", pid=1, buffers=[BufferBinding(
        0, 16, buffer_id="0xa", alloc_length=16)]).to_json()), "fmt": 2}]
    lines[0]["buffers"][0]["snap"] = "gpu"
    evs = [{"ev": "cb", "cb": 1}, {"ev": "enc", "enc": 1, "cb": 1, "kind": "compute"},
           {"ev": "dispatch", "enc": 1, "cb": 1, "seq": 0, "bufs": [["0xa", 1]]}]
    for call, cs in cands.items():
        for q, i in cs:
            lines.append({**json.loads(Dispatch(kernel=f"c{call}_{i}", seq=q, pid=1).to_json()), "fmt": 2,
                          "icb_range_pending": {"call": call, "cmd": i}})
            if call == 1 and i:
                evs.append({"ev": "barrier", "enc": 1, "scope": 1, "icb": i, "icb_call": 1, "icb_pending": [i, i + 1]})
            evs.append({"ev": "dispatch", "enc": 1, "cb": 1, "seq": q, "icb_call": call, "icb_pending": [i, i + 1],
                        "bufs": [["0xa", 1]]})
    evs += [{"ev": "end", "enc": 1}, {"ev": "commit", "cb": 1}, {"ev": "complete", "cb": 1, "status": 4}]
    with open(root / "r.jsonl.blobs", "wb") as f:
        snap = _put(f, bytes(range(16)))
        gpu = [{"seq": 0, "buffer": "0xa", "start": 0, "len": 16, "blob": snap, "unordered": [3]}]
        for call, g in ranges.items():
            g = dict(g)
            if "range" in g:
                g.update(blob=_put(f, struct.pack("<2I", *g.pop("range"))), len=8)
            gpu.append({"icb_call": call, "buffer": "0xb", "start": 0, "count": len(cands[call]), "unseen": [],
                        "cmds": [[i, q] for q, i in cands[call]], **g})
    p = root / "r.jsonl"
    p.write_text("".join(json.dumps(x) + "\n" for x in lines))
    for name, xs in (("gpu", gpu), ("events", evs), ("meta", [
            {"phase": "start", "format": FORMAT, "format_version": "2.3",
             "requires": ["snapshot-validity", "blob-store", "icb-range"]},
            {"phase": "exit", "dispatches": 7}])):
        Path(f"{p}.{name}.jsonl").write_text("".join(json.dumps(
            {"pid": 1, **({"status": 4} if name == "gpu" else {}), **({"n": n} if name == "events" else {}), **x}) + "\n"
            for n, x in enumerate(xs)))
    return p


ICB_RANGES = {1: {"range": (1, 1)}, 2: {"range": (0, 2), "unordered": [-1]}, 3: {"range": (1, 1)}}


def test_gpu_written_icb_ranges(tmp_path):
    """Format 2.3: a candidate command is read only when the GPU copy of its
    call's range holds it; its events likewise, and a barrier unless the range misses it. A call
    whose copy is unordered, past the buffer's commands, missing or of a command buffer that did
    not complete runs no command the readers know of: exit 3 says why."""
    p = icb_rec(tmp_path / "a", ICB_RANGES)
    ds = read_dispatches(p)
    assert [d.kernel for d in ds] == ["w", "c1_1"]
    assert ds[0].buffers[0].exact()             # seq 3, unordered with its copy, did not run
    assert read_without_snapshots(p)[0][1].kernel == "c1_1"
    (t,) = load_traces(Path(f"{p}.events.jsonl")).values()
    assert [op.seq for op in t.ops] == [0, 2]
    assert [b[0] for e in t.encs.values() for b in e["barriers"]] == [4]    # command 1's barrier
    why = gaps(p, ds)
    assert len(why) == 2 and all(w.startswith("the commands of executeCommandsInBuffer call") for w in why)
    assert "unordered" in why[0] and "past the 1 commands" in why[1]
    for g, reason in [({"range": (1, 1), "status": 5}, "missing"), ({}, "missing")]:
        q = icb_rec(tmp_path / reason, {1: g})
        assert [d.kernel for d in read_dispatches(q)] == ["w"]
        assert any(reason in w for w in gaps(q, read_dispatches(q)))
        assert any("dispatch line(s) of process 1" in w for w in gaps(q, read_dispatches(q)))   # calls 2, 3
    for bad in ({"range": (1, 1), "cmds": [[0]]}, {"range": (1, 1), "unseen": [[2, 1]]}):
        q = icb_rec(tmp_path / f"bad{len(bad)}", {1: {**bad}})
        with pytest.raises(ToolError, match="not the range copy"):
            read_dispatches(q)
    # LBUG044: zero-length GPU-written ICB range (5, 0) must not match commands or emit inverted runs.
    empty = icb_rec(tmp_path / "empty_range", {1: {"range": (5, 0)}})
    ds_empty = read_dispatches(empty)
    assert [d.kernel for d in ds_empty] == ["w"]
    assert not any("commands 5..4" in w for w in gaps(empty, ds_empty))


def test_gpu_snapshots_are_applied(tmp_path):
    """Format 1.3: a binding marked "snap": "gpu" takes the bytes of its GPU line (the copy whose
    start is the largest not above its offset), data_before when the copy starts at 0; without a
    completed copy, in an image without snapshot-validity or with an invalid line it stays inexact.
    The reader without snapshots gives the same validity, and the same bytes when read whole."""
    raw = bytes(range(16))

    def read(*a, **k):
        p = _gpu_rec(tmp_path, *a, **k)
        ds = read_dispatches(p)
        bare, full = read_without_snapshots(p)
        assert [b.data_valid for b in bare[0].buffers] == [b.data_valid for b in ds[0].buffers]
        assert full(bare[0]).to_json() == ds[0].to_json()
        return [(b.data, b.data_before, b.data_valid, b.exact()) for b in ds[0].buffers]

    assert read([(0, raw, 4)], [(0, 0), (1, 4)]) == [(raw, None, True, True),
                                                     (raw[4:], raw[:4], True, True)]
    assert read([(0, raw, 4), (4, raw[4:8], 4)], [(1, 4)]) == [(raw[4:8], None, True, False)]  # a window
    assert read([(4, raw[4:8], 4), (0, raw, 4)], [(1, 4)]) == [(raw[4:8], None, True, False)]
    assert read([(8, raw[8:], 4)], [(1, 4)]) == [(None, None, False, False)]   # not reaching it
    for copies, k in [([(0, None, 5)], {}), ([], {}), ([(0, raw, 4)], dict(requires=())),
                      ([(0, raw, 4)], dict(invalid=["0xa"]))]:
        assert read(copies, [(0, 0)], **k) == [(None, None, False, False)]
    p = _gpu_rec(tmp_path, [(0, raw, 4)], [(0, 0)], unordered=[3, -1])      # concurrent encoder
    (b,) = read_dispatches(p)[0].buffers
    assert (b.data, b.data_valid, b.extra["unordered"]) == (raw, False, [3, -1])


START, EXIT = {"phase": "start", "pid": 0}, {"phase": "exit", "pid": 0}
NEW = {**START, "format_version": FORMAT_VERSION}     # its recorder writes exec lines
LATER = [{"phase": ph, "pid": 0, "epoch": 1} for ph in ("start", "exit")]
EXEC = {"phase": "exec", "pid": 0, "dispatches": 2}
NO_EXIT = "process 0 (epoch 0) has no exit line (it crashed, was killed or its recording was cut)"


def _sh(cmd, cut=0):
    """The note of a protected `/bin/sh -c cmd` child (the recorder cut `cut` bytes of cmd)."""
    return {"phase": "note", "what": "unrecorded-child", "path": "/bin/sh", "why": "protected", "pid": 3,
            "cmd": cmd, "cmd_len": len(cmd.encode()) + cut}


# (cmd, bytes cut, whether the shell runs only programs that never use the GPU): MLX's CPU
# compile (`mx.compile` on the CPU stream) and its compiler probe, a test's `sysctl`
SHELL_CMDS = [
    ('g++ -std=c++17 -O3 -Wall -fPIC -shared -arch arm64 "/t/a b.cpp" -o "/t/a.so" 2>&1', 0, True),
    ("g++ --version > /dev/null 2>&1", 0, True),
    ("sysctl -n machdep.cpu.brand_string", 0, True),
    ("/usr/sbin/sysctl -n hw.ncpu; uname -m && clang++ -v", 0, True),
    ("g++ --version", 1, False),                        # cut: the rest may start anything
    ("python gpu.py", 0, False),
    ("g++ a.cpp && ./a.out", 0, False),
    ("g++ $(python gpu.py)", 0, False),                  # command substitution
    ("g++ `python gpu.py`", 0, False),
    ("g++ a |& python gpu.py", 0, False),                # unusual operators separate commands
    ("g++ a&&>f python gpu.py", 0, False),
    ("g++ a#;python gpu.py", 0, False),                  # not a comment to the shell
    ("CC=x g++ a.cpp", 0, False),
    ("/opt/x/g++ a.cpp", 0, False),
    ("", 0, False),
]


@pytest.mark.parametrize("meta, reason", [
    ([START, EXIT], None),
    ([START, {"phase": "start", "pid": 9}, {"phase": "exit", "pid": 9}, EXIT], None),
    ([NEW, EXEC, *LATER], None),                                      # the image exec'd
    ([START, *LATER], None),                    # an older recorder: a later epoch shows the exec
    ([START], NO_EXIT),
    ([NEW, *LATER], NO_EXIT),                   # no exec line: the later epoch proves nothing
    ([NEW, EXEC, {"phase": "exec-failed", "pid": 0}], NO_EXIT),      # it went on after the exec
    ([NEW, EXEC, {"phase": "exec-failed", "pid": 0}, EXIT], None),
    ([START, *[{"phase": "note", "what": "unrecorded-child", "path": "/bin/sh", "why": "protected",
                "pid": 3}] * 2, EXIT],
     "their GPU work was not recorded: /bin/sh x2 (a SIP-protected shell or launcher"),
    ([START, {"phase": "note", "what": "unrecorded-child", "path": "/x/py", "why": "environment",
              "pid": 3}, EXIT],
     "/x/py (started with an environment without the recorder)"),
    ([START, {"phase": "note", "what": "late-load", "pid": 0}, EXIT],
     "the recorder was loaded after the program started (pid 0;"),
    *[([START, _sh(cmd, cut), EXIT], None if ok else "/bin/sh (a SIP-protected shell")
      for cmd, cut, ok in SHELL_CMDS],
    ([START, {**_sh("uname if 0 else 0"), "path": "/usr/bin/python3"}, EXIT],    # not a shell
     "/usr/bin/python3 (a SIP-protected shell"),
    ([START, {"phase": "note", "what": "unrecorded-child",
              "path": "/System/Library/Frameworks/Metal.framework/Versions/A/XPCServices/MTLCompilerService.xpc/Contents/MacOS/MTLCompilerService",
              "why": "protected", "pid": 3}, EXIT], None),
    ([START, {"phase": "note", "what": "unrecorded-child",
              "path": "/tmp/MTLCompilerService", "why": "protected", "pid": 3}, EXIT],
     "/tmp/MTLCompilerService (a SIP-protected shell"),
])
def test_missing_gpu_work(tmp_path, capsys, meta, reason):
    """A process image with no exit or exec line, a child the recorder could
    not follow and a late-loaded recorder each give one reason (a coverage `recording:` line)
    and exit 3."""
    p = _rec(tmp_path, _lines(2), meta=meta)            # the dispatches are pid 0, epoch 0
    got = gaps(p, read_dispatches(p))
    assert [reason in r for r in got] == ([True] if reason else [])
    assert cli.main(["analyze", str(p), "--no-gpu", "--no-sem", "--no-hazard"]) == (
        UNTRUSTED if reason else 0)
    out, err = capsys.readouterr()
    if reason:
        assert f"airlean: run not trustworthy: {got[0]}" in err and f"recording: {got[0]}" in out



def test_gpu_free_shell_children_are_named_in_the_coverage_block(tmp_path, capsys):
    """A shell child that runs only compilers or sysctl is no gap: the coverage block names it."""
    p = _rec(tmp_path, _lines(2), meta=[START, *[_sh(SHELL_CMDS[0][0])] * 2, _sh(SHELL_CMDS[2][0]), EXIT])
    assert cli.main(["analyze", str(p), "--no-gpu", "--no-sem", "--no-hazard"]) == 0
    assert ("recorder: shell commands that run only programs without GPU work, not recorded: "
            "/bin/sh -c g++ x2, /bin/sh -c sysctl") in capsys.readouterr().out


FORMATS = Path(__file__).parents[1] / "fixtures" / "formats"
VERSIONS = {"v0": None, "v1.0": "1.0", "v1.1": "1.1", "v1.2": "1.2", "v1.3": "1.3", "v2.0": "2.0", "v2.1": "2.1", "v2.2": "2.2", "v2.3": "2.3", "v2.4": "2.4", "v2.5": "2.5"}


def corpus(tmp_path, version: str) -> Path:
    """A copy of the compatibility corpus recording of one format version, unzipped."""
    for f in (FORMATS / version).iterdir():
        data = f.read_bytes()
        (tmp_path / f.name.removesuffix(".gz")).write_bytes(gzip.decompress(data) if f.suffix == ".gz" else data)
    return tmp_path / "r.jsonl"


@pytest.mark.parametrize("version", VERSIONS)
def test_every_format_version_is_read(tmp_path, version):
    """The recording of tests/fixtures/formats/program.py made by each
    format version's recorder is read with the same launches and bytes and without a gap. Before
    1.1 the exec'd image has the keys of the first one; before 1.2 every snapshot is inexact;
    from 1.3 the reduction's input, stale when encoded, is a GPU copy."""
    rec = corpus(tmp_path, version)
    assert [m.get("format_version") for m in load_meta(rec) if m["phase"] == "start"] == [VERSIONS[version]] * 2
    notes = []
    ds = read_dispatches(rec, notes)
    assert [(d.kernel, d.library_kind, d.seq, len(d.buffers)) for d in ds] == [
        ("arangefloat32", "metallib", 0, 1), ("custom_kernel_twice_float_float", "source", 1, 2),
        ("all_reduce_sumfloat32", "metallib", 2, 2), ("arangeint32", "metallib", 0, 1)]
    assert len({d.pid for d in ds}) == 1 and (len({d.key() for d in ds}) == 4) == (version >= "v1.1")
    arange = b"".join(struct.pack("<f", i) for i in range(16))
    assert [(b.length, b.alloc_length, b.data) for b in ds[1].buffers] == [(64, 64, arange), (64, 64, bytes(64))]
    assert [b.data_valid for d in ds for b in d.buffers] == (
        [True] * 6 if version >= "v1.3" else [True, True, True, False, True, True] if version == "v1.2"
        else [False] * 6)
    assert ds[2].buffers[0].data == (b"".join(struct.pack("<f", 2 * i) for i in range(16))
                                     if version >= "v1.3" else ds[2].buffers[0].data)
    gone = f"/corpus/site-packages/mlx/lib/mlx.metallib, a library of the recorded program, is gone ({rec}.meta.jsonl)"
    assert notes == ([gone] if version >= "v1.2" else [])
    imgs = meta_images(rec)
    assert gaps(rec, ds, imgs) == []
    assert trace_notes(load_traces(str(rec) + ".events.jsonl", imgs=imgs), _dispatch_index(ds), imgs) == []
    assert len(read_after(rec)) == (4 if version >= "v1.1" else 3)
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RecordingWarning)
        assert cli.main(["analyze", str(rec), "--no-gpu", "--no-sem"]) == 0


def test_format_spec_names_what_the_recorder_writes():
    """Every event kind, meta phase and note the recorder writes is in docs/recording-format.md."""
    root = Path(__file__).parents[2]
    src = (root / "airlean" / "record" / "interpose.m").read_text()
    spec = (root / "docs" / "recording-format.md").read_text()
    names = set(re.findall(r'(?:@"(?:ev|phase|what)"\]? ?[:=] @"|_event\(\w+, @"|write_meta\(@"|'
                           r'\\"(?:phase|what)\\":\\")([a-z0-9_-]+)', src))
    assert {"cb", "complete", "host_wait", "barrier", "start", "exit", "exec-failed", "late-load"} <= names
    assert sorted(n for n in names if f"`{n}`" not in spec) == []


def test_unordered_copies_are_untainted_outside_the_buffers_written():
    """R1c: a GPU copy read with "unordered" becomes valid where no unordered dispatch may write
    it: up to the first byte of a buffer one may write (a window), data_before only when none
    before the offset is covered; unknown dispatches or write sets keep it tainted. The Python
    rule Lean's replaced (tests/bindings_ref.py; tests/hazard/test_hazard_bind.py compares the two)."""
    from bindings_ref import untaint_unordered
    def disp(seq, *bs):
        return Dispatch(kernel="k", seq=seq, pid=1, buffers=[
            BufferBinding(i, alloc - off, offset=off, buffer_id=bid, alloc_length=alloc,
                          gpu_address=va + off) for i, (bid, va, off, alloc) in enumerate(bs)])

    def run(u, writes, off=4, others=(("0xb", 0x1010, 0, 16),)):
        d = disp(0, ("0xa", 0x1000, off, 32))
        b = d.buffers[0]
        b.data, b.data_before, b.data_valid, b.extra["unordered"] = bytes(32 - off), bytes(off), False, u
        assert untaint_unordered([d, disp(1, *others)], writes) == b.data_valid
        return len(b.data), b.data_before is not None, b.data_valid

    assert run([1], lambda q: set()) == (28, True, True)               # writes nothing
    assert run([1], lambda q: {"0xb"}) == (12, True, True)              # 0xb aliases 0xa from byte 16
    assert run([1], lambda q: {"0xb"}, off=20) == (12, True, False)     # ... and covers offset 20: unchanged
    assert run([1], lambda q: {"0xb"}, others=(("0xb", 0x1000, 0, 2),)) == (28, False, True)
    assert run([1], lambda q: {"0xc"}) == (28, True, True)              # not bound by it
    for u, w in (([1], lambda q: None), ([2], lambda q: set()), ([1, -1], lambda q: set())):
        assert run(u, w) == (28, True, False)


def test_dispatches_are_read_as_a_stream(tmp_path, monkeypatch):
    """iter_dispatches completes BATCH dispatches at a time; GPU copies,
    custom-kernel extents (counted over the whole recording) and validity do not depend on where
    a batch ends, and read_without_snapshots gives the same dispatches."""
    from airlean.record import reader as recording
    rec = corpus(tmp_path, "v2.0")
    want = [d.to_json() for d in read_dispatches(rec, [])]
    assert '"kernel-arg"' in want[1]
    monkeypatch.setattr(recording, "BATCH", 1)
    it = recording.iter_dispatches(rec, [])
    assert next(it).to_json() == want[0]
    assert [d.to_json() for d in it] == want[1:]
    bare, full = read_without_snapshots(rec, [])
    assert [full(d).to_json() for d in bare] == want


def test_snapshot_cache_survives_threads(monkeypatch):
    """Stage A's main thread (phase 1) and its validation pool threads (Dispatch.to_json ->
    Blob.get) use the snapshot cache at once: no KeyError between a lookup and its move to the
    end, and the byte count matches what the cache holds."""
    import sys
    import threading
    from collections import OrderedDict

    from airlean.record import reader as recording
    monkeypatch.setattr(recording, "CACHE_BYTES", 64)
    monkeypatch.setattr(recording, "_cache", OrderedDict())
    monkeypatch.setattr(recording, "_cached", [0])
    old = sys.getswitchinterval()
    sys.setswitchinterval(1e-6)
    errors = []

    def work():
        try:
            for i in range(20000):
                k = ("k", i % 7)
                if recording._recall(k) is None:
                    recording._remember(k, b"x" * 16)
        except Exception as e:  # noqa: BLE001
            errors.append(repr(e))
    try:
        ts = [threading.Thread(target=work) for _ in range(8)]
        for t in ts:
            t.start()
        for t in ts:
            t.join()
    finally:
        sys.setswitchinterval(old)
    assert errors == []
    assert recording._cached[0] == sum(len(v) for v in recording._cache.values())


def test_aligned_chunks_manifest_with_short_first_chunk(tmp_path):
    """Format 2.5 aligned-chunks: a manifest whose first chunk is shorter than 64 KiB
    (ending on a 64 KiB buffer boundary) reads back identically in Python and Lean."""
    from conftest import lean_bin
    from test_lean_rec import same_as_python

    from airlean.record import validate

    c0 = bytes((i * 13 + 7) & 0xFF for i in range(61440))     # [4096, 65536)
    c1 = bytes((i * 29 + 3) & 0xFF for i in range(65536))     # [65536, 131072)
    c2 = bytes((i * 41 + 1) & 0xFF for i in range(4096))      # [131072, 135168)
    full = c0 + c1 + c2
    rec = tmp_path / "r.jsonl"
    with open(tmp_path / "r.jsonl.blobs", "wb") as f:
        id0 = _put(f, c0, kind=0, codec=1)
        id1 = _put(f, c1, kind=0, codec=0)
        id2 = _put(f, c2, kind=0, codec=1)
        bid = _put(f, bytes.fromhex(id0) + bytes.fromhex(id1) + bytes.fromhex(id2), kind=1)

    meta = [
        {"phase": "start", "pid": 1, "epoch": 1, "format": "airlean-recording",
         "format_version": "2.5",
         "requires": ["snapshot-validity", "blob-store", "icb-range", "mtl4-order", "aligned-chunks"],
         "classes": {}, "counts": {}, "unsupported": [], "dispatches": 0, "command_buffers": 0},
        {"phase": "exit", "pid": 1, "epoch": 1, "classes": {}, "counts": {}, "unsupported": [],
         "dispatches": 1, "command_buffers": 1},
    ]
    (tmp_path / "r.jsonl.meta.jsonl").write_text("\n".join(json.dumps(m) for m in meta) + "\n")
    disp = {
        "fmt": 2, "kernel": "k", "library_kind": "source", "source": "kernel void k(){}",
        "dispatch_kind": "threads", "grid": [1, 1, 1], "threads_per_threadgroup": [1, 1, 1],
        "buffers": [{"index": 0, "length": 200000, "offset": 4096, "alloc_length": 204096,
                     "buffer_id": "0x1", "data": None, "data_before": None, "data_valid": True,
                     "blob": {"id": bid, "start": 4096, "len": len(full)}}],
        "bytes_args": [], "resources": [], "pointer_fixups": [],
        "origin": "rec:pid=1", "seq": 0, "command_buffer": 1, "pid": 1, "epoch": 1,
    }
    rec.write_text(json.dumps(disp) + "\n")

    ds = read_dispatches(rec)
    assert len(ds) == 1
    assert ds[0].buffers[0].data == full
    assert validate.validate(rec).n_problems == 0
    same_as_python(lean_bin("recread"), [rec])


@pytest.mark.gpu
def test_aligned_chunks_shrink_multi_offset_recording(tmp_path):
    """Recording one large buffer bound at 8 non-64KiB-aligned offsets shares interior 64 KiB
    chunks in REC.blobs (format 2.5) and reads back byte-for-byte in Python and Lean."""
    import os
    import sys

    from conftest import lean_bin
    from test_lean_rec import same_as_python

    from airlean.record import validate
    from airlean.record.recorder import record

    n_bytes = 2 * 1024 * 1024
    snap_cap = 512 * 1024
    prog = tmp_path / "p.py"
    prog.write_text(
        "import Metal\n"
        "dev = Metal.MTLCreateSystemDefaultDevice()\n"
        "q = dev.newCommandQueue()\n"
        "src = 'kernel void noop(device const uchar *a [[buffer(0)]], device uchar *o [[buffer(1)]], "
        "uint i [[thread_position_in_grid]]) { o[i] = a[i]; }'\n"
        "lib, err = dev.newLibraryWithSource_options_error_(src, None, None)\n"
        "assert lib is not None, err\n"
        "pso, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_('noop'), None)\n"
        "assert pso is not None, err\n"
        f"N = {n_bytes}\n"
        "rng = bytearray(N)\n"
        "x = 0x12345678\n"
        "for i in range(0, N, 4):\n"
        "    x = (1664525 * x + 1013904223) & 0xFFFFFFFF\n"
        "    rng[i:i+4] = x.to_bytes(4, 'little')\n"
        "buf = dev.newBufferWithBytes_length_options_(bytes(rng), N, Metal.MTLResourceStorageModeShared)\n"
        "out = dev.newBufferWithLength_options_(64, Metal.MTLResourceStorageModeShared)\n"
        "cb = q.commandBuffer()\n"
        "enc = cb.computeCommandEncoder()\n"
        "enc.setComputePipelineState_(pso)\n"
        "for off in range(4096, 4096 * 9, 4096):\n"
        "    enc.setBuffer_offset_atIndex_(buf, off, 0)\n"
        "    enc.setBuffer_offset_atIndex_(out, 0, 1)\n"
        "    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSize(16, 1, 1), Metal.MTLSize(16, 1, 1))\n"
        "enc.endEncoding()\n"
        "cb.commit()\n"
        "cb.waitUntilCompleted()\n"
    )
    rng = bytearray(n_bytes)
    x = 0x12345678
    for i in range(0, n_bytes, 4):
        x = (1664525 * x + 1013904223) & 0xFFFFFFFF
        rng[i:i + 4] = x.to_bytes(4, "little")

    rec = tmp_path / "r.jsonl"
    env = dict(os.environ, MTLREC_SNAPSHOT_MAX=str(snap_cap), MTLREC_DEDUPE_N="0")
    record([sys.executable, str(prog)], rec, env=env, timeout=60)

    blobs_size = Path(str(rec) + ".blobs").stat().st_size
    # 8 unaligned 512 KiB windows would take ~4 MiB; aligned chunks share interior 64 KiB blocks (~0.94 MiB)
    assert blobs_size < 1_500_000, f"expected aligned chunk dedupe, got {blobs_size} bytes"
    ds = read_dispatches(rec)
    assert len(ds) == 8
    for d, off in zip(ds, range(4096, 4096 * 9, 4096)):
        assert d.buffers[0].data == bytes(rng[off:off + snap_cap])
    assert validate.validate(rec).n_problems == 0
    same_as_python(lean_bin("recread"), [rec])
