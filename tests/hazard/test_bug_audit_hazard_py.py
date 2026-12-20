"""Regression tests for bug-audit fixes in airlean/hazard/ (BUG094, BUG095, BUG096, BUG098)."""
from __future__ import annotations

import json
from types import SimpleNamespace

import numpy as np

from airlean import hazard
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch, Finding
from airlean.hazard import access, lean, unwritten
from airlean.hazard.trace import Op, Trace, events_path, load_traces

# --------------------------------------------------------------------- BUG094


def _write_api_recording(tmp_path, *, drop_n: int | None = None, concurrent: bool = False,
                         validation_msg: str | None = None):
    """Write a minimal recording with an unretained CB blit + buffer free (api-lifetime UAF),
    optionally dropping an event number `drop_n`, adding an encoder concurrent-use event, and
    adding a Metal API validation message in the meta file."""
    rec = tmp_path / "api_gap.jsonl"
    rec.write_text("")
    pid, epoch = 7, 1
    meta = [{"phase": "start", "pid": pid, "epoch": epoch}]
    if validation_msg:
        meta.append({"phase": "note", "what": "api-validation", "pid": pid, "epoch": epoch,
                     "message": validation_msg})
    meta.append({"phase": "exit", "pid": pid, "epoch": epoch})
    (tmp_path / "api_gap.jsonl.meta.jsonl").write_text("\n".join(json.dumps(m) for m in meta) + "\n")

    evs = [
        {"ev": "buffer", "uid": 1, "buf": "0x100", "len": 64, "hazard": "tracked"},
        {"ev": "buffer", "uid": 2, "buf": "0x200", "len": 64, "hazard": "tracked"},
        {"ev": "cb", "cb": 1, "q": 10, "unretained": 1},
        {"ev": "enc", "enc": 1, "cb": 1, "kind": "blit", "concurrent": False},
        {"ev": "blit", "enc": 1, "cb": 1, "op": "copy",
         "src": ["0x100", 1], "src_off": 0, "dst": ["0x200", 2], "dst_off": 0, "size": 64},
        {"ev": "end", "enc": 1, "cb": 1},
        {"ev": "commit", "cb": 1, "q": 10},
        # Placeholder slot (e.g. a second CB or dropped sync) when drop_n == 7
        {"ev": "cb", "cb": 2, "q": 10, "unretained": 0},
        {"ev": "release", "uid": 1, "how": "free", "pending": [[1, 2, True]]},
    ]
    if concurrent:
        evs.append({"ev": "concurrent", "enc": 1, "cb": 1, "tid": 101, "other_tid": 202,
                    "sel": "setBuffer:offset:atIndex:", "other_sel": "endEncoding"})
    lines = []
    for i, ev in enumerate(evs):
        if i == drop_n:
            continue
        lines.append(json.dumps(dict(ev, pid=pid, epoch=epoch, n=i)))
    events_path(rec).write_text("\n".join(lines) + "\n")
    return rec


def test_bug094_api_lifetime_capped_on_events_gap(tmp_path):
    """BUG094: api-lifetime use-after-free must be capped to SUSPECT via lean.cap when t.lost
    is non-empty, and stay DEFINITE when there is no events gap."""
    clean_dir = tmp_path / "clean"
    gapped_dir = tmp_path / "gapped"
    clean_dir.mkdir()
    gapped_dir.mkdir()
    clean_rec = _write_api_recording(clean_dir, drop_n=None)
    gapped_rec = _write_api_recording(gapped_dir, drop_n=7)

    clean_fs = [f for f in hazard.check_recording(clean_rec, sem=False, gpu=False)
                if (f.details or {}).get("source") == "api-lifetime"]
    assert len(clean_fs) == 1
    assert clean_fs[0].kind == "use-after-free"
    assert clean_fs[0].tier == DEFINITE

    gapped_fs = [f for f in hazard.check_recording(gapped_rec, sem=False, gpu=False)
                 if (f.details or {}).get("source") == "api-lifetime"]
    assert len(gapped_fs) == 1
    assert gapped_fs[0].kind == "use-after-free"
    assert gapped_fs[0].tier == SUSPECT
    assert gapped_fs[0].details["events_gap"] == "7"
    assert "no ordering verdict across them" in gapped_fs[0].message


def test_bug094_api_concurrent_and_validation_preserved_on_events_gap(tmp_path):
    """BUG094: api-concurrent-use and api-validation use-after-free are direct observations and
    must remain DEFINITE even when t.lost is non-empty, while api-lifetime is capped."""
    val_msg = (
        "The following Metal object is being destroyed while still required to be alive by the "
        "command buffer 0x1234"
    )
    rec = _write_api_recording(tmp_path, drop_n=7, concurrent=True, validation_msg=val_msg)
    fs = hazard.check_recording(rec, sem=False, gpu=False)
    by_src = {(f.details or {}).get("source"): f for f in fs}

    assert by_src["api-lifetime"].kind == "use-after-free"
    assert by_src["api-lifetime"].tier == SUSPECT
    assert by_src["api-lifetime"].details["events_gap"] == "7"

    assert by_src["api-concurrent"].kind == "api-concurrent-use"
    assert by_src["api-concurrent"].tier == DEFINITE
    assert "events_gap" not in by_src["api-concurrent"].details

    assert by_src["api-validation"].kind == "use-after-free"
    assert by_src["api-validation"].tier == DEFINITE
    assert "events_gap" not in by_src["api-validation"].details


# --------------------------------------------------------------------- BUG095


def _write_hz_alloc(tmp_path, k: int, w: list[int], d: list[int], s: list[int]):
    np.array(w, np.uint8).tofile(tmp_path / f"hz{k}w.bin")
    np.array(d, np.uint8).tofile(tmp_path / f"hz{k}d.bin")
    np.array(s, np.uint8).tofile(tmp_path / f"hz{k}s.bin")


def test_bug095_masks_composites_disjoint_writing_allocations(tmp_path):
    """BUG095: _masks must composite final bytes and states across multiple case allocations
    sharing one MTLBuffer rather than overwriting writer[bid] with the last allocation."""
    # Case 1: disjoint abase views (k=0 at 0..4, k=1 at 4..8)
    d1 = tmp_path / "disjoint_abase"
    d1.mkdir()
    _write_hz_alloc(d1, 0, [1, 1, 1, 1], [0x11, 0x22, 0x33, 0x44], [1, 1, 1, 1])
    _write_hz_alloc(d1, 1, [1, 1, 1, 1], [0x55, 0x66, 0x77, 0x88], [1, 1, 1, 1])
    r = {
        "setup": {"allocs": [{"store": "B", "abase": 0}, {"store": "B", "abase": 4}]},
        "access": [[0, 0, 4, 0], [1, 0, 4, 0]],
    }
    _rd, wr, _ax, fin = access._masks(d1, r)
    assert wr["B"].tolist() == [1] * 8
    assert fin["B"][0].tolist() == [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88]
    assert fin["B"][1].tolist() == [1] * 8

    # Case 2: same abase=0 views writing disjoint subranges (k=1 holds stale initial bytes at 0..4)
    d2 = tmp_path / "same_abase"
    d2.mkdir()
    _write_hz_alloc(d2, 0, [1, 1, 1, 1], [0x11, 0x22, 0x33, 0x44], [1, 1, 1, 1])
    _write_hz_alloc(
        d2, 1,
        [0, 0, 0, 0, 1, 1, 1, 1],
        [0xAA, 0xAA, 0xAA, 0xAA, 0x55, 0x66, 0x77, 0x88],
        [1, 1, 1, 1, 1, 1, 1, 1],
    )
    r2_fwd = {
        "setup": {"allocs": [{"store": "B", "abase": 0}, {"store": "B", "abase": 0}]},
        "access": [[0, 0, 4, 0], [1, 0, 8, 0]],
    }
    r2_rev = {
        "setup": {"allocs": [{"store": "B", "abase": 0}, {"store": "B", "abase": 0}]},
        "access": [[1, 0, 8, 0], [0, 0, 4, 0]],
    }
    for req in (r2_fwd, r2_rev):
        _, wr2, _, fin2 = access._masks(d2, req)
        assert wr2["B"].tolist() == [1] * 8
        assert fin2["B"][0].tolist() == [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88]
        assert fin2["B"][1].tolist() == [1] * 8


def test_bug095_masks_marks_multi_writer_overlap_non_exact(tmp_path):
    """BUG095: bytes written by >1 distinct allocations sharing an MTLBuffer must be marked
    non-exact (state 2) independent of allocation order."""
    _write_hz_alloc(tmp_path, 0, [1, 1, 1, 1], [0x11, 0x22, 0x33, 0x44], [1, 1, 1, 1])
    _write_hz_alloc(tmp_path, 1, [1, 1, 1, 1], [0x99, 0xAA, 0x55, 0x66], [1, 1, 1, 1])
    allocs = [{"store": "B", "abase": 0}, {"store": "B", "abase": 2}]
    _, _, _, fin_fwd = access._masks(tmp_path, {"setup": {"allocs": allocs}, "access": [[0, 0, 4, 0], [1, 0, 4, 0]]})
    _, _, _, fin_rev = access._masks(tmp_path, {"setup": {"allocs": allocs}, "access": [[1, 0, 4, 0], [0, 0, 4, 0]]})

    for fd, fs in (fin_fwd["B"], fin_rev["B"]):
        assert fd.tolist() == [0x11, 0x22, 0, 0, 0x55, 0x66]
        assert fs.tolist() == [1, 1, 2, 2, 1, 1]


def test_bug095_masks_single_writer_keeps_initial_bytes(tmp_path):
    """Single-writer fast path keeps full slice up to len(w) as before."""
    _write_hz_alloc(tmp_path, 0, [0, 0, 1, 1], [0x01, 0x02, 0x03, 0x04], [1, 1, 1, 1])
    r = {"setup": {"allocs": [{"store": "B", "abase": 0}]}, "access": [[0, 0, 4, 0]]}
    _, wr, _, fin = access._masks(tmp_path, r)
    assert wr["B"].tolist() == [0, 0, 1, 1]
    assert fin["B"][0].tolist() == [0x01, 0x02, 0x03, 0x04]
    assert fin["B"][1].tolist() == [1, 1, 1, 1]


# --------------------------------------------------------------------- BUG096


def test_bug096_unwritten_tracks_written_per_output_index(monkeypatch):
    """BUG096: caching a launch signature after checking only a subset of its outputs must not
    skip unchecked outputs on later launches with the same launch_signature."""
    from airlean.hazard import bindings

    def make_prod(seq: int, b0: str, b1: str) -> Dispatch:
        return Dispatch(
            kernel="custom_kernel_two_outs",
            seq=seq,
            pid=7,
            epoch=0,
            grid=(16, 1, 1),
            threads_per_threadgroup=(16, 1, 1),
            buffers=[
                BufferBinding(index=0, length=64, alloc_length=64, buffer_id=b0),
                BufferBinding(index=1, length=64, alloc_length=64, buffer_id=b1),
            ],
        )

    def make_reader(seq: int, bid: str) -> Dispatch:
        return Dispatch(
            kernel="reader_k",
            seq=seq,
            pid=7,
            epoch=0,
            grid=(16, 1, 1),
            threads_per_threadgroup=(16, 1, 1),
            buffers=[BufferBinding(index=0, length=64, alloc_length=64, buffer_id=bid)],
        )

    p1 = make_prod(1, "A0", "A1")
    r1 = make_reader(2, "A0")
    p2 = make_prod(3, "B0", "B1")
    r2_0 = make_reader(4, "B0")
    r2_1 = make_reader(5, "B1")

    t = Trace(pid=7, epoch=0)
    t.ops = [
        Op(0, 7, 1, 1, "dispatch", seq=1, bufs={1: "A0", 2: "A1"}),
        Op(1, 7, 2, 2, "dispatch", seq=2, bufs={1: "A0"}),
        Op(2, 7, 3, 3, "dispatch", seq=3, bufs={3: "B0", 4: "B1"}),
        Op(3, 7, 4, 4, "dispatch", seq=4, bufs={3: "B0"}),
        Op(4, 7, 5, 5, "dispatch", seq=5, bufs={4: "B1"}),
    ]
    dmap = {d.key(): d for d in (p1, r1, p2, r2_0, r2_1)}

    # Both launches expose outputs 0 and 1
    monkeypatch.setattr(
        lean, "unwritten_outputs",
        lambda _t, _dmap: [
            [0, 1, "A0", 0, 0, 64, "float"],
            [0, 2, "A1", 1, 0, 64, "float"],
            [2, 3, "B0", 0, 0, 64, "float"],
            [2, 4, "B1", 1, 0, 64, "float"],
        ],
    )
    # Launch 1: output 0 (A0) has reader r1; output 1 (A1) was pre-filled so not checked.
    # Launch 2: output 0 (B0) and output 1 (B1) are both unfilled and read.
    walk_map = {
        (0, 1): {"filled": False, "reads": [[1, None]]},
        (0, 2): {"filled": True, "reads": []},
        (2, 3): {"filled": False, "reads": [[3, None]]},
        (2, 4): {"filled": False, "reads": [[4, None]]},
    }
    monkeypatch.setattr(unwritten, "walk", lambda _t, _dmap, q: {tuple(x): walk_map[tuple(x)] for x in q})
    monkeypatch.setattr(bindings, "untaint", lambda *_a, **_kw: None)

    checked_bids: list[str] = []

    def fake_access_sets(d, **_kw):
        return SimpleNamespace(seq=d.seq)

    def fake_unwritten(_acc, bid, _lo, _hi):
        checked_bids.append(bid)
        # Output 0 (A0, B0) is fully written; output 1 (B1) leaves [32, 64) unwritten
        return [] if bid.endswith("0") else [(32, 64)]

    def fake_read(_t, p, q, bid, out_info, _acc, gap, _tl, _via):
        return Finding(
            kind="unwritten-read",
            tier=DEFINITE,
            kernel=p.kernel,
            message=f"unwritten {bid} {gap}",
            details={"output_index": out_info[0], "kernel_q": q.kernel, "buffer": bid},
        )

    monkeypatch.setattr(unwritten, "access_sets", fake_access_sets)
    monkeypatch.setattr(unwritten, "_unwritten", fake_unwritten)
    monkeypatch.setattr(unwritten, "_read", fake_read)

    fs = unwritten.check_unwritten(t, dmap)
    # Output 0 was checked on launch 1 (cached as (sig, 0)) and skipped on launch 2;
    # output 1 was NOT skipped on launch 2 and produced the finding.
    assert checked_bids == ["A0", "B1"]
    assert len(fs) == 1
    assert fs[0].details["output_index"] == 1
    assert fs[0].details["buffer"] == "B1"


# --------------------------------------------------------------------- BUG098


def test_bug098_repeated_buffer_event_preserves_tex_and_heap_ranges(tmp_path):
    """BUG098: repeated buffer events for an existing uid must preserve tex, aliasable, and
    heap-range fields when omitted on the later event, matching lean/AIRLean/Rec/Trace.lean."""
    evs = [
        # uid 1: heap buffer + tex + aliasable first, then minimal buffer event omitting them
        {"pid": 1, "epoch": 0, "n": 0, "ev": "buffer", "uid": 1, "buf": "0x1", "hazard": "untracked",
         "heap_uid": 10, "heap_type": 1, "gpu_addr": 4096, "heap_offset": 64, "len": 256,
         "aliasable": True, "tex": True},
        {"pid": 1, "epoch": 0, "n": 1, "ev": "buffer", "uid": 1, "buf": "0x1", "hazard": "untracked",
         "len": 0},
        # uid 2: tex event first, then heap buffer event omitting tex
        {"pid": 1, "epoch": 0, "n": 2, "ev": "buffer", "uid": 2, "buf": "0x2", "hazard": "untracked",
         "len": 0, "tex": True},
        {"pid": 1, "epoch": 0, "n": 3, "ev": "buffer", "uid": 2, "buf": "0x2", "hazard": "untracked",
         "heap_uid": 20, "heap_type": 0, "gpu_addr": 8192, "heap_offset": 128, "len": 512},
    ]
    ev_file = tmp_path / "r.jsonl.events.jsonl"
    ev_file.write_text("\n".join(json.dumps(e) for e in evs) + "\n")

    t = load_traces(ev_file)[(1, 0)]
    b1 = t.buffers[1]
    assert b1["tex"] is True
    assert b1["aliasable"] is True
    assert (b1["heap_uid"], b1["heap_type"], b1["gpu_addr"], b1["heap_offset"], b1["len"]) == (10, 1, 4096, 64, 256)

    b2 = t.buffers[2]
    assert b2["tex"] is True
    assert (b2["heap_uid"], b2["heap_type"], b2["gpu_addr"], b2["heap_offset"], b2["len"]) == (20, 0, 8192, 128, 512)

    lt = lean.lean_trace(t)
    assert lt["textures"] == [1, 2]
    assert lt["buf_ranges"] == [
        [1, 10, 1, 4096, 64, 256, True, True],
        [2, 20, 0, 8192, 128, 512, False, True],
    ]

    # Verify exact parity with Lean's Rec/Trace.lean (`recread trace`)
    import subprocess

    from airlean.lean import exe as leanexe
    rec = tmp_path / "r.jsonl"
    rec.write_text("")
    r = subprocess.run([*leanexe.cmd("recread"), "trace", str(rec)], capture_output=True, text=True, check=True)
    lean_row = [json.loads(line) for line in r.stdout.splitlines() if "trace" in json.loads(line)][0]["trace"]
    assert lean_row["textures"] == lt["textures"]
    assert lean_row["buf_ranges"] == lt["buf_ranges"]
