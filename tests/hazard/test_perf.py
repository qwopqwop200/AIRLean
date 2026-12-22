"""The performance channel (docs/usage.md "Performance
channel"): notes apart from the findings, GPU time per launch signature, Xcode GPU traces.

GPU-free: the separation contract (the findings document and the exit status are the same with
and without --perf, also when the channel fails), the perf file. GPU: timing and capture."""
import json
import struct

import pytest

from airlean import cli
from airlean.dispatch import BufferBinding, BytesBinding, Dispatch
from airlean.report import perf

SRC = """#include <metal_stdlib>
using namespace metal;
kernel void strided(device const float* x [[buffer(0)]], device float* y [[buffer(1)]],
                    constant uint& s [[buffer(2)]], constant uint& m [[buffer(3)]],
                    uint i [[thread_position_in_grid]]) { y[i] = x[(i * s) & m] * 2.0f; }
kernel void shift(device float* y [[buffer(0)]], const device float* x [[buffer(1)]],
                  uint i [[thread_position_in_grid]]) { y[i] = x[i + 1]; }
"""


def _launch(seq, kernel="strided", stride=1, n=4096, tpt=256):
    bufs = [BufferBinding(0, 4 * n, buffer_id="X", alloc_length=4 * n, data=bytes(4 * n), data_valid=True),
            BufferBinding(1, 4 * n, buffer_id="Y", alloc_length=4 * n, data=bytes(4 * n), data_valid=True)]
    return Dispatch(kernel=kernel, library_kind="source", source=SRC, dispatch_kind="threads",
                    grid=(n, 1, 1), threads_per_threadgroup=(tpt, 1, 1), seq=seq, pid=1,
                    origin="rec:pid=1", buffers=bufs,
                    bytes_args=[BytesBinding(2, struct.pack("<I", stride)), BytesBinding(3, struct.pack("<I", n - 1))]
                    if kernel == "strided" else [])


def _rec(tmp_path, ds):
    p = tmp_path / "r.jsonl"
    p.write_text("".join(d.to_json() + "\n" for d in ds))
    return p


def _lines(p):
    return [json.loads(x) for x in p.read_text().splitlines()]


@pytest.mark.toolchain
def test_findings_and_exit_status_are_the_same_with_and_without_perf(tmp_path, monkeypatch):
    """The channel runs after the analysis and never touches findings, tiers or the exit
    status; a failure in it is reported and changes nothing either."""
    rec = _rec(tmp_path, [_launch(0, "shift", n=64, tpt=64), _launch(1, n=1024)])
    base = ["analyze", str(rec), "--no-gpu", "--no-cache", "--workers", "1"]
    docs = []
    for k, extra in enumerate(([], ["--perf"])):
        out = tmp_path / f"f{k}.json"
        docs.append((cli.main(base + ["--json", str(out)] + extra), out.read_bytes()))
    assert docs[0] == docs[1] and docs[0][0] == 1        # the oob-read of `shift`: exit 1
    head, *notes = _lines(perf.path_of(rec))
    assert head["schema"] == "airlean-perf" and head["schema_version"] == 1
    # the facts ran (no GPU: no timing); `strided` wrote zeros over zeros, `shift`'s last value
    # came from past the end of its input, so it is not known
    assert {n["kind"] for n in notes} == {"perf-access", "perf-noop-write"}
    assert [n["seq"] for n in notes if n["kind"] == "perf-noop-write"] == [1]

    def broken(*a, **kw):
        raise RuntimeError("boom")
    monkeypatch.setattr(perf, "run", broken)
    out = tmp_path / "f2.json"
    assert (cli.main(base + ["--json", str(out), "--perf"]), out.read_bytes()) == docs[0]


def test_perf_file_and_section(tmp_path, monkeypatch, capsys):
    """`airlean perf REC`: the notes go to <rec>.perf.jsonl, a header first, and to a section
    of their own, most total GPU time first; it exits 0."""
    rec = _rec(tmp_path, [_launch(0), _launch(1), _launch(2, stride=32)])
    times = {0: [2e-6] * 5, 2: [9e-6, 1e-5, 1.1e-5, 1e-5, 1e-5]}
    monkeypatch.setattr(perf, "_time_batch", lambda ds: [times[d.seq] for d in ds])
    monkeypatch.setattr(perf, "facts", lambda *a, **kw: ([], []))
    assert cli.main(["perf", str(rec)]) == 0
    out = capsys.readouterr().out
    rows = [x for x in out.splitlines() if x.rstrip().endswith(")") and "strided" in x]
    assert [r.split()[-1] for r in rows] == ["(2)", "(0)"]       # 1 x 10 us before 2 x 2 us
    assert "2.0-2.0" in rows[1] and "not findings" in out
    head, *notes = _lines(perf.path_of(rec))
    assert head["not_measured"] == [] and [n["seq"] for n in notes] == [2, 0]
    assert notes[1]["quantity"] == dict(median_s=2e-6, min_s=2e-6, max_s=2e-6, runs=5, launches=2,
                                        total_s=4e-6)
    assert notes[1]["kind"] == "perf-time" and notes[1]["coverage"] == "recorded inputs"


def test_timing_job_is_a_runner_request():
    """The timing and capture worker's job for a launch: its own code, no validation, no
    outputs (a stale runner argument once made every launch "not measured")."""
    job = perf._job(_launch(0))
    assert (job["kind"], job["payload"]) == ("source", SRC)
    assert job["validation"] is False and job["outputs"] is False
    assert Dispatch.from_json(job["dispatch"]).kernel == "strided"


@pytest.mark.gpu
def test_timing_and_gputrace_on_the_gpu(tmp_path):
    """On the GPU a stride-32 gather of 4 MiB takes longer than the stride-1 one, and
    the launch replayed inside a GPU capture gives a .gputrace document."""
    from airlean.record.reader import read_without_snapshots
    n = 1 << 20
    rec = _rec(tmp_path, [_launch(0, n=n), _launch(1, stride=32, n=n)])
    ds, full = read_without_snapshots(rec)
    notes, skipped = perf.timing(ds, full, log=lambda _: None)
    assert skipped == [] and [x.seq for x in notes] == [1, 0]
    assert all(x.quantity["runs"] == perf.TIME_RUNS and x.quantity["min_s"] > 0 for x in notes)
    out = perf.gputrace(rec, 1, tmp_path / "k.gputrace", log=lambda _: None)
    assert out.is_dir() and any(out.iterdir())
    assert cli.main(["export", str(rec), "--seq", "0", "--gputrace", "--out", str(tmp_path / "x.trace")]) == 2


# --------------------------------------------------------------------------- Lean facts

FACT_SRC = """#include <metal_stdlib>
using namespace metal;
kernel void ones(device float* y [[buffer(0)]], uint i [[thread_position_in_grid]]) { y[i] = 1.0f; }
kernel void copy(device const float* x [[buffer(0)]], device float* y [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) { y[i] = x[i]; }
kernel void tgstride(device float* y [[buffer(0)]], constant uint& s [[buffer(1)]],
                     uint l [[thread_position_in_threadgroup]], uint i [[thread_position_in_grid]]) {
    threadgroup float t[2048];
    t[(l * s) % 2048u] = float(l);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    y[i] = t[(l * s) % 2048u];
}
"""


def _fact(seq, kernel, bufs, n=256, bytes_args=()):
    return Dispatch(kernel=kernel, library_kind="source", source=FACT_SRC, dispatch_kind="threads",
                    grid=(n, 1, 1), threads_per_threadgroup=(64, 1, 1), seq=seq, pid=7,
                    origin="rec:pid=7", command_buffer=1, bytes_args=list(bytes_args),
                    buffers=[BufferBinding(i, len(data), buffer_id=b, alloc_length=len(data), data=data,
                                           data_valid=True) for i, (b, data) in enumerate(bufs)])


def _events(rec, ds, uids, tracked=True, encoders=1):
    """One command buffer; the launches in `encoders` serial compute encoders, round robin."""
    ev = [dict(ev="buffer", buf=b, uid=u, len=1024, storage=0, heap=False,
               hazard="tracked" if tracked else "untracked") for b, u in uids.items()]
    ev.append(dict(ev="cb", cb=1, q=100))
    for k, d in enumerate(ds):
        if k < encoders:
            ev.append(dict(ev="enc", enc=10 + k, cb=1, kind="compute", concurrent=False))
        ev.append(dict(ev="dispatch", seq=d.seq, enc=10 + k % encoders, cb=1,
                       bufs=[[b.buffer_id, uids[b.buffer_id]] for b in d.buffers]))
    ev += [dict(ev="end", enc=10 + k, cb=1) for k in range(encoders)]
    ev += [dict(ev="commit", cb=1), dict(ev="complete", cb=1, status=4)]
    for k, e in enumerate(ev):
        e.update(n=k, pid=7)
    perf.Path(f"{rec}.events.jsonl").write_text("".join(json.dumps(e) + "\n" for e in ev))


@pytest.mark.toolchain
@pytest.mark.parametrize("case,dead", [
    ("serial", [(0, 1), (1, 2)]),
    ("read-between", [(1, 2)]),          # copy(Y -> Z) reads what ones(Y) wrote
    ("untracked-encoders", []),          # two encoders, no fence: not ordered, nothing claimed
])
def test_dead_and_noop_writes(tmp_path, case, dead):
    """In one command buffer: ones(Y) on zeros, copy(X -> Y) with X all ones, ones(Y)
    again. Every byte the first two wrote is overwritten before anything reads it; the last two
    wrote the values Y already held."""
    from airlean.record.reader import read_without_snapshots
    zeros, ones = bytes(1024), struct.pack("<256f", *[1.0] * 256)
    ds = [_fact(0, "ones", [("Y", zeros)]), _fact(1, "copy", [("X", ones), ("Y", ones)]),
          _fact(2, "ones", [("Y", ones)])]
    if case == "read-between":
        ds.insert(1, _fact(3, "copy", [("Y", ones), ("Z", ones)]))
    rec = _rec(tmp_path, ds)
    _events(rec, ds, {"X": 1, "Y": 2, "Z": 3}, tracked=case != "untracked-encoders",
            encoders=2 if case == "untracked-encoders" else 1)
    notes, skipped = perf.facts(rec, *read_without_snapshots(rec), log=lambda _: None)
    assert skipped == []
    assert [(n.seq, n.extra["overwritten_by_seq"]) for n in notes if n.kind == "perf-dead-write"] == dead
    assert all(n.quantity == dict(bytes=1024, written_bytes=1024) and n.extra["buffer"] == "Y"
               for n in notes if n.kind == "perf-dead-write")
    noop = [3, 1, 2] if case == "read-between" else [1, 2]       # ones over ones, copy of equal bytes
    assert [(n.seq, n.quantity["bytes"]) for n in notes if n.kind == "perf-noop-write"] == [(s, 1024) for s in noop]


@pytest.mark.toolchain
def test_a_blit_fill_overwrites_a_launch(tmp_path):
    """With a blit in the command buffer: a fill of Y after ones(Y) overwrites every byte
    the launch wrote (the blit's access set is its ranges, `hazard.access._blit_access`)."""
    from airlean.record.reader import read_without_snapshots
    ds = [_fact(0, "ones", [("Y", bytes(1024))])]
    rec = _rec(tmp_path, ds)
    _events(rec, ds, {"Y": 2})
    ev = _lines(perf.Path(f"{rec}.events.jsonl"))
    k = next(i for i, e in enumerate(ev) if e["ev"] == "end")
    ev[k + 1:k + 1] = [dict(ev="enc", enc=20, cb=1, kind="blit", concurrent=False),
               dict(ev="blit", enc=20, cb=1, op="fill", dst=["Y", 2], dst_off=0, size=1024, value=0),
               dict(ev="end", enc=20, cb=1)]
    for n, e in enumerate(ev):
        e.update(n=n, pid=7)
    perf.Path(f"{rec}.events.jsonl").write_text("".join(json.dumps(e) + "\n" for e in ev))
    notes, skipped = perf.facts(rec, *read_without_snapshots(rec), log=lambda _: None)
    dead = [n for n in notes if n.kind == "perf-dead-write"]
    assert skipped == [] and [(n.seq, n.extra["overwritten_by"]) for n in dead] == [(0, "blit fill")]


@pytest.mark.toolchain
def test_segments_and_same_word_counts(tmp_path):
    """Per IR line, the 64-byte segments of each SIMD access (stride 1: 2 per 32 floats,
    the minimum; stride 32: 32) and threadgroup accesses whose lanes all use one word mod 32
    (stride 32 words; stride 1: none)."""
    from airlean.record.reader import read_without_snapshots
    ds = [_launch(0, n=1024, tpt=64), _launch(1, stride=32, n=1024, tpt=64)]
    for k, s in enumerate((1, 32)):
        ds.append(_fact(2 + k, "tgstride", [("Y", bytes(1024))], bytes_args=[BytesBinding(1, struct.pack("<I", s))]))
    rec = _rec(tmp_path, ds)
    notes, _ = perf.facts(rec, *read_without_snapshots(rec), log=lambda _: None)
    acc = [n for n in notes if n.kind == "perf-access"]
    loads = {(n.kernel, n.quantity["segments_64B"]) for n in acc
             if n.extra["space"] == "device" and n.extra["access"] == "load"}
    # the strided gather: 1024 threads = 32 SIMD accesses each run; 2 or 32 segments each
    assert loads == {("strided", 32 * 2 + 32 * 32)}
    g = next(n for n in acc if n.kernel == "strided" and n.extra["access"] == "load"
             and n.extra["space"] == "device")
    assert g.quantity["simd_accesses"] == 64 and g.quantity["minimum_segments_64B"] == 64 * 2
    assert g.quantity["unshared_segments_64B"] == 32 * 2 + 32 * 32     # no other access of X
    assert g.coverage == "2 launches, 32 of 32 threadgroups" and g.extra["src"] == "line 5 of the recorded source"
    tg = sorted((n.extra["access"], n.quantity["same_word_mod_32"], n.quantity["most_words_same_mod_32"],
                 n.quantity["simd_accesses"]) for n in acc if n.extra["space"] == "threadgroup")
    assert tg == [("load", 8, 32, 16), ("store", 8, 32, 16)]     # s=32 of 2 launches x 4 TGs x 2 SGs


def _rand_acc(rng, bids, n, complete=True):
    import numpy as np

    from airlean.hazard.access import Access
    acc = Access(complete=complete or bool(rng.random() < 0.8))
    for bid in bids:
        for m, p in ((acc.reads, 0.5), (acc.writes, 0.7), (acc.atomics, 0.1)):
            if rng.random() < p:
                k = int(rng.integers(1, n + 1))
                v = rng.choice([0, 1, 2], size=k, p=[0.4, 0.58, 0.02] if m is not acc.atomics else [0.9, 0.09, 0.01])
                m[bid] = v.astype(np.uint8)
        if bid in acc.writes:
            k = len(acc.writes[bid])
            acc.final[bid] = (rng.integers(0, 3, k).astype(np.uint8),
                              rng.choice([0, 1], size=k, p=[0.05, 0.95]).astype(np.uint8))
    return acc


@pytest.mark.lean
def test_dead_and_noop_writes_are_the_python_rules():
    """The dead and no-op write rules are Lean's (hazardcheck `perf_dead`, `perf_noop`,
    lean/AIRLean/Access/PerfWrites.lean): the same answers as the Python rules they replaced
    (tests/perf_ref.py) on random access sets, orders and inputs."""
    import tempfile
    from pathlib import Path

    import numpy as np
    from perf_ref import dead_writes_ref, noop_ref

    from airlean.hazard.access import write_input, write_side
    from airlean.report.perf import _ask
    rng = np.random.default_rng(7)
    seen = [0, 0]
    with tempfile.TemporaryDirectory() as tmp:
        for t in range(150):
            n = int(rng.integers(1, 24))
            accs = [None if rng.random() < 0.1 else _rand_acc(rng, ["B"], n, complete=rng.random() < 0.9)
                    for _ in range(int(rng.integers(1, 6)))]
            ords = {(i, j): bool(rng.random() < 0.85) for i in range(len(accs)) for j in range(len(accs)) if i < j}
            sides = [write_side(Path(tmp) / f"d{t}_{k}", a, "B") for k, a in enumerate(accs)]
            got = _ask("perf_dead", {"sides": sides, "n": n, "order": [[i, j, o] for (i, j), o in ords.items()]})
            ref = dead_writes_ref(n, accs, "B", lambda i, j: ords[(i, j)])
            assert [tuple(r) for r in got] == ref, t
            seen[0] += bool(ref)

            acc = _rand_acc(rng, ["P", "Q"], n)
            inputs = {}
            for bid, (fd, fs) in acc.final.items():
                data = fd.copy() if rng.random() < 0.7 else rng.integers(0, 3, len(fd)).astype(np.uint8)
                inputs[bid] = (data, rng.choice([0, 1], size=len(fd), p=[0.03, 0.97]).astype(np.uint8))
                if rng.random() < 0.5:
                    acc.final[bid] = (fd, np.ones_like(fs))
            if rng.random() < 0.5:
                acc.atomics.clear()
            bids = sorted(set(acc.writes) | set(acc.atomics))
            sides = []
            for k, bid in enumerate(bids):
                side = write_side(Path(tmp) / f"n{t}_{k}", acc, bid)
                if bid in acc.writes:
                    write_input(Path(tmp) / f"n{t}_{k}", side, inputs[bid])
                sides.append(side)
            got = _ask("perf_noop", sides) if sides else 0
            assert got == noop_ref(acc, inputs), t
            seen[1] += bool(got)
    assert min(seen) > 5, seen


def test_dead_writes_does_not_flag_when_unordered_reader_may_run_before_overwrite(tmp_path):
    """LBUG001: with partial order 0 -> 1, 0 -> 2, and 1 || 2, op 2 reading op 0's byte blocks (0, 1)."""
    import numpy as np
    from perf_ref import dead_writes_ref

    from airlean.hazard.access import Access, write_side
    from airlean.report.perf import _ask

    w0 = Access(writes={"B": np.array([1, 0], dtype=np.uint8)}, reads={}, complete=True)
    w1 = Access(writes={"B": np.array([1, 0], dtype=np.uint8)}, reads={}, complete=True)
    r2 = Access(writes={}, reads={"B": np.array([1, 0], dtype=np.uint8)}, complete=True)
    accs = [w0, w1, r2]
    ords = {(0, 1): True, (0, 2): True, (1, 2): False}
    sides = [write_side(tmp_path / f"fork_{k}", a, "B") for k, a in enumerate(accs)]
    got = _ask("perf_dead", {"sides": sides, "n": 2, "order": [[i, j, o] for (i, j), o in ords.items()]})
    ref = dead_writes_ref(2, accs, "B", lambda i, j: ords[(i, j)])
    assert got == [] and ref == []


# --------------------------------------------------------------------------- runtime occupancy & SIMD util

def _occ_dispatch(seq, kernel="k", tpt=(64, 1, 1), *, max_threads=1024, width=32, static_tg=256, dyn_tg=None):
    return Dispatch(
        kernel=kernel,
        library_kind="source",
        source=FACT_SRC,
        dispatch_kind="threadgroups",
        grid=(4, 1, 1),
        threads_per_threadgroup=tpt,
        threadgroup_memory=dyn_tg or {},
        seq=seq,
        pid=1,
        origin="rec:pid=1",
        buffers=[BufferBinding(0, 1024, buffer_id="Y", alloc_length=1024, data=bytes(1024), data_valid=True)],
        extra={
            "pipeline_stats": {
                "max_total_threads_per_threadgroup": max_threads,
                "thread_execution_width": width,
                "static_threadgroup_memory_length": static_tg,
            }
        },
    )


def test_perf_occupancy_and_simd_util_extraction(tmp_path, monkeypatch, capsys):
    """perf-occupancy reports exact MTLComputePipelineState facts + static/dynamic TG memory;
    perf-simd-util fires only when threads_per_threadgroup is not a multiple of threadExecutionWidth."""
    d_unaligned = _occ_dispatch(0, kernel="odd_k", tpt=(17, 1, 1), max_threads=512, width=32,
                                static_tg=256, dyn_tg={"0": 128, "1": 64})
    d_aligned32 = _occ_dispatch(1, kernel="even32", tpt=(32, 1, 1), max_threads=1024, width=32,
                                static_tg=0, dyn_tg={"0": 64})
    d_aligned64 = _occ_dispatch(2, kernel="even64", tpt=(8, 8, 1), max_threads=1024, width=32,
                                static_tg=512, dyn_tg={})
    d_no_stats = _launch(3, kernel="strided", n=64, tpt=17)  # no pipeline_stats -> never guessed

    notes = perf.occupancy([d_unaligned, d_aligned32, d_aligned64, d_no_stats])
    occ = {n.kernel: n for n in notes if n.kind == "perf-occupancy"}
    simd = {n.kernel: n for n in notes if n.kind == "perf-simd-util"}

    assert set(occ) == {"odd_k", "even32", "even64"}
    assert "strided" not in occ and "strided" not in simd

    q_odd = occ["odd_k"].quantity
    assert q_odd["max_total_threads_per_threadgroup"] == 512
    assert q_odd["thread_execution_width"] == 32
    assert q_odd["static_threadgroup_memory_length"] == 256
    assert q_odd["dynamic_threadgroup_memory_bytes"] == 192
    assert q_odd["total_threadgroup_memory_bytes"] == 448
    assert q_odd["tg_threads"] == 17
    assert q_odd["launches"] == 1

    q_e64 = occ["even64"].quantity
    assert q_e64["tg_threads"] == 64
    assert q_e64["total_threadgroup_memory_bytes"] == 512
    assert q_e64["dynamic_threadgroup_memory_bytes"] == 0

    # Only the unaligned 17-thread launch emits perf-simd-util; aligned 32 and 64 emit zero waste.
    assert list(simd) == ["odd_k"]
    qs = simd["odd_k"].quantity
    assert qs["tg_threads"] == 17
    assert qs["thread_execution_width"] == 32
    assert qs["simd_groups"] == 1
    assert qs["active_lanes"] == 17
    assert qs["total_lanes"] == 32
    assert qs["wasted_lanes"] == 15
    assert abs(qs["utilization"] - (17 / 32)) < 1e-12

    # End-to-end `airlean perf --no-gpu` renders both note kinds in text and .perf.jsonl and exits 0.
    rec = _rec(tmp_path, [d_unaligned, d_aligned32, d_aligned64])
    monkeypatch.setattr(perf, "facts", lambda *a, **kw: ([], []))
    assert cli.main(["perf", str(rec), "--no-gpu"]) == 0
    out = capsys.readouterr().out
    assert "occupancy: odd_k" in out and "tg_mem=448 B" in out
    assert "simd util: odd_k" in out and "17/32 active lanes" in out and "53.1%" in out
    assert "15 idle lanes" in out
    assert "simd util: even32" not in out and "simd util: even64" not in out

    head, *rows = _lines(perf.path_of(rec))
    assert head["schema"] == "airlean-perf"
    assert {r["kind"] for r in rows} == {"perf-occupancy", "perf-simd-util"}
    assert [r["kernel"] for r in rows if r["kind"] == "perf-simd-util"] == ["odd_k"]


def test_perf_occupancy_and_simd_util_never_affect_findings_or_exit_code(tmp_path, monkeypatch):
    """Strict isolation: perf-occupancy / perf-simd-util stay in the PerfNote channel and never
    create a Finding or change --fail-on / exit codes."""
    from airlean.dispatch import KINDS
    assert "perf-occupancy" not in KINDS and "perf-simd-util" not in KINDS

    # Clean in-bounds kernel with deliberately unaligned TG (17 threads) + heavy TG memory.
    d = _occ_dispatch(0, kernel="ones", tpt=(17, 1, 1), max_threads=256, width=32,
                      static_tg=4096, dyn_tg={"0": 2048})
    rec = _rec(tmp_path, [d])
    monkeypatch.setattr(perf, "facts", lambda *a, **kw: ([], []))
    out_plain = tmp_path / "plain.json"
    out_perf = tmp_path / "perf.json"
    base = ["analyze", str(rec), "--no-gpu", "--no-sem", "--no-cache", "--workers", "1", "--fail-on", "suspect"]
    rc_plain = cli.main(base + ["--json", str(out_plain)])
    rc_perf = cli.main(base + ["--json", str(out_perf), "--perf"])
    assert rc_plain == 0 and rc_perf == 0
    doc_plain = json.loads(out_plain.read_text())
    doc_perf = json.loads(out_perf.read_text())
    assert doc_plain["findings"] == [] and doc_perf["findings"] == []
    assert doc_plain["exit_code"] == 0 and doc_perf["exit_code"] == 0
    _, *rows = _lines(perf.path_of(rec))
    assert {r["kind"] for r in rows} == {"perf-occupancy", "perf-simd-util"}


def test_perf_diff_occupancy_and_simd_util_regressions(tmp_path, capsys):
    """perf.diff() detects max_total_threads_per_threadgroup drops (1024 -> 512), threadgroup
    memory increases, and SIMD utilization regressions/improvements across .perf.jsonl snapshots."""
    old_notes = perf.occupancy([
        _occ_dispatch(0, kernel="matmul", tpt=(64, 1, 1), max_threads=1024, width=32,
                      static_tg=1024, dyn_tg={"0": 1024}),
        _occ_dispatch(1, kernel="odd_k", tpt=(24, 1, 1), max_threads=1024, width=32,
                      static_tg=0, dyn_tg={}),
        _occ_dispatch(2, kernel="becomes_odd", tpt=(32, 1, 1), max_threads=1024, width=32,
                      static_tg=0, dyn_tg={}),
    ])
    new_notes = perf.occupancy([
        _occ_dispatch(0, kernel="matmul", tpt=(64, 1, 1), max_threads=512, width=32,
                      static_tg=2048, dyn_tg={"0": 2048}),
        _occ_dispatch(1, kernel="odd_k", tpt=(17, 1, 1), max_threads=1024, width=32,
                      static_tg=0, dyn_tg={}),
        _occ_dispatch(2, kernel="becomes_odd", tpt=(17, 1, 1), max_threads=1024, width=32,
                      static_tg=0, dyn_tg={}),
    ])
    p_old = perf.write(tmp_path / "old.jsonl", old_notes, [], {"gpu": "Apple M4 Pro"})
    p_new = perf.write(tmp_path / "new.jsonl", new_notes, [], {"gpu": "Apple M4 Pro"})

    res = perf.diff(p_old, p_new)
    assert res["tiered"] is False
    occ_by_k = {r["kernel"]: r for r in res["occupancy"]}
    assert "matmul" in occ_by_k
    m = occ_by_k["matmul"]
    assert m["old_max_total_threads_per_threadgroup"] == 1024
    assert m["new_max_total_threads_per_threadgroup"] == 512
    assert m["delta_max_total_threads_per_threadgroup"] == -512
    assert m["old_total_threadgroup_memory_bytes"] == 2048
    assert m["new_total_threadgroup_memory_bytes"] == 4096
    assert m["delta_total_threadgroup_memory_bytes"] == 2048
    assert "odd_k" not in occ_by_k  # unchanged max_threads / tg_mem

    simd_by_k = {r["kernel"]: r for r in res["simd_util"]}
    assert set(simd_by_k) == {"odd_k", "becomes_odd"}
    o = simd_by_k["odd_k"]
    assert abs(o["old_utilization"] - (24 / 32)) < 1e-12
    assert abs(o["new_utilization"] - (17 / 32)) < 1e-12
    assert o["old_wasted_lanes"] == 8 and o["new_wasted_lanes"] == 15
    assert o["delta_wasted_lanes"] == 7

    b = simd_by_k["becomes_odd"]
    assert b["status"] == "both"
    assert abs(b["old_utilization"] - 1.0) < 1e-12 and b["old_wasted_lanes"] == 0
    assert abs(b["new_utilization"] - (17 / 32)) < 1e-12 and b["new_wasted_lanes"] == 15

    assert cli.main(["perf", "diff", str(p_old), str(p_new)]) == 0
    txt = capsys.readouterr().out
    assert "max_threads/tg 1024 -> 512 (-512)" in txt
    assert "tg_mem 2048 B -> 4096 B (+2048 B)" in txt
    assert "simd util odd_k" in txt and "simd util becomes_odd" in txt


@pytest.mark.gpu
def test_live_record_captures_pipeline_stats_and_emits_occupancy_simd_notes(tmp_path):
    """Live Apple Silicon GPU test: record two dispatches of a Metal kernel with static + dynamic
    threadgroup memory (17 threads/TG and 64 threads/TG), verify interpose.m captures real
    MTLComputePipelineState properties, and verify perf.py emits perf-occupancy on both and
    perf-simd-util ONLY on the 17-thread dispatch."""
    import sys

    from airlean.gpu.runner import run_on_gpu
    from airlean.record.recorder import record

    prog = r"""
import Metal
SRC = '''#include <metal_stdlib>
using namespace metal;
kernel void occ_probe(device float* out [[buffer(0)]],
                      threadgroup float* dyn_tg [[threadgroup(0)]],
                      uint lid [[thread_position_in_threadgroup]],
                      uint gid [[thread_position_in_grid]]) {
    threadgroup float static_tg[64];
    static_tg[lid & 63u] = float(gid);
    dyn_tg[lid & 31u] = float(lid);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    out[gid] = static_tg[lid & 63u] + dyn_tg[lid & 31u];
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
fn = lib.newFunctionWithName_("occ_probe")
pso, err = dev.newComputePipelineStateWithFunction_error_(fn, None)
assert pso is not None, err
buf = dev.newBufferWithLength_options_(64 * 4, Metal.MTLResourceStorageModeShared)
q = dev.newCommandQueue()
cb = q.commandBuffer()
enc = cb.computeCommandEncoder()
enc.setComputePipelineState_(pso)
enc.setBuffer_offset_atIndex_(buf, 0, 0)
enc.setThreadgroupMemoryLength_atIndex_(128, 0)
enc.dispatchThreadgroups_threadsPerThreadgroup_(Metal.MTLSizeMake(1, 1, 1), Metal.MTLSizeMake(17, 1, 1))
enc.dispatchThreadgroups_threadsPerThreadgroup_(Metal.MTLSizeMake(1, 1, 1), Metal.MTLSizeMake(64, 1, 1))
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
"""
    rec = tmp_path / "live_occ.jsonl"
    ds = record([sys.executable, "-c", prog], rec)
    assert len(ds) == 2

    for d in ds:
        ps = d.extra.get("pipeline_stats")
        assert isinstance(ps, dict), d.extra
        assert ps["max_total_threads_per_threadgroup"] > 0
        assert ps["thread_execution_width"] == 32
        assert ps["static_threadgroup_memory_length"] >= 256
        assert d.threadgroup_memory == {"0": 128}

    # Live Stage A runner exposes identical official MTLComputePipelineState properties.
    g = run_on_gpu(ds[0], isolate=False)
    assert g.status == "ok", g.error
    assert g.pipeline_stats == ds[0].extra["pipeline_stats"]

    notes = perf.occupancy(ds)
    occ = sorted((n for n in notes if n.kind == "perf-occupancy"), key=lambda n: n.quantity["tg_threads"])
    simd = [n for n in notes if n.kind == "perf-simd-util"]

    assert [n.quantity["tg_threads"] for n in occ] == [17, 64]
    for n in occ:
        q = n.quantity
        assert q["thread_execution_width"] == 32
        assert q["static_threadgroup_memory_length"] >= 256
        assert q["dynamic_threadgroup_memory_bytes"] == 128
        assert q["total_threadgroup_memory_bytes"] == q["static_threadgroup_memory_length"] + 128

    # Only the 17-thread dispatch produces perf-simd-util (64 is aligned to 32 -> 0 idle lanes).
    assert len(simd) == 1
    qs = simd[0].quantity
    assert qs["tg_threads"] == 17
    assert qs["thread_execution_width"] == 32
    assert qs["simd_groups"] == 1
    assert qs["active_lanes"] == 17
    assert qs["total_lanes"] == 32
    assert qs["wasted_lanes"] == 15
    assert abs(qs["utilization"] - (17 / 32)) < 1e-12


