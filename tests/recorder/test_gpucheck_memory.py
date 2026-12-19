"""Stage A (airlean.gpu.check): phase 1 hands each validation replay to the workers as it goes,
so a long recording never holds the reconstructed inputs of every launch at once (llama.cpp:
11 GB). GPU-free: the GPU runs are stubbed."""
from __future__ import annotations

from airlean.dispatch import BufferBinding, Dispatch
from airlean.gpu import check as gpucheck
from airlean.gpu import runner


def test_validation_replays_do_not_pile_up(monkeypatch):
    validated, plain_at = set(), []

    def plain(d, **kw):
        plain_at.append(d.seq - len(validated))     # launches handed over, not yet validated
        return runner.GpuResult(buffers_out={0: bytes(64)})

    def validate(self, d, **kw):
        validated.add(d.seq)
        return runner.GpuResult()

    monkeypatch.setattr(runner, "run_on_gpu", plain)
    monkeypatch.setattr(gpucheck.ValidationWorker, "run", validate)
    monkeypatch.setattr(gpucheck.ValidationWorker, "close", lambda self: None)
    ds = [Dispatch(kernel="k", source="kernel void k() {}", seq=i, dispatch_kind="threads",
                   buffers=[BufferBinding(0, 64, data=bytes(64), data_valid=True, buffer_id="b")])
          for i in range(40)]
    res = gpucheck.check_dispatches(ds, dedupe=False, workers=2)
    assert [r.status for r in res] == ["ok"] * 40 and validated == set(range(40))
    assert max(plain_at) <= 2 * 2 + 1


def test_bindings_of_one_buffer_share_their_reconstructed_bytes(monkeypatch):
    """llama.cpp binds one large buffer at several offsets of a launch: the reconstructed
    inputs hold its bytes once, not once per binding (each binding reaches the buffer's end)."""
    import pickle
    import tracemalloc

    from airlean.hazard import Op, Trace
    size, n = 1 << 20, 8
    pattern = bytes(range(256)) * (size // 256)
    monkeypatch.setattr(runner, "run_on_gpu", lambda d, **kw: runner.GpuResult(
        buffers_out={b.index: pattern[b.offset:] for b in d.buffers}))
    offs = [i * size // n for i in range(n)]
    ds = [Dispatch(kernel=f"k{s}", source="//", pid=7, seq=s, command_buffer=1, dispatch_kind="threads",
                   buffers=bufs) for s, bufs in enumerate([
                       [BufferBinding(0, size, data=bytes(size), data_valid=True, buffer_id="S")],
                       [BufferBinding(i, size - o, offset=o, buffer_id="S") for i, o in enumerate(offs)]])]
    events = {(7, 0): Trace(7, 0, ops=[Op(i, 7, 0, 1, "dispatch", seq=i) for i in range(2)])}
    tracemalloc.start()
    try:
        _c1, c2 = gpucheck.check_dispatches(ds, validate=False, events=events)
        held = tracemalloc.get_traced_memory()[0]
    finally:
        tracemalloc.stop()
    assert c2.inputs_exact and [bytes(c2.inputs[i]) for i in range(n)] == [pattern[o:] for o in offs]
    assert held < 2 * size          # one copy of the buffer, not one per binding (4.5x its size)
    # the launch the interpreter runs reads (and pickles, for a worker process) plain bytes
    d2 = pickle.loads(pickle.dumps(gpucheck.with_reconstructed_inputs(ds[1], c2)))
    assert all(b.exact() and b.data == pattern[b.offset:] for b in d2.buffers)


def test_a_replay_request_leaves_out_snapshots_its_inputs_replace():
    """The stale snapshot of a binding whose input replaces all of it is not sent to the
    worker (it is written first and then overwritten); other snapshots are."""
    d = Dispatch(kernel="k", source="//", dispatch_kind="threads", buffers=[
        BufferBinding(0, 8, data=bytes(8), buffer_id="a"),
        BufferBinding(1, 8, data=bytes(8), buffer_id="b"),
        BufferBinding(2, 8, data=bytes(8), buffer_id="c")])
    req = runner._request(d, "source", "//", {0: memoryview(bytes(8)), 1: b"\1" * 4}, 1, True, False)
    assert [b["data"] is None for b in req["dispatch"]["buffers"]] == [True, False, False]
    assert d.buffers[0].data == bytes(8)            # the caller's dispatch is not changed


def test_diffexec_keeps_reconstructed_inputs_of_the_selected_launches_only(monkeypatch):
    """Stage D on selected launches chains through the earlier launches of their command
    buffers but keeps the reconstructed inputs of the selected ones only."""
    import tracemalloc

    from airlean import analyze
    from airlean.gpu import diffexec
    from airlean.hazard import Op, Trace
    size, n = 1 << 20, 8
    monkeypatch.setattr(runner, "run_on_gpu", lambda d, **kw: runner.GpuResult(
        buffers_out={b.index: bytes([d.seq]) * b.length for b in d.buffers}))
    ds = [Dispatch(kernel="k", source="//", pid=7, seq=s, command_buffer=1, dispatch_kind="threads",
                   grid=(s + 1, 1, 1),
                   buffers=[BufferBinding(0, size, data=bytes(size), data_valid=s == 0, buffer_id="S")])
          for s in range(n)]
    monkeypatch.setattr(analyze, "recording_events", lambda rec: {
        (7, 0): Trace(7, 0, ops=[Op(i, 7, 0, 1, "dispatch", seq=i) for i in range(n)])})
    seen = []

    def diff(ds, **kw):
        seen.append(([d.buffers[0].data[:1] for d in ds], tracemalloc.get_traced_memory()[0]))
        return []
    monkeypatch.setattr(diffexec, "diff_dispatches", diff)
    tracemalloc.start()
    try:
        analyze.run_diffexec(ds, analyze.Options(), analyze.Analysis(), only={ds[-1].key()})
    finally:
        tracemalloc.stop()
    (got, held), = seen
    assert got == [bytes([n - 2])] and held < 3 * size
