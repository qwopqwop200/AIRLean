"""airlean.hazard: inter-dispatch ordering (dispatch-race), launch limits, failed command buffers.

Unit tests build an ordering trace by hand; the gpu tests record the synthetic Metal programs of
tests/hazard_programs.py and check the verdicts (positives and negatives)."""
import dataclasses
import json
from collections import defaultdict

import numpy as np
import pytest
from hazard_ref import lean_diff  # noqa: F401
from test_hazard_bind import kernels  # noqa: F401

from airlean import hazard
from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.record.reader import read_dispatches

# every access-set run is also run in the interpreter and must agree (hazard_ref.py)
pytestmark = pytest.mark.usefixtures("lean_diff")


# --------------------------------------------------------------------------- trace builder

class TraceBuilder:
    snapshots = False           # each binding holds a valid zero snapshot (_definite)

    def __init__(self, tmp_path, pid=7):
        self.tmp, self.pid, self.n, self.seq = tmp_path, pid, 0, 0
        self.ev, self.ds = [], []
        self.uids = {}

    def e(self, **kw):
        kw.update(n=self.n, pid=self.pid)
        self.n += 1
        self.ev.append(kw)

    def buffer(self, name, untracked=True, length=4096):
        uid = len(self.uids) + 1
        self.uids[name] = uid
        self.e(ev="buffer", buf=name, uid=uid, len=length, storage=0, heap=False,
               hazard="untracked" if untracked else "tracked")

    def dispatch(self, enc, cb, kernel, bufs):
        d = Dispatch(kernel=kernel, origin=f"rec:pid={self.pid}", seq=self.seq, command_buffer=cb,
                     grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
                     buffers=[BufferBinding(index=i, length=4096, buffer_id=b, alloc_length=4096)
                              for i, b in enumerate(bufs)])
        if self.snapshots:
            for b in d.buffers:
                b.data, b.data_valid = bytes(4096), True
        self.ds.append(d)
        self.e(ev="dispatch", seq=self.seq, enc=enc, cb=cb, bufs=[[b, self.uids[b]] for b in bufs],
               pso={"max_threads": 1024, "exec_width": 32, "static_tg": 0})
        self.seq += 1
        return d

    def write(self):
        rec = self.tmp / "rec.jsonl"
        rec.write_text("".join(d.to_json() + "\n" for d in self.ds))
        hazard.events_path(rec).write_text("".join(json.dumps(e) + "\n" for e in self.ev))
        return rec

    def findings(self, **kw):
        return hazard.check_recording(self.write(), sem=False, gpu=False, **kw)


def _concurrent(tb, between=None, concurrent=True):
    tb.buffer("X"); tb.buffer("Y")
    tb.e(ev="cb", cb=1, q=100, unretained=1)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=concurrent)
    tb.dispatch(10, 1, "writer", ["X"])
    if between:
        between(tb)
    tb.dispatch(10, 1, "reader", ["X", "Y"])
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1)
    tb.e(ev="complete", cb=1, status=4)


def _races(fs):
    return [f for f in fs if f.kind == "dispatch-race"]


def test_concurrent_encoder_without_barrier_is_a_candidate(tmp_path):
    tb = TraceBuilder(tmp_path)
    _concurrent(tb)
    rs = _races(tb.findings())
    assert len(rs) == 1 and rs[0].tier == SUSPECT          # buffer level only (sem=False)
    assert rs[0].details["relation"] == "concurrent-encoder"
    assert (rs[0].details["seq_a"], rs[0].details["seq_b"]) == (0, 1)


@pytest.mark.parametrize("between", [
    lambda tb: tb.e(ev="barrier", enc=10, cb=1, scope=1),                       # buffers scope
    lambda tb: tb.e(ev="barrier", enc=10, cb=1, scope=3),                       # buffers|textures
    lambda tb: tb.e(ev="barrier", enc=10, cb=1, resources=[["X", 1]]),          # the resource
])
def test_barriers_order_a_concurrent_encoder(tmp_path, between):
    tb = TraceBuilder(tmp_path)
    _concurrent(tb, between)
    assert _races(tb.findings()) == []


@pytest.mark.parametrize("between", [
    lambda tb: tb.e(ev="barrier", enc=10, cb=1, scope=2),                       # textures only
    lambda tb: tb.e(ev="barrier", enc=10, cb=1, resources=[["Y", 2]]),          # another resource
])
def test_partial_barriers_are_never_definite(tmp_path, between):
    tb = TraceBuilder(tmp_path)
    _concurrent(tb, between)
    rs = _races(tb.findings())
    assert [r.details["relation"] for r in rs] == ["concurrent-encoder-partial-barrier"]
    assert not any(hazard.OBSERVED_UNORDERED[("concurrent-encoder-partial-barrier", d)] for d in ("RAW", "WAR", "WAW"))


def test_serial_encoder_is_ordered(tmp_path):
    tb = TraceBuilder(tmp_path)
    _concurrent(tb, concurrent=False)
    assert _races(tb.findings()) == []


def _two_cbs(tb, *, untracked=True, sync=None, queue2=False):
    tb.buffer("X", untracked); tb.buffer("Y", untracked)
    tb.e(ev="cb", cb=1, q=100, unretained=0)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=False)
    tb.dispatch(10, 1, "writer", ["X"])
    if sync == "fence":
        tb.e(ev="fence_update", enc=10, cb=1, fence=55)
    tb.e(ev="end", enc=10, cb=1)
    if sync == "event":
        tb.e(ev="signal", cb=1, event=66, value=3)
    tb.e(ev="commit", cb=1)
    if sync == "host":
        tb.e(ev="host_wait", cb=1, status=4)
    if sync == "weak":
        tb.e(ev="complete", cb=1, status=4)
    tb.e(ev="cb", cb=2, q=200 if queue2 else 100, unretained=0)
    if sync == "event":
        tb.e(ev="wait", cb=2, event=66, value=2)
    tb.e(ev="enc", enc=20, cb=2, kind="compute", concurrent=False)
    if sync == "fence":
        tb.e(ev="fence_wait", enc=20, cb=2, fence=55)
    tb.dispatch(20, 2, "reader", ["X", "Y"])
    tb.e(ev="end", enc=20, cb=2)
    tb.e(ev="commit", cb=2)


@pytest.mark.parametrize("sync", ["fence", "event", "host"])
def test_cross_command_buffer_synchronisation(tmp_path, sync):
    tb = TraceBuilder(tmp_path)
    _two_cbs(tb, sync=sync)
    assert _races(tb.findings()) == []


@pytest.mark.parametrize("queue_order,ordered", [("commit", True), ("enqueue", True), ("", False)])
def test_fence_update_encoded_after_the_wait_orders_by_queue_order(tmp_path, queue_order, ordered):
    """The waiting command buffer is encoded first, the updating one is ahead of it in the
    queue (committed or explicitly enqueued first): the GPU meets the update first, so the
    fence orders the pair. Only when the update is behind the wait in both the call order and
    the queue does it order nothing (a false unordered pair before)."""
    tb = TraceBuilder(tmp_path)
    tb.buffer("X"); tb.buffer("Y")
    tb.e(ev="cb", cb=2, q=100, unretained=0)
    tb.e(ev="enc", enc=20, cb=2, kind="compute", concurrent=False)
    tb.e(ev="fence_wait", enc=20, cb=2, fence=55)
    tb.dispatch(20, 2, "reader", ["X", "Y"])
    tb.e(ev="end", enc=20, cb=2)
    tb.e(ev="cb", cb=1, q=100, unretained=0)
    if queue_order == "enqueue":
        tb.e(ev="enqueue", cb=1)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=False)
    tb.dispatch(10, 1, "writer", ["X"])
    tb.e(ev="fence_update", enc=10, cb=1, fence=55)
    tb.e(ev="end", enc=10, cb=1)
    for cb in ((1, 2) if queue_order == "commit" else (2, 1)):
        tb.e(ev="commit", cb=cb)
    assert (_races(tb.findings()) == []) == ordered


def test_cross_command_buffer_untracked_without_sync(tmp_path):
    tb = TraceBuilder(tmp_path)
    _two_cbs(tb)
    rs = _races(tb.findings())
    assert [r.details["relation"] for r in rs] == ["cross-command-buffer"]


@pytest.mark.parametrize("sync", ["", "host", "fence"])
def test_never_committed_command_buffer_is_not_a_race(tmp_path, sync):
    """MLX test_fast_sdpa recording killed at the size cap (2 'CONFIRMED' cross-command-buffer
    races): the last command buffer was still being encoded, so it has no commit (it never ran)
    and its encoder has no endEncoding, where MLX encodes its fence waits. A host wait on the
    earlier command buffer only counts before the later commit, which never came."""
    tb = TraceBuilder(tmp_path)
    _two_cbs(tb, sync=sync)
    cut = next(i for i, e in enumerate(tb.ev) if e["ev"] == "dispatch" and e["cb"] == 2)
    tb.ev = [e for e in tb.ev[:cut + 1] if e["ev"] != "fence_wait"]     # truncated trace
    assert _races(tb.findings()) == []


def test_cross_queue_and_tracked(tmp_path):
    tb = TraceBuilder(tmp_path)
    _two_cbs(tb, queue2=True)
    assert [r.details["relation"] for r in _races(tb.findings())] == ["cross-queue"]
    tb2 = TraceBuilder(tmp_path)
    _two_cbs(tb2, untracked=False)
    assert _races(tb2.findings()) == []               # Metal orders tracked resources


def test_completed_before_commit_is_only_serialised(tmp_path):
    # the earlier command buffer had completed (recorder's handler) before the later commit:
    # the program may have synchronised in a way the recorder does not see -> never DEFINITE
    tb = TraceBuilder(tmp_path)
    _two_cbs(tb, sync="weak")
    rs = _races(tb.findings())
    assert [r.details["relation"] for r in rs] == ["cross-command-buffer-serialized"]


@pytest.mark.parametrize("complete", [False, True])
def test_reverse_completed_before_commit_is_only_serialised(tmp_path, monkeypatch, complete):
    """The same in the other direction: b, encoded after a, is committed first and its command
    buffer had completed before a's was committed (a completion handler that signals a
    semaphore the program waits on before committing a orders them; the recorder does not see
    it). Never DEFINITE; it was."""
    _definite(monkeypatch, ("RAW", "WAR"))
    tb = TraceBuilder(tmp_path)
    tb.buffer("X")
    for cb in (1, 3):
        tb.e(ev="cb", cb=cb, q=100, unretained=0)
        tb.e(ev="enc", enc=cb * 10, cb=cb, kind="compute", concurrent=False)
        tb.dispatch(cb * 10, cb, f"k{cb}", ["X"])
        tb.e(ev="end", enc=cb * 10, cb=cb)
    tb.e(ev="commit", cb=3)
    if complete:
        tb.e(ev="complete", cb=3, status=4)
    tb.e(ev="commit", cb=1)
    (r,) = _races(tb.findings())
    assert (r.details["relation"], r.tier) == (
        ("cross-command-buffer-serialized", SUSPECT) if complete else ("cross-command-buffer", DEFINITE))


def test_event_value_too_small_does_not_order(tmp_path):
    tb = TraceBuilder(tmp_path)
    _two_cbs(tb, sync="event")
    for e in tb.ev:
        if e["ev"] == "wait":
            e["value"] = 9                     # waits for 9, the signal sets 3
    assert len(_races(tb.findings())) == 1


def _cmdorder(tb, name, sync=True):
    """The four orderings lean/AIRLean/Hazard/CmdOrder.lean showed missing (docs/lean.md): operation a
    (command buffer 1, queue 100) and b (command buffer 3, queue 200 or 100) on untracked X;
    the program orders them in every case. sync=False drops the step that orders them."""
    tb.buffer("X")

    def cb(n, q, *before):
        tb.e(ev="cb", cb=n, q=q, unretained=0)
        for e in before:
            tb.e(**e)
        tb.e(ev="enc", enc=n * 10, cb=n, kind="compute", concurrent=False)
        tb.dispatch(n * 10, n, f"k{n}", ["X"])
        tb.e(ev="end", enc=n * 10, cb=n)
    wait = [dict(ev="wait", cb=3, event=7, value=1)] if sync else []
    if name == "reverse-event":         # b, encoded first, waits for the event a signals
        cb(3, 200, *wait)
        tb.e(ev="commit", cb=3)
        cb(1, 100)
        tb.e(ev="signal", cb=1, event=7, value=1)
        tb.e(ev="commit", cb=1)
        return
    if name == "reverse-host":          # b is committed and waited for before a is committed
        cb(1, 100)
        cb(3, 100)
        tb.e(ev="commit", cb=3)
        if sync:
            tb.e(ev="host_wait", cb=3, status=4)
        tb.e(ev="commit", cb=1)
        return
    cb(1, 100)
    cb(3, 200, *wait)
    tb.e(ev="commit", cb=3)
    tb.e(ev="commit", cb=1)
    tb.e(ev="host_wait", cb=1, status=4)
    if name == "host-then-event":       # the host saw a finish, then commits a signalling cb
        tb.e(ev="cb", cb=2, q=100, unretained=0)
        tb.e(ev="signal", cb=2, event=7, value=1)
        tb.e(ev="commit", cb=2)
    else:                               # host-signal: setSignaledValue: releases b's wait
        tb.e(ev="host_signal", event=7, value=1)


@pytest.mark.parametrize("name", ["reverse-event", "host-then-event", "host-signal", "reverse-host"])
def test_cmdorder_orderings_are_not_races(tmp_path, name):
    tb = TraceBuilder(tmp_path)
    _cmdorder(tb, name)
    assert _races(tb.findings()) == []
    twin = TraceBuilder(tmp_path / "twin")
    (tmp_path / "twin").mkdir()
    _cmdorder(twin, name, sync=False)
    assert len(_races(twin.findings())) == 1


def test_tracked_buffer_orders_in_queue_order(tmp_path, monkeypatch):
    """Hazard tracking orders the passes of one queue in the order the GPU runs them, the queue
    order: command buffer 2 is encoded after 1 but committed first, so its pass (t2) runs
    before 1's (t1, both write tracked T), and 1 signals the event 3 waits for. t2 -> t1 ->
    signal -> x orders the pair t2, x on untracked U. The pass edges followed the encoding order
    (t1 -> t2) and the pair was DEFINITE (found by the CmdOrder differential test)."""
    _definite(monkeypatch)
    tb = TraceBuilder(tmp_path)
    tb.buffer("T", untracked=False); tb.buffer("U")
    tb.e(ev="cb", cb=1, q=100, unretained=0)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=False)
    tb.dispatch(10, 1, "t1", ["T"])
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="signal", cb=1, event=66, value=1)
    tb.e(ev="cb", cb=2, q=100, unretained=0)
    tb.e(ev="enc", enc=20, cb=2, kind="compute", concurrent=False)
    tb.dispatch(20, 2, "t2", ["T", "U"])
    tb.e(ev="end", enc=20, cb=2)
    tb.e(ev="commit", cb=2)
    tb.e(ev="commit", cb=1)
    tb.e(ev="cb", cb=3, q=200, unretained=0)
    tb.e(ev="wait", cb=3, event=66, value=1)
    tb.e(ev="enc", enc=30, cb=3, kind="compute", concurrent=False)
    tb.dispatch(30, 3, "x", ["U"])
    tb.e(ev="end", enc=30, cb=3)
    tb.e(ev="commit", cb=3)
    assert _races(tb.findings()) == []


@pytest.mark.parametrize("sync", ["host_wait", "complete"])
def test_completion_then_host_step_is_at_least_serialised(tmp_path, monkeypatch, sync):
    """a's command buffer finished, then the program committed command buffer 2, whose signal
    releases b (committed before that). Seen by the program (host_wait): ordered. Seen only by
    the recorder (complete): the program may have waited on a semaphore its completion handler
    signals, so the pair is -serialized (SUSPECT); it was DEFINITE (found by the CmdOrder
    differential test: the "weak" answer followed no host step)."""
    _definite(monkeypatch)
    tb = TraceBuilder(tmp_path)
    tb.buffer("X")
    tb.e(ev="cb", cb=1, q=100, unretained=0)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=False)
    tb.dispatch(10, 1, "a", ["X"])
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1)
    tb.e(ev="cb", cb=3, q=200, unretained=0)
    tb.e(ev="wait", cb=3, event=7, value=1)
    tb.e(ev="enc", enc=30, cb=3, kind="compute", concurrent=False)
    tb.dispatch(30, 3, "b", ["X"])
    tb.e(ev="end", enc=30, cb=3)
    tb.e(ev="commit", cb=3)
    tb.e(ev=sync, cb=1, status=4)
    tb.e(ev="cb", cb=2, q=100, unretained=0)
    tb.e(ev="signal", cb=2, event=7, value=1)
    tb.e(ev="commit", cb=2)
    rs = [(r.details["relation"], r.tier) for r in _races(tb.findings())]
    assert rs == ([] if sync == "host_wait" else [("cross-queue-serialized", SUSPECT)])


# a byte known to differ in each direction, as Verdict.witness holds it (HazardRules.Byte, then
# the offset; the bytes before are 0, as the snapshots of _definite show)
_WITNESS = {"RAW": [0, 1, 0, 1, 0, 0, True, True, 1, 1, 0, 0, 0, 1, 0, 1, 0],
            "WAR": [1, 0, 0, 0, 1, 0, True, True, 0, 0, 1, 1, 0, 1, 0, 1, 0],
            "WAW": [0, 1, 0, 0, 1, 0, True, True, 1, 1, 2, 1, 0, 1, 0, 1, 0]}


def _definite(monkeypatch, directions=("RAW",)):
    """Every candidate pair conflicts exactly at byte 0 (buffer-level traces have no access
    sets); the dispatches' snapshots hold the bytes before them (Lean reads them there)."""
    monkeypatch.setattr(TraceBuilder, "snapshots", True)
    monkeypatch.setattr(hazard.races, "decide", lambda *a, **k: hazard.Verdict(
        DEFINITE, "write/read", [(0, 4)], directions=list(directions),
        witness=[_WITNESS[d] for d in directions]))


def test_observed_unordered_table():
    """Relations measured to overlap on M4 in each direction (docs/apple-gpu.md 6,
    `hazards.ordering`, `ordering_war`, `ordering_waw`) back DEFINITE."""
    assert {k for k, v in hazard.OBSERVED_UNORDERED.items() if v} == {
        (rel, d) for rel in ("concurrent-encoder", "icb-call", "cross-encoder-mtl4",
                             "cross-command-buffer", "cross-queue")
        for d in ("RAW", "WAR", "WAW")}


@pytest.mark.gpu
@pytest.mark.parametrize("direction", ["RAW", "WAR", "WAW"])
def test_observed_unordered_on_this_gpu(direction):
    """The measurement behind OBSERVED_UNORDERED (eval/research/probes/hazards.py `ordering`), 5 runs
    per ordered control (never overlap); up to 30 per relation marked True (overlaps)."""
    from eval.research.probes import hazards as P
    cfgs = {"concurrent": ("concurrent-encoder", False), "two-cbs": ("cross-command-buffer", True),
            "two-queues": ("cross-queue", True), "serial": (None, True),
            "concurrent+barrier": (None, True), "two-cbs+event": (None, True)}
    for cfg, (rel, untracked) in cfgs.items():
        # Unordered setups stop at the first overlap; a busy GPU may need more than 5 runs.
        runs = []
        while len(runs) < (5 if rel is None else 30):
            runs.append(P._one(cfg, untracked, P.ITERS, direction))
            if rel is not None and runs[-1][1] > 0:
                break
        assert all(ok for ok, _s, _u in runs), cfg
        overlapped = sum(s > 0 for _ok, s, _u in runs)
        if rel is None:
            assert overlapped == 0, cfg
        else:
            assert hazard.OBSERVED_UNORDERED[(rel, direction)] and overlapped > 0, cfg


@pytest.mark.parametrize("directions,tier", [(["RAW"], DEFINITE), (["WAR"], DEFINITE),
                                             (["WAW"], DEFINITE), ([], SUSPECT)])
def test_unmeasured_direction_is_suspect(tmp_path, monkeypatch, directions, tier):
    """A conflict whose bytes back no direction (no witness) is SUSPECT."""
    _definite(monkeypatch, directions)
    tb = TraceBuilder(tmp_path)
    _concurrent(tb)
    (r,) = _races(tb.findings())
    assert r.tier == tier and r.details["directions"] == directions


@pytest.mark.parametrize("queue2", [False, True])
@pytest.mark.parametrize("fence_kernel", [None, "fence_wait", "fence_update"])
def test_fast_synch_fence_kernels_cap_cross_command_buffer_races(tmp_path, monkeypatch, queue2,
                                                                  fence_kernel):
    """MLX_METAL_FAST_SYNCH=1 orders streams with fence_update / fence_wait kernels on a shared
    word, not with events: a recording of tests/fixtures/hazard/mlx_two_streams.py gave 2
    DEFINITE cross-queue pairs that the default (event) build does not give."""
    _definite(monkeypatch)
    tb = TraceBuilder(tmp_path)
    _two_cbs(tb, queue2=queue2)
    if fence_kernel:
        tb.buffer("F")
        tb.e(ev="cb", cb=3, q=100, unretained=0)
        tb.e(ev="enc", enc=30, cb=3, kind="compute", concurrent=False)
        tb.dispatch(30, 3, fence_kernel, ["F"])
        tb.e(ev="end", enc=30, cb=3)
        tb.e(ev="commit", cb=3)
    rs = [r for r in _races(tb.findings()) if r.details["buffer"] == "X"]
    assert [r.details["relation"] for r in rs] == ["cross-queue" if queue2 else "cross-command-buffer"]
    assert rs[0].tier == (SUSPECT if fence_kernel else DEFINITE)
    if fence_kernel:
        assert "fast-synch" in rs[0].message


@pytest.mark.parametrize("queue2", [False, True])
def test_metal4_queue_caps_cross_command_buffer_races(tmp_path, monkeypatch, queue2):
    """A process with a Metal 4 queue may order its command buffers through that queue's
    events, which the trace does not hold (interpose.m, "Metal 4")."""
    _definite(monkeypatch)
    tb = TraceBuilder(tmp_path)
    tb.e(ev="mtl4", q=200)
    _two_cbs(tb, queue2=queue2)
    (r,) = [r for r in _races(tb.findings()) if r.details["buffer"] == "X"]
    assert r.tier == SUSPECT and "Metal 4" in r.message


@pytest.mark.parametrize("wait,ordered", [(1, True), (2, False), (None, True)])
def test_fast_synch_fence_kernels_order_streams(tmp_path, monkeypatch, wait, ordered):
    """fence_update(F, v) at the end of the writer's encoder, fence_wait(F, w)
    before the reader in another queue: ordered when v >= w (or a value is unknown). The fence
    word itself is never a pair. An unreleased wait leaves the pair, still capped at SUSPECT."""
    import struct

    from airlean.dispatch import BytesBinding
    _definite(monkeypatch)
    tb = TraceBuilder(tmp_path)
    tb.buffer("X"); tb.buffer("F")
    for cb, q, kern, value in ((1, 100, "fence_update", 1), (2, 200, "fence_wait", wait)):
        tb.e(ev="cb", cb=cb, q=q, unretained=0)
        tb.e(ev="enc", enc=cb * 10, cb=cb, kind="compute", concurrent=False)
        if cb == 1:
            tb.dispatch(10, 1, "writer", ["X"])
        f = tb.dispatch(cb * 10, cb, kern, ["F"])
        if value is not None:
            f.bytes_args = [BytesBinding(index=1, data=struct.pack("<I", value))]
        if cb == 2:
            tb.dispatch(20, 2, "reader", ["X"])
        tb.e(ev="end", enc=cb * 10, cb=cb)
        tb.e(ev="commit", cb=cb)
    rs = _races(tb.findings())
    assert [r.details["buffer"] for r in rs] == ([] if ordered else ["X"])
    assert all(r.tier == SUSPECT and "fast-synch" in r.message for r in rs)


@pytest.mark.parametrize("wait", [1, None])
def test_fast_synch_wait_released_by_a_higher_update_orders_backwards(tmp_path, monkeypatch, wait):
    """The reader's fence_wait(F, 1) is encoded first; the writer encoded later stores 2, the
    least value at or above 1, which releases it: the writer runs first. The check whether the
    later-encoded operation runs first only took an update of exactly the waited value, and none
    for an unknown one (found by the CmdOrder differential test)."""
    import struct

    from airlean.dispatch import BytesBinding
    _definite(monkeypatch)
    tb = TraceBuilder(tmp_path)
    tb.buffer("X"); tb.buffer("F")
    for cb, q, kern, value in ((2, 200, "fence_wait", wait), (1, 100, "fence_update", 2)):
        tb.e(ev="cb", cb=cb, q=q, unretained=0)
        tb.e(ev="enc", enc=cb * 10, cb=cb, kind="compute", concurrent=False)
        if cb == 1:
            tb.dispatch(10, 1, "writer", ["X"])
        f = tb.dispatch(cb * 10, cb, kern, ["F"])
        if value is not None:
            f.bytes_args = [BytesBinding(index=1, data=struct.pack("<I", value))]
        if cb == 2:
            tb.dispatch(20, 2, "reader", ["X"])
        tb.e(ev="end", enc=cb * 10, cb=cb)
        tb.e(ev="commit", cb=cb)
    assert _races(tb.findings()) == []


def test_exact_pairing_finds_pairs_far_apart(tmp_path, kernels):  # noqa: F811 - the fixture
    """A writer, then 60 readers ordered after it by an event, then an unsynced
    writer: hazardcheck pairs the first writer with the last one (an old 48-operation window
    lost it), and the ordered readers each with the last writer only."""
    from test_hazard_bind import kernel_text
    kernels["reader"] = kernel_text("reader", [(0, "read", 1, False)])
    kernels["writer"] = kernel_text("writer", [(0, "read_write", 1, False)])
    tb = TraceBuilder(tmp_path)
    tb.buffer("X")
    tb.e(ev="cb", cb=1, q=100, unretained=0)
    tb.e(ev="enc", enc=1, cb=1, kind="compute", concurrent=False)
    tb.dispatch(1, 1, "writer", ["X"])
    tb.e(ev="end", enc=1, cb=1)
    tb.e(ev="signal", cb=1, event=66, value=1)
    tb.e(ev="commit", cb=1)
    for cb in range(2, 63):
        tb.e(ev="cb", cb=cb, q=100, unretained=0)
        if cb < 62:
            tb.e(ev="wait", cb=cb, event=66, value=1)
        tb.e(ev="enc", enc=cb, cb=cb, kind="compute", concurrent=False)
        tb.dispatch(cb, cb, "reader" if cb < 62 else "writer", ["X"])
        tb.e(ev="end", enc=cb, cb=cb)
        tb.e(ev="commit", cb=cb)
    tb.write()
    traces = hazard.load_traces(hazard.events_path(tmp_path / "rec.jsonl"))
    (t,) = traces.values()
    dmap = hazard._dispatch_map(read_dispatches(tmp_path / "rec.jsonl", []), traces)
    notes: list = []
    ps = hazard.lean.pairs(t, dmap, notes)
    assert (0, 61) in {(p.a.seq, p.b.seq) for p in ps}
    assert len(ps) == 1 + 60 and {p.b.seq for p in ps} == {61} and notes == []


def _passes(tb, *, a_bufs, b_bufs, queue2=False):
    """Pass A (command buffer 1) and pass B (command buffer 2), no synchronisation."""
    tb.e(ev="cb", cb=1, q=100, unretained=0)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=False)
    a = tb.dispatch(10, 1, "pass_a", a_bufs)
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1)
    tb.e(ev="cb", cb=2, q=200 if queue2 else 100, unretained=0)
    tb.e(ev="enc", enc=20, cb=2, kind="compute", concurrent=False)
    b = tb.dispatch(20, 2, "pass_b", b_bufs)
    tb.e(ev="end", enc=20, cb=2)
    tb.e(ev="commit", cb=2)
    return a, b


def test_tracked_buffer_orders_passes_of_one_queue(tmp_path):
    """Measured (docs/apple-gpu.md 6): two passes of one queue that share a tracked buffer T
    are ordered as a whole, so their pair on untracked U is not a race. Without T in pass B it
    is; across queues tracking orders nothing and the tracked pair itself is a candidate."""
    def run(sub, **kw):
        (tmp_path / sub).mkdir()
        tb = TraceBuilder(tmp_path / sub)
        tb.buffer("T", untracked=False); tb.buffer("U")
        _passes(tb, **kw)
        return sorted((r.details["buffer"], r.details["relation"]) for r in _races(tb.findings()))
    assert run("same", a_bufs=["T", "U"], b_bufs=["T", "U"]) == []
    assert run("no_t", a_bufs=["T", "U"], b_bufs=["U"]) == [("U", "cross-command-buffer")]
    assert run("queues", a_bufs=["T", "U"], b_bufs=["T", "U"], queue2=True) == [
        ("T", "cross-queue-tracked"), ("U", "cross-queue")]


@pytest.mark.parametrize("first,queue2,tier", [
    ("blit", False, SUSPECT), ("blit", True, DEFINITE), ("dispatch", False, DEFINITE),
    ("both", False, SUSPECT), ("both", True, SUSPECT)])
def test_blit_pairs_are_definite_only_where_they_overlapped(tmp_path, monkeypatch, first, queue2, tier):
    """`hazards.ordering_blits` (docs/apple-gpu.md 6): a blit in a later command buffer or
    another queue overlapped a dispatch (50/50), a dispatch in a later command buffer of the
    same queue never overtook a blit ahead of it (0/50). Two blits were not measured. Both
    write the byte (WAW): no snapshot holds the byte before a blit."""
    _definite(monkeypatch, ("WAW",))
    tb = TraceBuilder(tmp_path)
    tb.buffer("X")
    for cb, kind in ((1, "dispatch" if first == "dispatch" else "blit"),
                     (2, "blit" if first in ("dispatch", "both") else "dispatch")):
        tb.e(ev="cb", cb=cb, q=200 if queue2 and cb == 2 else 100, unretained=0)
        tb.e(ev="enc", enc=cb * 10, cb=cb, kind="compute" if kind == "dispatch" else "blit",
             concurrent=False)
        if kind == "dispatch":
            tb.dispatch(cb * 10, cb, f"k{cb}", ["X"])
        else:
            tb.e(ev="blit", enc=cb * 10, cb=cb, op="fill", dst=["X", 1], dst_off=0, size=64, value=1)
        tb.e(ev="end", enc=cb * 10, cb=cb)
        tb.e(ev="commit", cb=cb)
    (r,) = _races(tb.findings())
    assert r.tier == tier and r.details["relation"] == ("cross-queue" if queue2 else "cross-command-buffer")


def test_unknown_queue_is_never_definite(tmp_path, monkeypatch):
    """A command buffer created outside the recorder's queue hooks has queue 0 (unknown): it
    may share a queue with the other pass, whose tracked buffer T would then order the pair on
    untracked U, but the trace cannot show it."""
    _definite(monkeypatch)
    tb = TraceBuilder(tmp_path)
    tb.buffer("T", untracked=False); tb.buffer("U")
    _passes(tb, a_bufs=["T", "U"], b_bufs=["T", "U"])
    next(e for e in tb.ev if e["ev"] == "cb" and e["cb"] == 2)["q"] = 0
    rs = {r.details["buffer"]: r for r in _races(tb.findings())}
    assert rs["U"].details["relation"] == "cross-queue" and rs["U"].tier == SUSPECT
    assert "queue is unknown" in rs["U"].message


@pytest.mark.parametrize("blit,measured", [(False, "1 of 50"), (True, "1 to 50 of 50")])
def test_tracked_buffers_across_queues_are_never_definite(tmp_path, monkeypatch, blit, measured):
    """The message cites what was measured for the pair's kind of operations: two dispatches
    1/50 (`hazards.ordering`), a dispatch and a blit up to 50/50 (`hazards.ordering_blits`)."""
    _definite(monkeypatch)
    tb = TraceBuilder(tmp_path)
    if blit:
        tb.buffer("X", untracked=False)
        for cb, q in ((1, 100), (2, 200)):
            tb.e(ev="cb", cb=cb, q=q, unretained=0)
            tb.e(ev="enc", enc=cb * 10, cb=cb, kind="compute" if cb == 1 else "blit", concurrent=False)
            if cb == 1:
                tb.dispatch(10, 1, "k1", ["X"])
            else:
                tb.e(ev="blit", enc=20, cb=2, op="fill", dst=["X", 1], dst_off=0, size=64, value=1)
            tb.e(ev="end", enc=cb * 10, cb=cb)
            tb.e(ev="commit", cb=cb)
    else:
        _two_cbs(tb, untracked=False, queue2=True)
    rs = _races(tb.findings())
    assert [(r.details["relation"], r.tier) for r in rs] == [("cross-queue-tracked", SUSPECT)]
    assert measured in rs[0].message


def test_tracked_pass_edges_use_object_identity(tmp_path):
    """ggml maps overlapping host memory as several no-copy MTLBuffers: a tracked buffer V that
    aliases T's memory is another object and orders nothing between passes on T."""
    tb = TraceBuilder(tmp_path)
    tb.buffer("T", untracked=False); tb.buffer("V", untracked=False); tb.buffer("U")
    _passes(tb, a_bufs=["T", "U"], b_bufs=["V", "U"])
    assert [r.details["relation"] for r in _races(tb.findings())] == ["cross-command-buffer"]


@pytest.mark.parametrize("seq,tier", [
    ("DD", DEFINITE), ("ID", DEFINITE), ("II", DEFINITE), ("IDI", DEFINITE), ("IID", DEFINITE),
    ("DI", SUSPECT), ("DID", SUSPECT), ("DII", SUSPECT)])
def test_icb_commands_in_a_concurrent_encoder(tmp_path, monkeypatch, seq, tier):
    """`hazards.ordering_icb` (docs/apple-gpu.md 6): in a concurrent encoder, a
    pair whose earlier operation is an indirect command buffer command (I) overlapped in every
    direction; work after an ICB command that follows an ordinary dispatch (D) never overlapped
    that dispatch. The writer is the first operation, the reader the last, those between write
    another buffer."""
    _definite(monkeypatch)
    tb = TraceBuilder(tmp_path)
    tb.buffer("Z")

    def between(t):
        for i, op in enumerate(seq[1:-1], 1):
            d = t.dispatch(10, 1, "other", ["Z"])
            d.origin += f" icb(range cmd={i})" if op == "I" else ""
    _concurrent(tb, between)
    for d, op in zip((tb.ds[0], tb.ds[-1]), (seq[0], seq[-1])):
        d.origin += " icb(range cmd=0)" if op == "I" else ""
    rs = [r for r in _races(tb.findings()) if r.details["buffer"] == "X"]
    assert [(r.details["relation"], r.tier) for r in rs] == [("concurrent-encoder", tier)]
    assert (tier == SUSPECT) == ("indirect command buffer command" in rs[0].message)


@pytest.mark.parametrize("barrier", [False, True])
def test_icb_set_barrier_orders_its_commands(tmp_path, monkeypatch, barrier):
    """Two commands of one ICB in a concurrent encoder; the recorder writes the
    second command's setBarrier as a barrier event before its dispatch."""
    _definite(monkeypatch)
    tb = TraceBuilder(tmp_path)
    _concurrent(tb, (lambda t: t.e(ev="barrier", enc=10, cb=1, scope=3, icb=1)) if barrier else None)
    for i, d in enumerate(tb.ds):
        d.origin += f" icb(range cmd={i})"
    rs = _races(tb.findings())
    assert [(r.details["relation"], r.tier) for r in rs] == (
        [] if barrier else [("concurrent-encoder", DEFINITE)])


@pytest.mark.parametrize("calls,barrier,expect", [
    ((1, 1), False, [("icb-call", DEFINITE)]), ((1, 2), False, []), ((1, 1), True, []),
    ((None, None), False, [])])
def test_icb_commands_of_one_call_in_a_serial_encoder(tmp_path, monkeypatch, calls, barrier, expect):
    """Two commands of one executeCommandsInBuffer call (`icb_call` on their dispatch events)
    overlapped in a serial encoder (`hazards.ordering_icb`: 50/50): unordered, `icb-call`,
    DEFINITE. Two calls, a setBarrier between them, or a recording without call numbers (older
    than format 2.1): ordered."""
    _definite(monkeypatch)
    tb = TraceBuilder(tmp_path)
    _concurrent(tb, (lambda t: t.e(ev="barrier", enc=10, cb=1, scope=3, icb=1)) if barrier else None,
                concurrent=False)
    for i, (d, call) in enumerate(zip(tb.ds, calls)):
        d.origin += f" icb(range cmd={i}" + (f" call={call})" if call else ")")
    for e, call in zip([e for e in tb.ev if e["ev"] == "dispatch"], calls):
        if call:
            e["icb_call"] = call
    rs = _races(tb.findings())
    assert [(r.details["relation"], r.tier) for r in rs] == expect


_PASS_SRC = """#include <metal_stdlib>
using namespace metal;
kernel void pass_a(device uint* t [[buffer(0)]], device uint* u [[buffer(1)]],
                   uint i [[thread_position_in_grid]]) { t[i] = i + 1u; u[i] = i + 1u; }
kernel void pass_a_ro(device const uint* t [[buffer(0)]], device uint* u [[buffer(1)]],
                      uint i [[thread_position_in_grid]]) { u[i] = t[i] + 1u; }
kernel void pass_b(device const uint* t [[buffer(0)]], device const uint* u [[buffer(1)]],
                   device uint* o [[buffer(2)]], uint i [[thread_position_in_grid]]) { o[i] = t[i] + u[i]; }
"""


@pytest.mark.toolchain
@pytest.mark.parametrize("case,expect", [
    ("same-queue", []),
    ("read-only-t", [("U", "cross-command-buffer", DEFINITE)]),
    ("two-queues", [("T", "cross-queue-tracked", SUSPECT), ("U", "cross-queue", DEFINITE)]),
])
def test_tracked_pass_edge_with_access_sets(tmp_path, case, expect):
    """Passes A and B both bind tracked T and race on untracked U (exact
    access sets): no DEFINITE on U within one queue. When A binds T only at a `const` argument,
    Metal does not order the passes (measured: 49/50 stale): DEFINITE. Across queues the tracked pair
    is SUSPECT."""
    tb = TraceBuilder(tmp_path)
    tb.buffer("T", untracked=False); tb.buffer("U"); tb.buffer("O")
    a, b = _passes(tb, a_bufs=["T", "U"], b_bufs=["T", "U", "O"], queue2=case == "two-queues")
    if case == "read-only-t":
        a.kernel = "pass_a_ro"
    for d in (a, b):
        d.source = _PASS_SRC
        for bb in d.buffers:
            bb.data, bb.data_valid = bytes(4096), True
    rs = _races(hazard.check_recording(tb.write(), sem=True, gpu=False))
    assert sorted((r.details["buffer"], r.details["relation"], r.tier) for r in rs) == expect


def test_launch_limits(tmp_path):
    tb = TraceBuilder(tmp_path)
    tb.buffer("X")
    tb.e(ev="cb", cb=1, q=100, unretained=0)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=False)
    d = tb.dispatch(10, 1, "k", ["X"])
    d.threads_per_threadgroup = (512, 1, 1)
    tb.ev[-1]["pso"]["max_threads"] = 256
    d2 = tb.dispatch(10, 1, "k2", ["X"])
    d2.threads_per_threadgroup = (32, 32, 2)            # 2048 > 1024
    d3 = tb.dispatch(10, 1, "k3", ["X"])
    d3.threads_per_threadgroup = (256, 1, 1)            # fine
    fs = [f for f in tb.findings() if f.kind == "launch-limit"]
    assert sorted(f.kernel for f in fs) == ["k", "k2"]
    assert all(f.tier == DEFINITE for f in fs)


@pytest.mark.parametrize("answer,tier", [
    (dict(status="ok", unchanged=True, control_changed=True), CONFIRMED),
    (dict(status="ok", unchanged=True, control_changed=False), DEFINITE),
    (dict(status="ok", unchanged=False, control_changed=True), DEFINITE),
    (dict(status="error"), DEFINITE)])
def test_launch_limit_confirmed_only_when_the_control_launch_writes(tmp_path, monkeypatch, answer, tier):
    """The sentinel replay proves a skip only when the same kernel, launched within the limit on
    the same sentinel bytes, writes something: a kernel that writes nothing on those bytes
    would look skipped too."""
    tb = TraceBuilder(tmp_path)
    tb.buffer("X")
    tb.e(ev="cb", cb=1, q=100, unretained=0)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=False)
    d = tb.dispatch(10, 1, "k", ["X"])
    d.threads_per_threadgroup, d.source = (512, 1, 1), "kernel void k() {}"
    tb.ev[-1]["pso"]["max_threads"] = 256
    monkeypatch.setattr(hazard.replay, "_subprocess", lambda req, timeout_s: answer)
    (f,) = [f for f in hazard.check_recording(tb.write(), sem=False, gpu=True) if f.kind == "launch-limit"]
    assert f.tier == tier


def test_threadgroup_memory_counts_declared_arguments_only(tmp_path):
    """20,000 static bytes and a 14,000-byte length left at an index the kernel may not declare:
    over 32 KiB only if that index counts. Without the AIR it is unknown, so no finding (the
    old shortcut summed every length below 16 KiB: a SUSPECT launch-limit). Within the limit
    no AIR is needed."""
    tb = TraceBuilder(tmp_path)
    tb.buffer("X")
    tb.e(ev="cb", cb=1, q=100, unretained=0)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=False)
    for k, (static, dyn) in enumerate(((20000, 14000), (20000, 12000), (1000, 70000))):
        d = tb.dispatch(10, 1, f"k{k}", ["X"])
        d.threadgroup_memory = {"5": dyn}
        tb.ev[-1]["pso"]["static_tg"] = static
    assert [f for f in tb.findings() if f.kind == "launch-limit"] == []


@pytest.mark.toolchain
def test_threadgroup_memory_of_declared_arguments(tmp_path):
    """The AIR decides: the length at threadgroup(0) counts, the one at index 3 does not."""
    tb = TraceBuilder(tmp_path)
    tb.buffer("X")
    tb.e(ev="cb", cb=1, q=100, unretained=0)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=False)
    d = tb.dispatch(10, 1, "tg_k", ["X"])
    d.source = """#include <metal_stdlib>
using namespace metal;
kernel void tg_k(device float* x [[buffer(0)]], threadgroup float* s [[threadgroup(0)]],
                 uint i [[thread_position_in_grid]]) { s[i] = 1.0f; x[i] = s[i ^ 1u]; }
"""
    d.threadgroup_memory = {"0": 70000, "3": 70000}
    (f,) = [f for f in tb.findings() if f.kind == "launch-limit"]
    assert f.tier == DEFINITE and f.details["dynamic"] == 70000


def test_failed_command_buffer(tmp_path):
    tb = TraceBuilder(tmp_path)
    tb.buffer("X"); tb.buffer("Y")
    tb.e(ev="cb", cb=1, q=100, unretained=0)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=False)
    tb.dispatch(10, 1, "bad", ["X"])
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1)
    tb.e(ev="complete", cb=1, status=5, domain="MTLCommandBufferErrorDomain", code=3,
         error="Caused GPU Address Fault Error")
    fs = [f for f in tb.findings() if f.kind == "gpu-error"]
    assert len(fs) == 1 and fs[0].tier == SUSPECT          # nothing used its buffers afterwards
    tb.e(ev="cb", cb=2, q=100, unretained=0)
    tb.e(ev="enc", enc=20, cb=2, kind="compute", concurrent=False)
    tb.dispatch(20, 2, "consumer", ["X", "Y"])
    fs = [f for f in tb.findings() if f.kind == "gpu-error"]
    assert len(fs) == 1 and fs[0].tier == CONFIRMED and "Address Fault" in fs[0].message
    assert "code 3, page fault)" in fs[0].message and fs[0].details["error_class"] == "page fault"


def test_failed_command_buffer_timeout_never_confirmed(tmp_path):
    # a timeout can come from machine load, not from the program: SUSPECT even when used later
    tb = TraceBuilder(tmp_path)
    tb.buffer("X")
    tb.e(ev="cb", cb=1, q=100, unretained=0)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=False)
    tb.dispatch(10, 1, "slow", ["X"])
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1)
    tb.e(ev="complete", cb=1, status=5, domain="MTLCommandBufferErrorDomain", code=2,
         error="Caused GPU Timeout Error")
    tb.e(ev="cb", cb=2, q=100, unretained=0)
    tb.e(ev="enc", enc=20, cb=2, kind="compute", concurrent=False)
    tb.dispatch(20, 2, "consumer", ["X"])
    fs = [f for f in tb.findings() if f.kind == "gpu-error"]
    assert len(fs) == 1 and fs[0].tier == SUSPECT and "machine load" in fs[0].message
    assert fs[0].details["error_class"] == "timeout"


@pytest.mark.parametrize("code, cls, domain", [
    (1, "internal", "MTLCommandBufferErrorDomain"), (7, "not permitted", "MTLCommandBufferErrorDomain"),
    (8, "out of memory", "MTLCommandBufferErrorDomain"), (99, "unknown class", "MTLCommandBufferErrorDomain"),
    (None, "unknown class", "MTLCommandBufferErrorDomain"),
    (3, "unknown class", "NSPOSIXErrorDomain")])     # code 3 means "page fault" only in Metal's domain
def test_failed_command_buffer_other_codes_never_confirmed(tmp_path, code, cls, domain):
    tb = TraceBuilder(tmp_path)
    tb.buffer("X")
    tb.e(ev="cb", cb=1, q=100, unretained=0)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=False)
    tb.dispatch(10, 1, "k", ["X"])
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1)
    ev = dict(ev="complete", cb=1, status=5, domain=domain, error="e")
    if code is not None:
        ev["code"] = code
    tb.e(**ev)
    tb.e(ev="cb", cb=2, q=100, unretained=0)
    tb.e(ev="enc", enc=20, cb=2, kind="compute", concurrent=False)
    tb.dispatch(20, 2, "consumer", ["X"])
    fs = [f for f in tb.findings() if f.kind == "gpu-error"]
    assert len(fs) == 1 and fs[0].tier == SUSPECT
    assert f", {cls})" in fs[0].message and fs[0].details["error_class"] == cls


_FC_SRC = """
#include <metal_stdlib>
using namespace metal;
constant bool use_c [[function_constant(0)]];
kernel void fc_writer(device float* x [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    x[i] = float(i);
}
kernel void fc_gemm_like(device const float* a [[buffer(0)]],
                         device float* c [[buffer(2), function_constant(use_c)]],
                         device float* d [[buffer(3)]],
                         uint i [[thread_position_in_grid]]) {
    float v = a[i];
    if (use_c) { v += c[i]; c[i] = 0; }
    d[i] = v;
}
"""


@pytest.mark.toolchain
@pytest.mark.parametrize("use_c", [False, True])
def test_stale_binding_on_function_constant_disabled_arg(tmp_path, use_c):
    """MLX test_init / test_linalg: a scatter writes its output at buffer(2), the next
    steel_gemm (no C operand: `use_out_source` false) still has that buffer bound at its
    [[function_constant]] index 2 in the same concurrent encoder. The specialised kernel has no
    such argument, so the pair is not a race (it was a SUSPECT dispatch-race)."""
    tb = TraceBuilder(tmp_path)
    for name in ("X", "A", "D"):
        tb.buffer(name)
    tb.e(ev="cb", cb=1, q=100, unretained=1)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=True)
    w = tb.dispatch(10, 1, "fc_writer", ["X"])
    g = tb.dispatch(10, 1, "fc_gemm_like", ["A", "D", "X", "D"])     # indices 0..3
    g.buffers = [b for b in g.buffers if b.index != 1]                 # nothing at index 1
    for d in (w, g):
        d.source = _FC_SRC
    g.function_constants = {"0": {"type": "bool", "value": use_c}}
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1)
    rs = _races(tb.findings())
    if use_c:       # the argument exists: a real unordered write/read pair (buffer level)
        assert [r.details["buffer"] for r in rs] == ["X"]
    else:
        assert rs == []


_PTR_SRC = """#include <metal_stdlib>
using namespace metal;
struct Args { device float* p; };
kernel void pw_writer(device float* x [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    x[i] = float(i);
}
kernel void pw_plain(device const float* y [[buffer(0)]], device float* z [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) { z[i] = y[i] + 1.0f; }
kernel void pw_argbuf(constant Args& a [[buffer(0)]], device float* z [[buffer(1)]],
                      uint i [[thread_position_in_grid]]) { z[i] = a.p[i] + 1.0f; }
kernel void pw_cast(constant ulong& addr [[buffer(0)]], device float* z [[buffer(1)]],
                    uint i [[thread_position_in_grid]]) { z[i] = ((device float*)addr)[i]; }
"""


@pytest.mark.toolchain
@pytest.mark.parametrize("kernel,reported", [("pw_plain", False), ("pw_argbuf", True),
                                             ("pw_cast", True)])
def test_pointer_scan_hits_only_count_for_kernels_that_form_pointers(tmp_path, kernel, reported):
    """MLX test_fast_sdpa / test_quantized: the recorder's pointer scan found 8 data bytes equal
    to a GPU address inside another MTLBuffer X (a "resource" of the dispatch). A kernel whose
    AIR never loads a pointer from memory nor converts an integer to one cannot reach X, so the
    pair (writer of X, this dispatch) is not a candidate (it was a SUSPECT "a resource" pair).
    An argument-buffer kernel or an inttoptr cast keeps it."""
    tb = TraceBuilder(tmp_path)
    for name in ("X", "Y", "Z"):
        tb.buffer(name)
    tb.e(ev="cb", cb=1, q=100, unretained=1)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=True)
    w = tb.dispatch(10, 1, "pw_writer", ["X"])
    r = tb.dispatch(10, 1, kernel, ["Y", "Z", "X"])           # X: reached only through a pointer
    r.buffers = [b for b in r.buffers if b.buffer_id != "X"]
    r.resources = [BufferBinding(index=-1, length=4096, buffer_id="X", alloc_length=4096)]
    r.pointer_fixups = [{"in": "buffer", "index": 0, "offset": 0, "target": "X", "target_offset": 0}]
    for d in (w, r):
        d.source = _PTR_SRC
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1)
    rs = _races(tb.findings())
    assert ([x.details["buffer"] for x in rs] == ["X"]) == reported


_TG_SRC = """#include <metal_stdlib>
using namespace metal;
kernel void tg_writer(device uint* x [[buffer(0)]], constant uint& off [[buffer(1)]],
                      uint i [[thread_position_in_grid]]) { x[i + off] = i + 1u; }
"""


@pytest.mark.toolchain
@pytest.mark.parametrize("off,max_tgs,expect", [(512, None, None), (100, None, "waw"),
                                               (512, 64, SUSPECT)])
def test_access_sets_cover_every_threadgroup(tmp_path, monkeypatch, off, max_tgs, expect):
    """ggml graphs: two dispatches of 128 threadgroups write disjoint halves of one MTLBuffer in
    a concurrent encoder. The interpreter's sampled run (corners, random groups) cannot prove
    that, so the pair was SUSPECT; access-set runs now cover every threadgroup within the time
    limit (disjoint: dropped; overlapping: a byte-exact write/write conflict, DEFINITE since
    write after write was measured on M4). A sampled run stays SUSPECT."""
    import struct
    if max_tgs is not None:
        monkeypatch.setattr(hazard.access, "ACCESS_MAX_THREADGROUPS", max_tgs)
    from airlean.dispatch import BytesBinding
    tb = TraceBuilder(tmp_path)
    tb.buffer("X", length=8192)
    tb.e(ev="cb", cb=1, q=100, unretained=1)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=True)
    for k, o in enumerate((0, off)):
        d = tb.dispatch(10, 1, "tg_writer", ["X"])
        d.grid, d.threads_per_threadgroup = (128, 1, 1), (4, 1, 1)
        d.buffers[0].length = d.buffers[0].alloc_length = 8192
        d.buffers[0].data, d.buffers[0].data_valid = bytes(8192), True
        d.bytes_args = [BytesBinding(index=1, data=struct.pack("<I", o))]
        d.source = _TG_SRC
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1)
    rs = _races(hazard.check_recording(tb.write(), sem=True, gpu=False))
    assert [x.tier for x in rs] == {None: [], SUSPECT: [SUSPECT], "waw": [DEFINITE]}[expect]
    if expect == SUSPECT:
        assert "threadgroups ran" in rs[0].message
    if expect == "waw":
        assert rs[0].details["directions"] == ["WAW"]


_RACE_SRC = """#include <metal_stdlib>
using namespace metal;
kernel void tg_race(device uint* x [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    if (i == 301u) { x[1] = 7u; }
    if (i == 5u) { x[2] = x[1]; }
}
"""


@pytest.mark.toolchain
@pytest.mark.parametrize("valid", [True, False])
def test_access_set_runs_report_their_races(tmp_path, monkeypatch, valid):
    """The all-threadgroup access-set run keeps the interpreter's race findings
    (threadgroups 1 and 75 of 128, which stage B's sample need not run). Preview producer; a
    run that read generated bytes gives SUSPECT. Stage B's copy at the same tier wins."""
    from types import SimpleNamespace

    from airlean.engine.findings import gate_preview
    tb = TraceBuilder(tmp_path)
    tb.buffer("X", length=4096)
    tb.e(ev="cb", cb=1, q=100, unretained=1)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=True)
    for _ in range(2):
        d = tb.dispatch(10, 1, "tg_race", ["X"])
        d.grid, d.threads_per_threadgroup = (128, 1, 1), (4, 1, 1)
        d.buffers[0].data, d.buffers[0].data_valid = (bytes(4096), True) if valid else (None, False)
        d.source = _RACE_SRC
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1)
    rec = tb.write()
    monkeypatch.setattr(hazard.races._Ahead, "START", 0.0)
    (f,) = [x for x in hazard.check_recording(rec, sem=True, gpu=False, workers=1 + valid)
            if x.kind == "race"]        # valid: the access sets run in a pool
    assert f.details["source"] == "hazard-sem" and f.details["tg_coverage"] == "128 of 128"
    assert f.tier == (DEFINITE if valid else SUSPECT) and f.details.get("rule") == "race-device"
    gate_preview([f])
    assert f.tier == SUSPECT and f.details["preview"]
    stage_b = dataclasses.replace(f, tier=SUSPECT, details={})
    a = SimpleNamespace(findings=[stage_b], stats=defaultdict(int), not_analysed=[],
                        coverage=SimpleNamespace(recording=[]), status=SimpleNamespace(untrusted=[]))
    hazard.merge_into(a, rec, sem=True, gpu=False)
    assert sorted(x.tier for x in a.findings if x.kind == "race") == (
        [DEFINITE, SUSPECT] if valid else [SUSPECT])


def test_access_sets_run_ahead_in_a_pool(monkeypatch):
    """_Ahead: items run in a pool in `todo` order; asking for a later item drops the earlier
    ones never asked for (computed here if asked after all), as is an item not in `todo`. The
    pool starts only once the work done here took _Ahead.START seconds (0 here)."""
    from airlean.hazard.races import _Ahead
    monkeypatch.setattr(_Ahead, "START", 0.0)
    todo = [[-1], [-2], [-3], [-4]]
    ahead = _Ahead(todo, lambda x: (abs, x[0]), lambda x: ("here", x[0]), workers=2)
    try:
        assert [ahead.get(todo[0]), ahead.get(todo[2]), ahead.get(todo[1]), ahead.get(todo[3]),
                ahead.get([9]), ahead.get(todo[0])] == [1, 3, ("here", -2), 4, ("here", 9), ("here", -1)]
    finally:
        ahead.close()
    serial = _Ahead(todo, None, lambda x: ("here", x[0]), workers=1)
    assert serial.ex is None and serial.get(todo[0]) == ("here", -1)
    monkeypatch.setattr(_Ahead, "START", 60.0)
    quick = _Ahead(todo, None, lambda x: ("here", x[0]), workers=2)
    assert [quick.get(x) for x in todo] == [("here", -k) for k in range(1, 5)] and quick.ex is None


def test_fast_generated_fill_is_deterministic_and_finite():
    import random

    from perf_ref import setup_machine
    M = setup_machine()
    from types import SimpleNamespace
    out = []
    for _ in range(2):
        data = bytearray(1 << 16)
        m = SimpleNamespace(generated=False)
        M._gen_fill(m, data, "float", 4, random.Random(3))
        out.append(bytes(data))
        assert m.generated
    assert out[0] == out[1]
    v = np.frombuffer(out[0], "<f4")
    assert np.isfinite(v).all() and (np.abs(v) <= 1).all() and len(set(v.tolist())) > 1000


def test_access_masks_of_long_accesses():
    """A memcpy or memset records one access of any length (it raised IndexError past 256
    bytes, which left the whole access set unknown); taint wins over an exact access. (The
    interpreter's access-set machine: the performance facts' and the Lean run's reference.)"""
    from types import SimpleNamespace

    from perf_ref import access_machine
    M = access_machine()
    m = object.__new__(M)
    a = SimpleNamespace(uid=1, acc=None)             # acc None: Machine.rec records nothing
    m.hz = {1: (a, bytearray(1024), bytearray(1024), bytearray(1024))}
    m.rec(a, 100, 300, True, None, 0, True)
    m.rec(a, 0, 600, True, None, 0, False)
    w = m.hz[1][2]
    assert w[:100] == b"\x01" * 100 and w[100:400] == b"\x02" * 300 and w[400:600] == b"\x01" * 200
    assert w[600:] == bytes(424) and m.hz[1][1] == bytes(1024)


def test_collected_masks_are_in_buffer_offsets_and_short():
    """Two views of one MTLBuffer whose store starts at byte 64 (shift 64): their masks merge (a
    tainted byte stays tainted), end at the last byte accessed, and the final bytes reach as
    far as the writes mask. A store without an MTLBuffer id is not collected."""
    from types import SimpleNamespace

    from perf_ref import _collect
    data, state = bytearray(range(32)) + bytes(992), bytearray(b"\x01") * 1024

    def view(sbase, reads=(), writes=()):
        a = SimpleNamespace(store_id="B", abase=64 + sbase, sbase=sbase, data=data, state=state)
        r, w = bytearray(1024), bytearray(1024)
        for m, spec in ((r, reads), (w, writes)):
            for lo, hi, v in spec:
                m[lo:hi] = bytes([v]) * (hi - lo)
        return a, r, w, bytearray(1024)
    other = (SimpleNamespace(store_id=7, abase=0, sbase=0, data=data, state=state),
             bytearray(b"\x01") * 1024, bytearray(1024), bytearray(1024))
    M = SimpleNamespace(hz={1: view(0, reads=[(0, 8, 1)], writes=[(4, 8, 1)]),
                            2: view(16, reads=[(4, 6, 2), (100, 101, 1)]), 3: other})
    acc = hazard.Access()
    _collect(M, acc)
    assert acc.reads["B"].tolist() == [0] * 64 + [1] * 4 + [2] * 2 + [1] * 2 + [0] * 92 + [1]
    assert acc.writes["B"].tolist() == [0] * 68 + [1] * 4 and acc.atomics == {}
    assert acc.final["B"][0].tolist() == [0] * 64 + list(range(8)) and set(acc.final) == {"B"}


def test_old_recordings_without_events(tmp_path):
    rec = tmp_path / "old.jsonl"
    rec.write_text(Dispatch(kernel="k").to_json() + "\n")
    assert hazard.check_recording(rec) == []


# --------------------------------------------------------------------------- decide()

def _acc(reads=None, writes=None, atomics=None, final=None, complete=True, may_write=True, bid="B"):
    a = hazard.Access(complete=complete)
    n = 64
    for dst, spec in ((a.reads, reads), (a.writes, writes), (a.atomics, atomics)):
        if spec:
            m = np.zeros(n, np.uint8)
            for lo, hi, v in spec:
                m[lo:hi] = v
            dst[bid] = m
    if final is not None:
        a.final[bid] = (np.array(final[0], np.uint8), np.array(final[1], np.uint8))
    a.may_write[bid] = may_write
    return a


def _in(vals, valid=1):
    return bytes(vals), bytes([valid] * len(vals))


def _ins(a_in, b_in):
    """decide's inputs: the first n bytes of each side's (data, valid)."""
    return lambda n: tuple(x and (x[0][:n], x[1][:n]) for x in (a_in, b_in))


def test_decide_tiers():
    old = [0] * 64
    new = [0] * 16 + [9] * 16 + [0] * 32
    clean = [1] * 64
    w = _acc(writes=[(16, 32, 1)], final=(new, clean))
    r = _acc(reads=[(0, 64, 1)], may_write=False)
    v = hazard.decide(w, r, "B", _ins(_in(old), None))
    assert v.tier == DEFINITE and v.what == "write/read" and v.bytes_ == [(16, 32)]
    assert v.directions == ["RAW"]
    # the same accesses the other way round: the earlier read may see the later write
    v = hazard.decide(r, w, "B", _ins(None, _in(old)))
    assert v.tier == DEFINITE and v.what == "read/write" and v.directions == ["WAR"]
    # same value as before: benign
    assert hazard.decide(w, r, "B", _ins(_in(new), None)).tier == SUSPECT
    # previous value unknown (invalid snapshot): SUSPECT
    assert hazard.decide(w, r, "B", _ins(_in(old, valid=0), None)).tier == SUSPECT
    # tainted read address: SUSPECT
    rt = _acc(reads=[(0, 64, 2)], may_write=False)
    assert hazard.decide(w, rt, "B", _ins(_in(old), None)).tier == SUSPECT
    # disjoint and complete: dropped
    r2 = _acc(reads=[(40, 64, 1)], may_write=False)
    assert hazard.decide(w, r2, "B", _ins(_in(old), None)).tier is None
    # disjoint but sampled: SUSPECT
    r3 = _acc(reads=[(40, 64, 1)], complete=False, may_write=False)
    r3.tgs = (3, 10)
    v = hazard.decide(w, r3, "B", _ins(_in(old), None))
    assert v.tier == SUSPECT and "second: 3 of 10 threadgroups ran" in v.reason
    # disjoint, complete, but an address depended on bytes the recording lacks: SUSPECT
    r4 = _acc(reads=[(40, 64, 2)], may_write=False)
    v = hazard.decide(w, r4, "B", _ins(_in(old), None))
    assert v.tier == SUSPECT and "depend on bytes the recording does not hold" in v.reason
    # read/read of read-only bindings: dropped
    assert hazard.decide(r, r2, "B").tier is None
    # atomic/atomic: no race
    x1, x2 = _acc(atomics=[(0, 4, 1)]), _acc(atomics=[(0, 4, 1)])
    assert hazard.decide(x1, x2, "B").tier is None
    # write/write of identical values: SUSPECT (benign)
    w2 = _acc(writes=[(16, 32, 1)], final=(new, clean))
    assert hazard.decide(w, w2, "B").tier == SUSPECT
    # write/write of different values: DEFINITE
    w3 = _acc(writes=[(16, 32, 1)], final=([7] * 64, clean))
    v = hazard.decide(w, w3, "B")
    assert v.tier == DEFINITE and v.directions == ["WAW"]
    # RAW bytes of the same value and WAW bytes that differ: only WAW backs DEFINITE
    rw = _acc(reads=[(0, 16, 1)], writes=[(16, 32, 1)], final=([7] * 64, clean))
    w4 = _acc(writes=[(0, 32, 1)], final=(new, clean))
    v = hazard.decide(w4, rw, "B", _ins(_in(old), None))
    assert v.tier == DEFINITE and v.directions == ["WAW"]
    # unknown kernel: SUSPECT
    assert hazard.decide(None, r, "B").tier == SUSPECT


def test_decide_values_of_an_incomplete_run_are_not_final():
    """A run cut by the time limit (or sampled) skipped threadgroups that may overwrite what
    the ones that ran wrote: its written values cannot show that a conflict changes a byte.
    The other side's complete run still can (b's read is an access that happened)."""
    old, clean = [0] * 64, [1] * 64
    w = _acc(writes=[(16, 32, 1)], final=([9] * 64, clean), complete=False)
    w.tgs = (3, 10)
    r = _acc(reads=[(0, 64, 1)], may_write=False)
    v = hazard.decide(w, r, "B", _ins(_in(old), None))
    assert v.tier == SUSPECT and "not known" in v.reason
    w2 = _acc(writes=[(16, 32, 1)], final=([7] * 64, clean))
    assert hazard.decide(w, w2, "B").tier == SUSPECT
    r2 = _acc(reads=[(0, 64, 1)], may_write=False, complete=False)
    assert hazard.decide(w2, r2, "B", _ins(_in(old), None)).tier == DEFINITE


def test_decide_tainted_write_on_a_conflicting_byte_is_not_known():
    """a reads bytes 16..32 exactly and also writes them at an address that depends on unknown
    data; b writes them exactly with the value they held. The exact conflict is read/write,
    and b's value is what a reads anyway. a's tainted write may land elsewhere, so it must not
    turn the byte into a write/write that differs (a false DEFINITE "WAW" before)."""
    old = [0] * 64
    a = _acc(reads=[(16, 32, 1)], writes=[(16, 32, 2)], final=([5] * 64, [1] * 64))
    b = _acc(writes=[(16, 32, 1)], final=(old, [1] * 64))
    v = hazard.decide(a, b, "B", _ins(_in(old), _in(old)))
    assert v.tier == SUSPECT and v.what == "read/write"


def test_decide_reads_inputs_only_for_an_exact_overlap():
    """The snapshots of a pair are read (up to the masks' length) only when bytes overlap."""
    def no_inputs(n):
        raise AssertionError("inputs read")
    w = _acc(writes=[(16, 32, 1)], final=([7] * 64, [1] * 64))
    for other in (None, _acc(reads=[(40, 64, 1)]), _acc(reads=[(0, 64, 2)])):
        assert hazard.decide(w, other, "B", no_inputs).tier in (None, SUSPECT)
    asked = []
    hazard.decide(w, _acc(reads=[(0, 64, 1)]), "B", lambda n: asked.append(n) or (None, None))
    assert asked == [64]


def test_input_bytes_and_blit_masks_stay_short():
    from airlean.hazard.access import _blit_access, _input_bytes
    d = Dispatch(kernel="k", buffers=[BufferBinding(index=0, offset=100, length=50, buffer_id="B",
                                                    alloc_length=1 << 20, data=b"\x05" * 50,
                                                    data_valid=True)])
    data, valid = _input_bytes(d, "B", 120)
    assert len(data) == len(valid) == 120 and data[100:] == b"\x05" * 20 and valid[:100] == bytes(100)
    assert _input_bytes(d, "B", 60) == (bytes(60), bytes(60))      # the snapshot starts later
    assert len(_input_bytes(d, "B")[0]) == 1 << 20
    op = hazard.Op(0, 1, 1, 1, "fill", bufs={3: "B"}, writes={3: [(8, 12)]}, value=0xAB)
    acc = _blit_access(op, "B", 3)
    assert acc.writes["B"].tolist() == [0] * 8 + [1] * 4 and acc.reads == {}
    assert acc.final["B"][0].tolist() == [0] * 8 + [0xAB] * 4 and acc.final["B"][1].tolist() == [0] * 8 + [1] * 4


@pytest.mark.parametrize("serial_after,stable", [("ref", True), ("other", False)])
def test_pair_replay_checks_the_serialised_result_after_a_difference(serial_after, stable):
    """A concurrent replay that differs counts only while a serialised run right after it still
    gives the reference: a kernel whose result varies anyway (float atomics) is not CONFIRMED
    because the two serialised runs at the start happened to agree."""
    from airlean.hazard.replay import _pair_runs
    results = {True: [{"B": b"ref"}, {"B": b"ref"}, {"B": b"ref" if serial_after == "ref" else b"x"}],
               False: [{"B": b"ref"}, {"B": b"new"}]}

    def once(barrier):
        return results[barrier].pop(0) if results[barrier] else {"B": b"ref" if barrier else b"new"}
    r = _pair_runs(once, 64)
    assert (r["ref_stable"], r["differs"], r["runs"]) == ((True, 3, 4) if stable else (False, 1, 2))
    assert r["buffers"] == ["B"]


# --------------------------------------------------------------------------- recorded programs

@pytest.fixture(scope="module")
def run_program(tmp_path_factory):
    import hazard_programs  # noqa: F401  (tests/ is on sys.path, see conftest.py)

    from airlean.record.recorder import record
    root = tmp_path_factory.mktemp("hazard")
    recorded = {}           # name -> (code, dispatches): each program is recorded once

    def run(name, code, gpu=True):
        out = root / f"{name}.jsonl"
        if name not in recorded:
            recorded[name] = code, record(code, out)
        assert recorded[name][0] == code, f"two programs named {name}"
        return recorded[name][1], hazard.check_recording(out, gpu=gpu), out
    return run


def _tiers(fs, kind="dispatch-race"):
    return sorted(f.tier for f in fs if f.kind == kind)


@pytest.mark.gpu
def test_recorded_trace_contents(run_program):
    import hazard_programs as hp
    _ds, _fs, out = run_program("barrier", hp.concurrent("enc.memoryBarrierWithScope_(M.MTLBarrierScopeBuffers)"),
                                gpu=False)
    s = hazard.summary(out)
    assert s["concurrent_encoders"] == 1 and s["barriers"] == 1 and s["dispatches"] == 2
    evs = [json.loads(line) for line in hazard.events_path(out).read_text().splitlines()]
    kinds = [e["ev"] for e in evs]
    for k in ("cb", "enc", "dispatch", "barrier", "end", "commit", "complete", "host_wait", "buffer"):
        assert k in kinds, k
    disp = [e for e in evs if e["ev"] == "dispatch"]
    assert disp[0]["pso"]["max_threads"] == 1024 and disp[0]["pso"]["exec_width"] == 32
    _ds, _fs, out = run_program("heap", hp.two_cbs("", heap=True), gpu=False)
    bufs = [json.loads(line) for line in hazard.events_path(out).read_text().splitlines()]
    assert all(b["hazard"] == "untracked" and b["heap"] for b in bufs if b["ev"] == "buffer")


@pytest.mark.gpu
def test_concurrent_encoder_race_is_confirmed(run_program):
    import hazard_programs as hp
    # 2^20 threads per dispatch, so that the two dispatches overlap in the GPU replay
    _ds, fs, _ = run_program("conc", hp.concurrent(n="(1 << 20)"))
    rs = [f for f in fs if f.kind == "dispatch-race"]
    assert len(rs) == 1 and rs[0].tier in (CONFIRMED, DEFINITE)
    assert rs[0].details["conflict"] == "write/read"
    # the GPU replay reproduces it in practice (MEASURED: concurrent dispatches overlap), but
    # only when the two dispatches really run at the same time: with the GPU busy elsewhere
    # they can be serialised in all 64 replays, and the finding correctly stays DEFINITE
    rep = rs[0].details.get("replay") or {}
    if rs[0].tier == DEFINITE and rep.get("differs") == 0 and rep.get("ref_stable"):
        pytest.skip("race not observed in the replay (GPU busy?); tier stayed DEFINITE")
    assert rs[0].tier == CONFIRMED, rep


@pytest.mark.gpu
@pytest.mark.parametrize("barrier", [False, True])
def test_icb_barrier_is_recorded_and_orders(run_program, barrier):
    """The reader command's setBarrier becomes a barrier event; without it the
    pair is a race, DEFINITE: two commands of one ICB overlapped in every direction on M4
    (`hazards.ordering_icb`)."""
    import hazard_programs as hp
    _ds, fs, out = run_program(f"icb_{barrier}", hp.icb(barrier), gpu=False)
    evs = [json.loads(line) for line in hazard.events_path(out).read_text().splitlines()]
    assert [e["icb"] for e in evs if e["ev"] == "barrier"] == ([1] if barrier else [])
    rs = _races(fs)
    assert [(r.details["relation"], r.tier) for r in rs] == (
        [] if barrier else [("concurrent-encoder", DEFINITE)])


@pytest.mark.gpu
@pytest.mark.parametrize("barrier,calls,expect", [
    (False, 1, [("icb-call", DEFINITE)]), (True, 1, []), (False, 2, [])])
def test_icb_call_in_a_serial_encoder_is_recorded_and_unordered(run_program, barrier, calls, expect):
    """The recorder numbers each executeCommandsInBuffer call (`icb_call`, `call=K` in the
    origin): two commands of one call in a serial encoder race (`hazards.ordering_icb`: 50/50),
    unless setBarrier orders them; commands of two calls are ordered."""
    import hazard_programs as hp
    ds, fs, out = run_program(f"icb_serial_{barrier}_{calls}", hp.icb(barrier, serial=True, calls=calls), gpu=False)
    evs = [json.loads(line) for line in hazard.events_path(out).read_text().splitlines()]
    got = [e.get("icb_call") for e in evs if e["ev"] == "dispatch"]
    assert len(got) == 2 and (got[0] == got[1]) == (calls == 1) and None not in got
    assert [d.origin.split()[-1] for d in ds] == [f"call={k})" for k in got]
    assert [(r.details["relation"], r.tier) for r in _races(fs)] == expect


@pytest.mark.gpu
@pytest.mark.parametrize("name,between", [
    ("barrier", "enc.memoryBarrierWithScope_(M.MTLBarrierScopeBuffers)"),
    ("resource_barrier", "enc.memoryBarrierWithResources_count_([x], 1)"),
])
def test_concurrent_encoder_negatives(run_program, name, between):
    import hazard_programs as hp
    _ds, fs, _ = run_program(name, hp.concurrent(between))
    assert _tiers(fs) == []


@pytest.mark.gpu
@pytest.mark.parametrize("name", ["serial", "read_read", "disjoint", "same_value", "other_barrier",
                                  "two_encoders", "two_encoders_fence", "cb_event", "cb_wait",
                                  "cb_fence", "cb_tracked", "blit_wait", "under_limit",
                                  "stale_binding"])
def test_negatives_have_no_bug(run_program, name):
    import hazard_programs as hp
    code = {"serial": hp.SERIAL, "read_read": hp.READ_READ, "disjoint": hp.DISJOINT,
            "same_value": hp.SAME_VALUE,
            "other_barrier": hp.concurrent("enc.memoryBarrierWithResources_count_([y], 1)"),
            "two_encoders": hp.two_encoders(False), "two_encoders_fence": hp.two_encoders(True),
            "cb_event": hp.two_cbs("event"), "cb_wait": hp.two_cbs("wait"),
            "cb_fence": hp.two_cbs("fence"), "cb_tracked": hp.two_cbs("", untracked=False),
            "blit_wait": hp.blit_fill_then_read("wait"), "under_limit": hp.over_limit(256),
            "stale_binding": hp.STALE_BINDING}[name]
    _ds, fs, _ = run_program(name, code, gpu=False)
    assert not [f for f in fs if f.tier in (CONFIRMED, DEFINITE)], [f.message for f in fs]
    if name in ("serial", "read_read", "disjoint", "two_encoders_fence", "cb_event", "cb_wait",
                "cb_fence", "cb_tracked", "blit_wait", "under_limit", "stale_binding"):
        assert fs == [], [f.message for f in fs]


@pytest.mark.gpu
@pytest.mark.parametrize("name", ["cb", "heap", "queue2"])
def test_untracked_cross_command_buffer_races(run_program, name):
    import hazard_programs as hp
    code = {"cb": hp.two_cbs(""), "heap": hp.two_cbs("", heap=True), "queue2": hp.two_cbs("queue2")}[name]
    _ds, fs, _ = run_program(name, code, gpu=False)
    rs = [f for f in fs if f.kind == "dispatch-race"]
    assert len(rs) == 1
    # timing: when the first command buffer completed before the second was committed the run
    # was serialised and the pair is only SUSPECT; otherwise DEFINITE
    if rs[0].details["relation"].endswith("serialized"):
        assert rs[0].tier == SUSPECT
    else:
        assert rs[0].tier == DEFINITE


@pytest.mark.gpu
def test_threads_over_pipeline_limit_is_confirmed(run_program):
    import hazard_programs as hp
    ds, fs, _ = run_program("over", hp.over_limit(512))
    ll = [f for f in fs if f.kind == "launch-limit"]
    assert len(ll) == 1 and ll[0].tier == CONFIRMED and ll[0].details["max_threads"] == 256


@pytest.mark.gpu
def test_launch_that_writes_nothing_on_sentinels_is_not_confirmed(run_program):
    """`gated` writes nothing on the sentinel bytes in any launch: the control launch within the
    limit changes nothing either, so the replay proves no skip (it was a false CONFIRMED)."""
    import hazard_programs as hp
    _ds, fs, _ = run_program("over_gated", hp.over_limit(512, kernel="gated"))
    (f,) = [f for f in fs if f.kind == "launch-limit"]
    assert f.tier == DEFINITE and f.details["replay_skipped"] is None


@pytest.mark.gpu
@pytest.mark.parametrize("name", ["read_read", "stale_binding"])
def test_air_prefilter_drops_pairs_without_the_interpreter(run_program, name):
    # read-only arguments and stale bindings (indices the kernel does not declare) are decided
    # from the AIR alone: no candidate survives even at buffer level (sem=False)
    import hazard_programs as hp
    _ds, _fs, out = run_program(name, {"read_read": hp.READ_READ, "stale_binding": hp.STALE_BINDING}[name],
                                gpu=False)
    assert hazard.check_recording(out, sem=False, gpu=False) == []
