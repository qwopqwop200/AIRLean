"""airlean.hazard.host: host-race findings from the guard mode's trap events.

The recorder does not write these events yet; the traces are built by hand. The access set of
the one dispatch is given (hazard.host.access_sets patched): it writes bytes [16, 32) of X with
7, and the bytes before the dispatch are 0."""
import numpy as np
import pytest
from hazard_ref import lean_diff  # noqa: F401
from test_hazard import TraceBuilder

from airlean import hazard
from airlean.dispatch import DEFINITE, SUSPECT
from airlean.engine import findings

# every access-set run is also run in the interpreter and must agree (hazard_ref.py)
pytestmark = pytest.mark.usefixtures("lean_diff")


@pytest.fixture
def writer(monkeypatch):
    def acc(d, time_limit=60.0):
        a = hazard.Access(complete=True)
        w = np.zeros(32, np.uint8)
        w[16:32] = 1
        a.writes["X"] = w
        a.final["X"] = (np.full(32, 7, np.uint8), w.copy())
        return a
    monkeypatch.setattr(hazard.host, "access_sets", acc)
    monkeypatch.setattr(hazard.host, "_host_sync", lambda d: False)


def _program(tmp_path, *, off=20, write=False, status=3, before=None, cb_events=(), ahead=None):
    """Commit command buffer 1 (a dispatch writing X), then a CPU access to X at `off`;
    `before` adds events between the commit and the access, `ahead` before command buffer 1."""
    tb = TraceBuilder(tmp_path)
    tb.buffer("X", length=32)
    if ahead:
        ahead(tb)
    tb.e(ev="cb", cb=1, q=100, unretained=0)
    for ev in cb_events:
        tb.e(ev=ev, cb=1, event=66, value=1)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=False)
    d = tb.dispatch(10, 1, "producer", ["X"])
    d.buffers[0].data, d.buffers[0].data_valid = bytes(32), True
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1)
    if before:
        before(tb)
    tb.e(ev="host_access", uid=1, off=off, write=write, tid=259, cbs=[[1, status]])
    tb.e(ev="complete", cb=1, status=4)
    return [f for f in hazard.check_recording(tb.write(), sem=True, gpu=False)
            if f.kind == "host-race"]


def test_cpu_read_of_an_in_flight_write_is_definite(tmp_path, writer):
    (f,) = _program(tmp_path)
    assert f.tier == DEFINITE and f.kernel == "producer"
    assert (f.details["cpu"], f.details["gpu"], f.details["offset"]) == ("read", "write", 20)
    assert findings.tier_violation(f) is None
    findings.gate_preview([f])                  # preview checker: SUSPECT without --preview
    assert f.tier == SUSPECT and f.details["preview_tier"] == DEFINITE


@pytest.mark.parametrize("before", [
    lambda tb: tb.e(ev="host_wait", cb=1, status=4),            # waitUntilCompleted
    lambda tb: tb.e(ev="complete", cb=1, status=4),             # had completed
    lambda tb: (tb.e(ev="cb", cb=2, q=100, unretained=0), tb.e(ev="commit", cb=2),
                tb.e(ev="host_wait", cb=2, status=4)),          # a later one of the queue waited
    lambda tb: (tb.e(ev="cb", cb=2, q=100, unretained=0),
                tb.e(ev="signal", cb=2, event=66, value=1),
                tb.e(ev="commit", cb=2),
                tb.e(ev="host_event", event=66, value=1)),      # later CB on same queue signalled event seen by host
], ids=["host-wait", "completed", "later-in-queue", "later-cb-signal"])
def test_clean_twins_are_not_races(tmp_path, writer, before):
    assert _program(tmp_path, before=before) == []


def test_later_cb_signal_without_host_event_is_suspect(tmp_path, writer):
    """A later CB on the same queue signalling an event (without a recorded host_event) caps
    host-race to SUSPECT via EventSync / HostWhy.laterEvent."""
    def later_sig(tb):
        tb.e(ev="cb", cb=2, q=100, unretained=0)
        tb.e(ev="signal", cb=2, event=66, value=1)
        tb.e(ev="commit", cb=2)
    (f,) = _program(tmp_path, before=later_sig)
    assert f.tier == SUSPECT and "behind it in its queue signals an event" in f.message


def test_completed_status_and_neighbour_bytes_are_not_races(tmp_path, writer):
    assert _program(tmp_path, status=4) == []
    assert _program(tmp_path, off=4) == []      # same page, a byte the dispatch does not touch


@pytest.mark.parametrize("kw,why", [
    (dict(write=True), "value the CPU wrote is not recorded"),
    (dict(status=None), "status at the access is unknown"),
    (dict(cb_events=("signal",)), "signals or waits for an event"),
    # gated: command buffer 0, ahead of it in the queue, waits for an event the CPU signals later
    (dict(ahead=lambda tb: (tb.e(ev="cb", cb=0, q=100, unretained=0),
                            tb.e(ev="wait", cb=0, event=66, value=1), tb.e(ev="commit", cb=0))),
     "ahead of it in its queue waits for an event"),
])
def test_unproven_conflicts_are_suspect(tmp_path, writer, kw, why):
    (f,) = _program(tmp_path, **kw)
    assert f.tier == SUSPECT and why in f.message


def test_values_of_an_incomplete_run_are_not_known(tmp_path, writer, monkeypatch):
    """The access-set run was cut by the time limit: a skipped threadgroup may overwrite the
    byte, so the value it shows is not the one the CPU reads."""
    acc = hazard.host.access_sets

    def cut(d, time_limit=60.0):
        a = acc(d, time_limit)
        a.complete, a.tgs = False, (3, 10)
        return a
    monkeypatch.setattr(hazard.host, "access_sets", cut)
    (f,) = _program(tmp_path)
    assert f.tier == SUSPECT and "not known exactly" in f.message


def test_guard_efault_caps_and_makes_the_run_untrusted(tmp_path, writer):
    (f,) = _program(tmp_path, before=lambda tb: tb.e(ev="guard_efault", call="read"))
    assert f.tier == SUSPECT and "EFAULT" in f.message
    t = next(iter(hazard.load_traces(tmp_path / "rec.jsonl.events.jsonl").values()))
    (note,) = [x for x in hazard.trace_notes({(t.pid, t.epoch): t}, {}, {}) if "EFAULT" in x[0]]
    assert note[1] is True


def test_one_access_set_run_per_dispatch(tmp_path, writer, monkeypatch):
    """Traps on two buffers of one dispatch share its access-set run (it ran once per buffer)."""
    calls = []
    acc = hazard.host.access_sets
    monkeypatch.setattr(hazard.host, "access_sets", lambda d, time_limit=60.0: calls.append(d) or acc(d))
    tb = TraceBuilder(tmp_path)
    tb.buffer("X", length=32); tb.buffer("Y", length=32)
    tb.e(ev="cb", cb=1, q=100, unretained=0)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=False)
    tb.dispatch(10, 1, "producer", ["X", "Y"])
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1)
    for uid in (1, 2):
        tb.e(ev="host_access", uid=uid, off=20, write=True, tid=259, cbs=[[1, 3]])
    fs = [f for f in hazard.check_recording(tb.write(), sem=True, gpu=False) if f.kind == "host-race"]
    assert [f.details["buffer"] for f in fs] == ["X"] and len(calls) == 1     # Y: bytes not written


@pytest.mark.lean
def test_lean_host_observations_are_the_pythons():
    """A trap's observations of an access set (hazardcheck `host_obs`) equal the Python ones
    they replaced (tests/hazard_ref.py) on random access sets, bytes and CPU accesses."""
    import random
    import tempfile
    from pathlib import Path

    from hazard_ref import host_obs_ref
    from test_hazard_conflict import _side

    from airlean.hazard import lean
    from airlean.hazard.access import write_side
    rng = random.Random(0)
    for _ in range(400):
        acc, off, write = _side(rng, 24), rng.randint(0, 30), rng.random() < 0.5
        with tempfile.TemporaryDirectory() as tmp:
            got = lean.host_obs(write_side(Path(tmp) / "s", acc, "B"), off, write)
        assert got == host_obs_ref(acc, "B", off, write)
