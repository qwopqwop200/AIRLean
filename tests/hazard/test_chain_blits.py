"""Chained replay through blits.

Stage A (gpucheck) and the recorder self-check (record/replay.py) feed a dispatch whose snapshot
is not valid the bytes their own replay of an earlier dispatch of the same command buffer left.
A blit copy or fill recorded between the two (the events file) is applied to those bytes, or the
buffer becomes unknown (the input is not exact): stale bytes never reach a CONFIRMED.
"""
from __future__ import annotations

import json
import struct
import sys

import pytest

from airlean.dispatch import CONFIRMED, SUSPECT, BufferBinding, Dispatch
from airlean.gpu import check as gpucheck
from airlean.gpu.runner import GpuResult
from airlean.hazard import events_path, load_traces

PID = 7
N = 16


def _disp(kernel, seq, bufs, cb=1):
    """bufs: (index, buffer_id, valid, offset)."""
    return Dispatch(kernel=kernel, library_kind="source", source="//", dispatch_kind="threads",
                    grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1), seq=seq, command_buffer=cb,
                    pid=PID, buffers=[BufferBinding(index=i, length=N - off, offset=off,
                                                    alloc_length=N, buffer_id=bid,
                                                    data=b"\1" * (N - off), data_valid=valid)
                                      for i, bid, valid, off in bufs])


def _events(tmp_path, between, a_bufs=("X", "Y"), lost=False):
    """Ordering trace: dispatch A (seq 0) binds `a_bufs`, the blits `between`, dispatch B (seq 1)
    reads X. lost: one event line between A and B is missing."""
    uid = {b: i + 1 for i, b in enumerate("XYZW")}
    ev = [dict(ev="buffer", buf=b, uid=u, len=N) for b, u in uid.items()]
    ev += [dict(ev="cb", cb=1, q=1), dict(ev="cb", cb=2, q=1), dict(ev="enc", enc=1, cb=1, kind="compute"),
           dict(ev="dispatch", seq=0, enc=1, cb=1, bufs=[[b, uid[b]] for b in a_bufs]),
           dict(ev="end", enc=1, cb=1)]
    for op, cb, dst, rng, extra in between:
        blit = dict(ev="blit", enc=2, cb=cb, op=op, dst=[dst, uid.get(dst, 0)], dst_off=rng[0],
                    size=rng[1] - rng[0])
        if op == "fill":
            blit["value"] = extra
        else:
            blit.update(src=[extra, uid[extra]], src_off=0)
        ev += [dict(ev="enc", enc=2, cb=cb, kind="blit"), blit, dict(ev="end", enc=2, cb=cb)]
    ev += [dict(ev="dispatch", seq=1, enc=3, cb=1, bufs=[["X", 1]])]
    lines = [dict(e, pid=PID, n=n) for n, e in enumerate(ev) if not (lost and e["ev"] == "end")]
    p = tmp_path / "r.jsonl.events.jsonl"
    p.write_text("".join(json.dumps(x) + "\n" for x in lines))
    return load_traces(p)


@pytest.fixture
def fake_gpu(monkeypatch):
    """Each replay writes 7 + index into every byte of buffer `index`; `calls` keeps the inputs
    each plain run received."""
    calls = []

    def run(d, *, inputs=None, validation=False, **_kw):
        if not validation:
            calls.append((d.kernel, dict(inputs or {})))
        return GpuResult(buffers_out={b.index: bytes([7 + b.index]) * b.length for b in d.buffers})
    monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", run)
    return calls


def _b_input(ds, events):
    """(inputs_exact, reconstructed X) of dispatch B in stage A."""
    res = gpucheck.check_dispatches(ds, validate=False, workers=1, events=events)
    return res[1].inputs_exact, res[1].inputs.get(0)


A_B = [_disp("a", 0, [(0, "X", True, 0), (1, "Y", True, 0)]), _disp("b", 1, [(0, "X", False, 0)])]


@pytest.mark.parametrize("between,want", [
    ([], b"\7" * N),                                         # plain chaining, no blit
    ([("fill", 1, "X", (0, N), 0)], b"\0" * N),             # fill applied
    ([("fill", 1, "X", (4, 8), 1)], b"\7" * 4 + b"\1" * 4 + b"\7" * 8),
    ([("copy", 1, "X", (0, N), "Y")], b"\x08" * N),         # copy of A's output in Y
    ([("copy", 1, "X", (0, 8), "Z")], None),                # source never replayed: unknown
    ([("fill", 2, "X", (0, N), 0)], None),                  # another command buffer
    ([("fill", 1, "?", (0, N), 0)], None),                  # destination not identified
], ids=["no-blit", "fill", "fill-part", "copy", "copy-unknown-source", "other-cb", "unknown-dst"])
def test_blit_between_dispatches(tmp_path, fake_gpu, between, want):
    exact, got = _b_input(A_B, _events(tmp_path, between))
    assert exact is (want is not None) and got == want


def test_fill_of_a_whole_buffer_needs_no_earlier_replay(tmp_path, fake_gpu):
    ds = [_disp("a", 0, [(1, "Y", True, 0)]), _disp("b", 1, [(0, "X", False, 0)])]
    assert _b_input(ds, _events(tmp_path, [("fill", 1, "X", (0, N), 3)], a_bufs=("Y",))) \
        == (True, b"\3" * N)
    assert _b_input(ds, _events(tmp_path, [("fill", 1, "X", (0, N - 1), 3)], a_bufs=("Y",)))[0] \
        is False


@pytest.mark.parametrize("events", ["lost", "none"])
def test_unknown_order_chains_nothing(tmp_path, fake_gpu, events):
    ev = _events(tmp_path, [], lost=True) if events == "lost" else None
    assert _b_input(A_B, ev) == (False, None)


def test_bytes_below_a_snapshot_offset_are_not_chained(tmp_path, fake_gpu):
    """A snapshot covers its binding's offset to the end: a later binding at a lower offset
    reads bytes no replay knows (they were chained as zeros)."""
    ds = [_disp("a", 0, [(0, "X", True, 8)]), _disp("b", 1, [(0, "X", False, 0)])]
    assert _b_input(ds, _events(tmp_path, [], a_bufs=("X",)))[0] is False


def test_no_confirmed_from_stale_bytes(tmp_path, monkeypatch):
    """B reads indices from X. Its replay goes out of bounds on A's stale values (7) but not on
    the zeros a blit filled in. Applying the fill gives an exact, clean replay; a fill that
    cannot be applied gives a SUSPECT, never a CONFIRMED."""
    msg = ("Invalid Metal usage: Invalid load in 'device' or 'constant' address space at offset "
           '1048576, executing compute function: "b"')

    def run(d, *, inputs=None, validation=False, **_kw):
        if validation and d.kernel == "b" and b"\7" in bytes((inputs or {}).get(0, d.buffers[0].data)):
            return GpuResult(status="validation", validation_messages=[msg])
        return GpuResult(buffers_out={b.index: b"\7" * b.length for b in d.buffers})
    monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", run)
    for cb, tiers in ((1, []), (2, ["suspect"])):
        ds = [_disp("a", 0, [(0, "X", True, 0), (1, "Y", True, 0)]),
              _disp("b", 1, [(0, "X", False, 0)])]
        ds[1].buffers[0].data = b"\7" * N             # the stale encode-time snapshot
        res = gpucheck.check_dispatches(ds, workers=1, repeats=0,
                                        events=_events(tmp_path, [("fill", cb, "X", (0, N), 0)]))
        assert [f.tier for f in res[1].findings] == tiers
    # the control: the same trace without the blit chains A's 7s, and B's report is CONFIRMED
    res = gpucheck.check_dispatches(ds, workers=1, repeats=0, events=_events(tmp_path, []))
    assert [f.tier for f in res[1].findings] == [CONFIRMED]


def test_a_write_through_a_stored_pointer_makes_the_buffer_unknown(tmp_path, fake_gpu):
    """A (seq 0) writes X; M (seq 1) reaches X through a pointer stored in Y, so it may write
    X too, and its replay returns only its bound buffers: B (seq 2) must not get A's bytes."""
    from airlean.dispatch import BufferBinding as BB
    uid = {"X": 1, "Y": 2}
    ev = [dict(ev="buffer", buf=b, uid=u, len=N) for b, u in uid.items()]
    ev += [dict(ev="cb", cb=1, q=1), dict(ev="enc", enc=1, cb=1, kind="compute")]
    ev += [dict(ev="dispatch", seq=s, enc=1, cb=1, bufs=[[b, uid[b]]]) for s, b in enumerate("XYX")]
    p = tmp_path / "r.jsonl.events.jsonl"
    p.write_text("".join(json.dumps(dict(e, pid=PID, n=n)) + "\n" for n, e in enumerate(ev)))
    m = _disp("m", 1, [(0, "Y", True, 0)])
    m.resources = [BB(index=-1, length=N, buffer_id="X", alloc_length=N, data=b"\1" * N, data_valid=True)]
    m.pointer_fixups = [{"in": "buffer", "index": 0, "offset": 0, "target": "X", "target_offset": 0}]
    ds = [_disp("a", 0, [(0, "X", True, 0)]), m, _disp("b", 2, [(0, "X", False, 0)])]
    res = gpucheck.check_dispatches(ds, validate=False, workers=1, events=load_traces(p))
    assert (res[2].inputs_exact, res[2].inputs.get(0)) == (False, None)


def test_state_of_committed_command_buffers_is_dropped():
    """No dispatch is encoded into a committed command buffer: its chained bytes are freed."""
    from airlean.hazard import Op, Trace
    events = {(PID, 0): Trace(PID, 0, cbs={1: {"commit": 3}, 2: {"commit": None}},
                              ops=[Op(5, PID, 0, 2, "dispatch", seq=0)])}
    state = {(PID, 0, cb, "X"): gpucheck.Chained(N) for cb in (1, 2)}
    gpucheck.chain_to(state, _disp("b", 0, [], cb=2), None, gpucheck.blits_before(events), events)
    assert list(state) == [(PID, 0, 2, "X")]


@pytest.mark.parametrize("cb,status", [(1, "no-oracle"), (2, "not-replayable")])
def test_recorder_self_check_applies_blits(tmp_path, fake_gpu, cb, status):
    from airlean.record.replay import replay_and_compare
    out = replay_and_compare(A_B, {}, events=_events(tmp_path, [("fill", cb, "X", (0, N), 5)]))
    assert out[1].status == status
    if cb == 1:
        assert out[1].chained == [0] and fake_gpu[-1] == ("b", {0: b"\5" * N})


def test_replay_finds_the_runner_when_called(monkeypatch, fake_gpu):
    """record.replay first imported while a test has the GPU runner patched does not keep the
    patch. It once bound run_on_gpu at import: when this file's fake_gpu fixture made the first
    import, the fake stayed and the real-GPU test below compared fake bytes ('mismatch')."""
    import importlib

    import airlean.record
    import airlean.record.replay
    monkeypatch.setattr(airlean.record, "replay", airlean.record.replay)
    monkeypatch.delitem(sys.modules, "airlean.record.replay")
    with monkeypatch.context() as m:
        m.setattr("airlean.gpu.runner.run_on_gpu", None)
        replay = importlib.import_module("airlean.record.replay")
    replay.replay_and_compare(A_B[:1], {})
    assert fake_gpu == [("a", {})]


# --------------------------------------------------------------------------- real GPU
BLIT_PROG = '''import struct
import Metal
SRC = """
#include <metal_stdlib>
using namespace metal;
kernel void put(device uint* x [[buffer(0)]], constant uint& v [[buffer(1)]],
                uint i [[thread_position_in_grid]]) { x[i] = v; }
kernel void take(device const uint* idx [[buffer(0)]], device const float* t [[buffer(1)]],
                 device float* o [[buffer(2)]], uint i [[thread_position_in_grid]]) {
    o[i] = t[idx[i]];
}
"""
N = 64
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
pso = {k: dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_(k), None)[0]
       for k in ("put", "take")}
q = dev.newCommandQueue()
t = dev.newBufferWithLength_options_(4 * N, 0)
t.contents().as_buffer(4 * N)[:] = struct.pack(f"<{N}f", *range(N))
def buf():
    return dev.newBufferWithLength_options_(4 * N, 0)
def compute(cb, k, bufs, v=None):
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(pso[k])
    for i, b in enumerate(bufs):
        enc.setBuffer_offset_atIndex_(b, 0, i)
    if v is not None:
        enc.setBytes_length_atIndex_(struct.pack("<I", v), 4, 1)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(N, 1, 1))
    enc.endEncoding()
BIG = 1 << 24          # an index far out of bounds of t
# one command buffer: idx = BIG, then a blit fill makes it 0, then take(idx)
idx, zs, idx2, o, o2 = buf(), buf(), buf(), buf(), buf()
cb = q.commandBuffer()
compute(cb, "put", [idx], BIG)
be = cb.blitCommandEncoder()
be.fillBuffer_range_value_(idx, (0, 4 * N), 0)
be.endEncoding()
compute(cb, "take", [idx, t, o])
# idx2 = BIG, zs = 3, a blit copies zs into idx2, then take(idx2)
compute(cb, "put", [idx2], BIG)
compute(cb, "put", [zs], 3)
be = cb.blitCommandEncoder()
be.copyFromBuffer_sourceOffset_toBuffer_destinationOffset_size_(zs, 0, idx2, 0, 4 * N)
be.endEncoding()
compute(cb, "take", [idx2, t, o2])
cb.commit()
cb.waitUntilCompleted()
print(struct.unpack("<2f", bytes(o.contents().as_buffer(8))), struct.unpack("<2f", bytes(o2.contents().as_buffer(8))))
'''


@pytest.mark.gpu
def test_recorded_blits_are_chained(tmp_path):
    """A real recording: `put` writes an out-of-bounds index, a blit fill (or a copy of another
    replayed buffer) replaces it, `take` reads it. Both replays chain the blit and match the
    real run; without the blits in the trace, the stale index gives a CONFIRMED oob-read.
    Recorded without GPU-side snapshots: they would make `take`'s input exact and
    leave nothing to chain."""
    from airlean.record.recorder import load_after, record
    from airlean.record.replay import replay_and_compare
    p = tmp_path / "blit.jsonl"
    ds = record([sys.executable, "-c", BLIT_PROG], p, after=True, env={"MTLREC_GPU_SNAPSHOT": "0"})
    assert [d.kernel for d in ds] == ["put", "take", "put", "put", "take"]
    assert not any(d.buffers[0].data_valid for d in ds if d.kernel == "take")
    events = load_traces(events_path(p))
    assert [o.kind for t in events.values() for o in t.ops if o.kind != "dispatch"] == ["fill", "copy"]
    out = replay_and_compare(ds, load_after(p), events=events)
    assert [o.status for o in out if o.kernel == "take"] == ["match-chained"] * 2, out
    res = gpucheck.check_dispatches(ds, workers=1, repeats=0, dedupe=False, events=events)
    takes = [r for r in res if r.dispatch.kernel == "take"]
    assert [(r.inputs_exact, r.findings) for r in takes] == [(True, [])] * 2
    assert takes[0].inputs[0] == bytes(4 * 64) and takes[1].inputs[0] == struct.pack("<I", 3) * 64
    for t in events.values():
        t.ops = [o for o in t.ops if o.kind == "dispatch"]
    res = gpucheck.check_dispatches(ds, workers=1, repeats=0, dedupe=False, events=events)
    takes = [r for r in res if r.dispatch.kernel == "take"]
    assert len(takes) == 2
    assert {f.tier for f in takes[0].findings} == {CONFIRMED}
    # After take[0]'s validation fault, the downstream chained take[1] is soundly downgraded to SUSPECT.
    assert {f.tier for f in takes[1].findings} == {SUSPECT}
    assert all(f.details.get("upstream_validation_fault") == 1 for f in takes[1].findings)


@pytest.mark.parametrize("validate", [False, True])
def test_only_the_kept_launch_holds_its_inputs(tmp_path, fake_gpu, validate):
    """With keep, only the GpuCheck of the lowest rank in its group holds its
    reconstructed inputs (analyze: the launch stage B runs), so they do not add up over a long
    recording; keep None drops them; without keep every launch holds them."""
    ev = _events(tmp_path, [])

    def held(keep):
        res = gpucheck.check_dispatches(A_B, validate=validate, workers=1, events=ev, keep=keep)
        return [(r.inputs_exact, bool(r.inputs)) for r in res]
    assert held(None) == [(True, False), (True, True)]
    assert held(lambda c: ("g", -c.dispatch.seq)) == [(True, False), (True, True)]
    assert held(lambda c: ("g", c.dispatch.seq)) == [(True, False), (True, False)]
    assert held(lambda c: (c.dispatch.seq, 0)) == [(True, False), (True, True)]
    assert held(lambda c: None) == [(True, False), (True, False)]


def _trace(tmp_path, items):
    """Ordering trace of command buffers 1 and 2 from `items` in encoding order: ("d", seq, cb,
    buffer) a dispatch, ("fill", cb, buffer, value) a fill of the whole buffer."""
    uid = {"X": 1, "Y": 2}
    ev = [dict(ev="buffer", buf=b, uid=u, len=N) for b, u in uid.items()]
    ev += [dict(ev="cb", cb=1, q=1), dict(ev="cb", cb=2, q=1)]
    for enc, it in enumerate(items, 1):
        if it[0] == "d":
            _, seq, cb, b = it
            op = dict(ev="dispatch", seq=seq, enc=enc, cb=cb, bufs=[[b, uid[b]]])
        else:
            _, cb, b, v = it
            op = dict(ev="blit", enc=enc, cb=cb, op="fill", dst=[b, uid[b]], dst_off=0, size=N, value=v)
        ev += [dict(ev="enc", enc=enc, cb=cb, kind="compute" if it[0] == "d" else "blit"), op,
               dict(ev="end", enc=enc, cb=cb)]
    p = tmp_path / "r.jsonl.events.jsonl"
    p.write_text("".join(json.dumps(dict(e, pid=PID, n=n)) + "\n" for n, e in enumerate(ev)))
    return load_traces(p)


@pytest.mark.parametrize("blit,want", [
    ([], b"\7" * N),
    ([("fill", 1, "X", 3)], b"\3" * N),          # a blit before the left-out dispatch is applied
    ([("fill", 2, "X", 3)], None),               # ... also one of another command buffer
], ids=["none", "fill", "fill-other-cb"])
def test_filtered_run_chains_like_the_full_run(tmp_path, fake_gpu, blit, want):
    """Two command buffers encoded interleaved (llama.cpp): A (cb 1) writes X, C (cb 2) touches
    only Y, B (cb 1) reads X. A filtered run (--kernel b, `airlean verify`) replays
    chain_sources(), which leaves C out; B must still get what the full run gives it: C cannot
    change cb 1's state, but the blits recorded before C are applied."""
    from airlean.analyze import chain_sources
    ev = _trace(tmp_path, [("d", 0, 1, "X"), *blit, ("d", 1, 2, "Y"), ("d", 2, 1, "X")])
    ds = [_disp("a", 0, [(0, "X", True, 0)]), _disp("c", 1, [(0, "Y", True, 0)], cb=2),
          _disp("b", 2, [(0, "X", False, 0)])]
    full = gpucheck.check_dispatches(ds, validate=False, workers=1, events=ev)
    only = {ds[2].key()}
    part = gpucheck.check_dispatches(chain_sources(ds, only), validate=False, workers=1,
                                     events=ev, only=only)
    assert [d.kernel for d in chain_sources(ds, only)] == ["a", "b"]
    for r in (full[2], part[-1]):
        assert (r.dispatch.kernel, r.inputs_exact, r.inputs.get(0)) == ("b", want is not None, want)


def test_a_dispatch_missing_from_its_command_buffer_drops_its_state(tmp_path, fake_gpu):
    """A dispatch of B's own command buffer that the recording lacks may have written X."""
    ev = _trace(tmp_path, [("d", 0, 1, "X"), ("d", 1, 1, "Y"), ("d", 2, 1, "X")])
    ds = [_disp("a", 0, [(0, "X", True, 0)]), _disp("b", 2, [(0, "X", False, 0)])]
    res = gpucheck.check_dispatches(ds, validate=False, workers=1, events=ev)
    assert (res[1].inputs_exact, res[1].inputs.get(0)) == (False, None)


def test_repeated_keys_chain_nothing(tmp_path, fake_gpu):
    """A recording before format 1.1: an exec'd image reuses the (pid, 0, seq) keys of the first,
    and its buffer ids may repeat. Sorted together, image 1's B followed image 2's A and got its
    output (A of image 1 is not replayable)."""
    ev = _trace(tmp_path, [("d", 0, 1, "X"), ("d", 1, 1, "X")])
    a1 = _disp("a", 0, [(0, "X", True, 0)])
    a1.dispatch_kind = "indirect"
    ds = [a1, _disp("b", 1, [(0, "X", False, 0)]), _disp("a", 0, [(0, "X", True, 0)]),
          _disp("b", 1, [(0, "X", False, 0)])]
    res = gpucheck.check_dispatches(ds, validate=False, workers=1, events=ev)
    assert [(r.dispatch.kernel, r.inputs_exact) for r in res if r.dispatch.kernel == "b"] \
        == [("b", False), ("b", False)]


def test_chained_replay_does_not_trust_atomic_or_faulting_producer(tmp_path, monkeypatch):
    """#5: A producer dispatch using atomics or incurring a validation OOB-write must not
    provide exact chained inputs to downstream dispatches in the same command buffer."""
    from airlean.dispatch import SUSPECT
    from airlean.gpu.runner import GpuResult

    ev = _trace(tmp_path, [("d", 0, 1, "X"), ("d", 1, 1, "X")])
    msg_w = ("Invalid Metal usage: Invalid store in 'device' or 'constant' address space at offset "
             '1024, executing compute function: "prod_oob"')
    msg_r = ("Invalid Metal usage: Invalid load in 'device' or 'constant' address space at offset "
             '2048, executing compute function: "cons"')

    def fake_run(d, *, validation=False, **_kw):
        if validation and d.kernel == "prod_oob":
            return GpuResult(status="validation", validation_messages=[msg_w])
        if validation and d.kernel == "cons":
            return GpuResult(status="validation", validation_messages=[msg_r])
        return GpuResult(buffers_out={b.index: bytes(b.length) for b in d.buffers})

    monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", fake_run)

    # Case 1: producer uses atomics -> output is not chained as exact -> consumer OOB stays SUSPECT
    p_atom = _disp("prod_atom", 0, [(0, "X", True, 0)])
    p_atom.source = "kernel void prod_atom(device atomic_uint* x [[buffer(0)]]) { atomic_fetch_add_explicit(x, 1u, memory_order_relaxed); }"
    c1 = _disp("cons", 1, [(0, "X", False, 0)])
    _, r_c1 = gpucheck.check_dispatches([p_atom, c1], workers=1, repeats=0, events=ev)
    assert r_c1.inputs_exact is False
    assert [(f.kind, f.tier) for f in r_c1.findings] == [("oob-read", SUSPECT)]

    # Case 2: producer incurs a validation oob-write -> downstream consumer OOB demoted to SUSPECT
    p_oob = _disp("prod_oob", 0, [(0, "X", True, 0)])
    c2 = _disp("cons", 1, [(0, "X", False, 0)])
    r_p2, r_c2 = gpucheck.check_dispatches([p_oob, c2], workers=1, repeats=0, events=ev)
    assert [(f.kind, f.tier) for f in r_p2.findings] == [("oob-write", CONFIRMED)]
    assert r_c2.inputs_exact is False
    assert [(f.kind, f.tier) for f in r_c2.findings] == [("oob-read", SUSPECT)]
