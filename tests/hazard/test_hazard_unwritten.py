"""airlean.hazard.unwritten: reads of MLX custom kernel output bytes the kernel never wrote
(`unwritten-read`, preview). A unit test on a hand-made trace (toolchain), and a recorded MLX
program (gpu)."""
import numpy as np
import pytest
from hazard_ref import lean_diff  # noqa: F401
from test_hazard import TraceBuilder
from test_hazard_bind import kernels  # noqa: F401

from airlean import hazard
from airlean.dispatch import DEFINITE, SUSPECT
from airlean.paths import VENVS

# every access-set run is also run in the interpreter and must agree (hazard_ref.py)
pytestmark = pytest.mark.usefixtures("lean_diff")

SRC = """#include <metal_stdlib>
using namespace metal;
kernel void custom_kernel_half(const device float* inp [[buffer(0)]], device float* out [[buffer(1)]],
                               uint t [[thread_position_in_grid]]) { if (t < 32) out[t] = inp[t] * 2.0f + 1.0f; }
kernel void custom_kernel_full(const device float* inp [[buffer(0)]], device float* out [[buffer(1)]],
                               uint t [[thread_position_in_grid]]) { out[t] = inp[t] * 2.0f + 1.0f; }
kernel void reader(const device float* x [[buffer(0)]], device float* y [[buffer(1)]],
                   uint t [[thread_position_in_grid]]) { y[t] = x[t] + 1.0f; }
"""
N = 64                                          # floats in each array
INP = np.arange(N, dtype="<f4")
OLD = np.arange(N, dtype="<f4") * 3.0 + 100.0   # what the reused buffer held before


def _unwritten(tmp_path, producer="custom_kernel_half", read=N, fill=False, cpu=None, snap=True,
               copy=False, notes=None):
    """unwritten-read findings of: producer(I -> X) in command buffer 1 (after a blit fill of X
    when `fill`), then reader(X -> Y) over `read` threads in command buffer 2 (with `copy`: a
    blit copies X to Z first, and the reader reads Z). The reader sees what the producer wrote
    and OLD elsewhere; `cpu` (slice, value): bytes changed in between by something the trace
    does not show; snap: the reader has a snapshot of X (Z)."""
    tb = TraceBuilder(tmp_path)
    for b in "IXYZ":
        tb.buffer(b, length=4 * N)
    tb.e(ev="cb", cb=1, q=100, unretained=1)
    if fill:
        tb.e(ev="enc", enc=9, cb=1, kind="blit", concurrent=False)
        tb.e(ev="blit", enc=9, cb=1, op="fill", dst=["X", tb.uids["X"]], dst_off=0, size=4 * N, value=0)
        tb.e(ev="end", enc=9, cb=1)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=False)
    p = tb.dispatch(10, 1, producer, ["I", "X"])
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1)
    tb.e(ev="complete", cb=1, status=4)
    tb.e(ev="cb", cb=2, q=100, unretained=1)
    if copy:
        tb.e(ev="enc", enc=19, cb=2, kind="blit", concurrent=False)
        tb.e(ev="blit", enc=19, cb=2, op="copy", src=["X", tb.uids["X"]], src_off=0,
             dst=["Z", tb.uids["Z"]], dst_off=0, size=4 * N)
        tb.e(ev="end", enc=19, cb=2)
    tb.e(ev="enc", enc=20, cb=2, kind="compute", concurrent=False)
    q = tb.dispatch(20, 2, "reader", ["Z" if copy else "X", "Y"])
    tb.e(ev="end", enc=20, cb=2)
    tb.e(ev="commit", cb=2)
    tb.e(ev="complete", cb=2, status=4)
    seen = OLD.copy()
    k = N if producer == "custom_kernel_full" else 32
    seen[:k] = (INP * 2 + 1)[:k]
    if cpu is not None:
        seen[cpu[0]] = cpu[1]
    for d, grid, views in ((p, N, (INP, OLD)), (q, read, (seen, np.zeros(N, "<f4")))):
        d.source, d.dispatch_kind, d.grid, d.threads_per_threadgroup = SRC, "threads", (grid, 1, 1), (32, 1, 1)
        for b, v in zip(d.buffers, views):
            b.length = b.alloc_length = 4 * N
            b.data, b.data_valid = v.tobytes(), True
    if not snap:
        q.buffers[0].data, q.buffers[0].data_valid = None, False
    return [f for f in hazard.check_recording(tb.write(), gpu=False, notes=notes)
            if f.kind == "unwritten-read"]


@pytest.mark.toolchain
def test_read_of_bytes_the_producer_never_wrote(tmp_path):
    """The producer writes the first half of its fresh output; the reader adds 1 to every
    element and stores it: the second half is garbage reaching the reader's output."""
    from airlean.engine.findings import gate_preview, tier_violation
    (f,) = _unwritten(tmp_path)
    assert (f.tier, f.kernel) == (DEFINITE, "custom_kernel_half")
    det = f.details
    assert det["bytes"] == [(128, 256)] and det["kernel_q"] == "reader"
    assert det["use"].startswith("value stored") and det["rule"] == "unwritten-read"
    assert tier_violation(f) is None
    gate_preview([f])
    assert f.tier == SUSPECT and f.details["preview"]


@pytest.mark.toolchain
@pytest.mark.parametrize("kw", [
    dict(producer="custom_kernel_full"),        # every byte written
    dict(read=32),                              # the reader reads only the written half
    dict(fill=True),                            # an init_value fill before the producer
    dict(cpu=(slice(40, 41), -1.0)),            # an unwritten byte changed: a CPU write
    dict(copy=True, cpu=(slice(40, 41), -1.0)),  # the same in the copy the reader reads
    dict(copy=True, read=32),                   # the copy's reader reads only the written half
])
def test_no_finding_without_an_unwritten_read(tmp_path, kw):
    assert _unwritten(tmp_path, **kw) == []


@pytest.mark.toolchain
def test_garbage_followed_through_a_blit_copy(tmp_path):
    """A blit copies the half-written output to another buffer, which the reader reads: the
    copy moves the garbage, and its reader's use is the finding (one step)."""
    (f,) = _unwritten(tmp_path, copy=True)
    assert (f.tier, f.kernel, f.details["kernel_q"]) == (DEFINITE, "custom_kernel_half", "reader")
    assert f.details["bytes"] == [(128, 256)] and f.details["copied_to"] == "Z"
    assert "a blit copies them to MTLBuffer Z" in f.message


@pytest.mark.toolchain
@pytest.mark.parametrize("cap, note", [
    ("MAX_RUNS", "1 mx.fast.metal_kernel launch(es) of process 7 (epoch 0) were not checked "
                 "for unwritten-read"),
    ("PER_SHAPE", "1 reader(s) of mx.fast.metal_kernel outputs of process 7 (epoch 0) were not "
                  "checked for unwritten-read"),
])
def test_caps_are_noted(tmp_path, monkeypatch, cap, note):
    """Work the caps skip is a coverage note, not a silent drop."""
    from airlean.hazard import unwritten
    monkeypatch.setattr(unwritten, cap, 0)
    notes = []
    assert _unwritten(tmp_path, notes=notes) == []
    (got,) = [n for n in notes if "unwritten-read" in n[0]]
    assert got[0].startswith(note) and got[1] is False


@pytest.mark.toolchain
@pytest.mark.parametrize("kw, why", [
    (dict(snap=False), "the snapshots do not hold"),
    (dict(cpu=(slice(0, 32), 5.0)), "does not see the values the producer wrote"),
])
def test_unknown_contents_are_suspect(tmp_path, kw, why):
    (f,) = _unwritten(tmp_path, **kw)
    assert f.tier == SUSPECT and why in f.message


MLX0325 = VENVS / "mlx0325" / "bin" / "python"

MLX_PROGRAM = """
import mlx.core as mx
x = mx.arange(1024, dtype=mx.float32)
for name, body, read in (("half_all", "if (t < 512) out[t] = inp[t] * 2.0f + 1.0f;", 1024),
                         ("full_all", "out[t] = inp[t] * 2.0f + 1.0f;", 1024),
                         ("half_part", "if (t < 512) out[t] = inp[t] * 2.0f + 1.0f;", 512)):
    old = x * 3.0 + 5.0
    mx.eval(old)
    del old                       # its buffer goes back to MLX's cache, data and all
    k = mx.fast.metal_kernel(name=name, input_names=["inp"], output_names=["out"],
                             source="uint t = thread_position_in_grid.x;\\n" + body)
    (y,) = k(inputs=[x], output_shapes=[(1024,)], output_dtypes=[mx.float32],
             grid=(1024, 1, 1), threadgroup=(256, 1, 1))
    mx.eval(y)
    mx.eval(y[:read] + 1.0)
"""


@pytest.mark.gpu
def test_recorded_mlx_program(tmp_path):
    """A kernel that writes half of its output, read whole by an MLX op: DEFINITE; the same
    with every element written, or read only where written: nothing."""
    if not MLX0325.exists():
        pytest.skip(f"needs {MLX0325}")
    from airlean.record.recorder import record
    rec = tmp_path / "k.jsonl"
    assert record(MLX_PROGRAM, rec, python=str(MLX0325))
    fs = [f for f in hazard.check_recording(rec, gpu=False) if f.kind == "unwritten-read"]
    assert [(f.kernel.split("_")[2], f.tier) for f in fs] == [("half", DEFINITE)]
    assert fs[0].kernel.startswith("custom_kernel_half_all") and fs[0].details["bytes"] == [(2048, 4096)]


def _rand_read(rng):
    """Random arguments of unwritten._read: a producer writing part of output X, the bytes it
    left unwritten, a reader of X (or, through a blit copy, of Z), its snapshot mostly the
    producer's values, and the reader's run on the unwritten bytes (`run_access`, patched)."""
    from types import SimpleNamespace

    from airlean.dispatch import BufferBinding, Dispatch
    hi = rng.randint(8, 48)
    lo = rng.randint(0, hi - 1)
    ty = rng.choice(("float", "half", "bfloat", "int", "short", "long", "uchar", None))

    def snap(k, like=None):
        data = bytearray(rng.choice((0, 3, 9)) for _ in range(k))
        if like is not None:
            data[:len(like)] = like[:k]
            for _ in range(rng.randint(0, 2)):
                if k:
                    data[rng.randrange(k)] = rng.choice((0, 3, 9, 0x80))
        return bytes(data)
    acc = hazard.Access(complete=rng.random() < 0.9)
    w = np.zeros(rng.randint(lo, hi), np.uint8)
    w[rng.randint(0, len(w)):] = 1
    acc.writes["X"] = w
    fin = np.frombuffer(snap(len(w)), np.uint8).copy()
    acc.final["X"] = (fin, np.array([rng.choice((1, 1, 1, 2)) for _ in w], np.uint8))
    pdata = snap(hi)
    p = Dispatch(kernel="custom_kernel_p", seq=1, buffers=[BufferBinding(
        1, hi, buffer_id="X", alloc_length=hi, data=pdata, data_valid=rng.random() < 0.9)])
    gap = np.zeros(hi, bool)
    gap[lo:hi] = np.array([rng.random() < 0.8 for _ in range(hi - lo)]) & (np.arange(lo, hi) >= len(w))
    seen = bytearray(pdata)
    seen[:len(w)] = bytes(fin)
    via = None
    if rng.random() < 0.3:
        s = rng.randint(0, hi - 1)
        e, off = rng.randint(s, hi + 4), rng.randint(0, 8)
        via = ("Z", s, e, off)
        zlen = rng.randint(0, off + e - s + 4)
        z = bytearray(snap(zlen))
        for i in range(s, min(e, hi)):
            if off + i - s < zlen:
                z[off + i - s] = seen[i]
        q = Dispatch(kernel="reader", seq=2, buffers=[BufferBinding(
            0, zlen, buffer_id="Z", alloc_length=zlen, data=bytes(z), data_valid=True)])
    else:
        q = Dispatch(kernel="reader", seq=2, buffers=[BufferBinding(
            0, hi, buffer_id="X", alloc_length=hi, data=snap(hi, seen), data_valid=rng.random() < 0.9)])
    qbid = "Z" if via else "X"
    qacc = hazard.Access(complete=True)
    for m in (qacc.reads, qacc.writes):
        if rng.random() < 0.5:
            m[qbid] = np.array([rng.choice((0, 1, 1, 2)) for _ in range(rng.randint(0, hi + 8))], np.uint8)
    qacc.uses = [(rng.randint(1, 9), "value stored", rng.randint(1, 9), rng.random() < 0.3,
                  rng.randint(0, hi), 4) for _ in range(rng.choice((0, 1, 1, 2)))]
    qacc.generated, qacc.saturated = rng.random() < 0.1, rng.random() < 0.1
    t = SimpleNamespace(pid=7, epoch=0)
    return (t, p, q, "X", (1, lo, hi, ty), acc, gap, 60.0, via), qacc


@pytest.mark.lean
def test_lean_unwritten_comparisons_are_the_pythons(monkeypatch, cases=300):
    """unwritten._unwritten and _read (Lean's comparisons, hazardcheck unwritten_gap and
    unwritten_read) equal the Python ones they replaced (tests/hazard_ref.py) on random
    producers, readers, snapshots and reader runs."""
    import random

    from hazard_ref import _ranges, read_ref, unwritten_ref

    from airlean.hazard import unwritten
    rng = random.Random(0)
    tiers = set()
    for _ in range(cases):
        args, qacc = _rand_read(rng)
        acc, (lo, hi) = args[5], args[4][1:3]
        g = unwritten_ref(acc, "X", lo, hi)
        assert unwritten._unwritten(acc, "X", lo, hi) == (None if g is None else _ranges(g))
        monkeypatch.setattr(unwritten, "run_access", lambda *a, **k: qacc)
        want = read_ref(*args)
        rs = _ranges(args[6])
        got = unwritten._read(*args[:6], rs, *args[7:])
        assert (got and got.to_dict()) == (want and want.to_dict())
        tiers.add(want and want.tier)
    assert tiers == {None, SUSPECT, DEFINITE}


def _rand_walk_trace(rng, texts: dict):
    """A random process image for the unwritten-read walk: dispatches with and without a
    dispatch line, blit copies and fills on a few buffers, some command buffers never
    committed, and kernels whose AIR declares random arguments (`texts`: name -> text), so
    that a binding may be one the kernel cannot access, or one it may write."""
    from test_hazard_bind import rand_kernel

    from airlean.dispatch import BufferBinding, Dispatch
    from airlean.hazard.trace import Op, Trace
    t = Trace(pid=1)
    ncb = rng.randint(1, 4)
    for cb in range(ncb):
        t.cbs[cb] = dict(commit=None if rng.random() < 0.15 else 1000 + cb, encs=[])
    dmap = {}
    for k in range(4):
        if rng.random() < 0.9:
            texts[f"k{k}"] = rand_kernel(rng, f"k{k}")
    for n in range(rng.randint(1, 24)):
        kind = rng.choice(("dispatch", "dispatch", "dispatch", "copy", "fill"))
        op = Op(n, 1, 0, rng.randrange(ncb), kind)
        if kind == "dispatch":
            op.seq = n
            us = rng.sample(range(1, 6), rng.randint(1, 3))
            for u in us:
                op.bufs[u] = f"B{u}"
            if rng.random() < 0.85:
                dmap[(1, 0, n)] = Dispatch(kernel=f"k{rng.randrange(4)}", seq=n, pid=1, buffers=[
                    BufferBinding(i, 64, buffer_id=f"B{u}", alloc_length=64)
                    for i, u in zip(rng.sample(range(5), len(us)), us)])
        else:
            dst = rng.randint(1, 5)
            lo = rng.randint(0, 64)
            op.bufs[dst] = f"B{dst}"
            op.writes[dst] = [(lo, lo + 16)]
            if kind == "copy":
                src = rng.randint(1, 5)
                op.bufs[src] = f"B{src}"
                op.reads[src] = [(lo // 2, lo // 2 + 16)]
        t.ops.append(op)
    return t, dmap


@pytest.mark.lean
def test_lean_unwritten_walk_is_the_pythons(kernels, cases=600):  # noqa: F811 - the fixture
    """The readers of an output and the fill before it (Lean's walk, hazardcheck
    `unwritten_walk`, with the binding facts Lean reads from the lines and the AIR) equal the
    Python walk they replaced (tests/hazard_ref.py) on random process images: the stop at the
    first operation that may write, uncommitted operations, bindings the kernel cannot access,
    blit copies followed one step."""
    import random

    from hazard_ref import filled_before_ref, reads_ref
    from test_hazard_bind import _modes

    from airlean.hazard import unwritten
    rng = random.Random(0)
    seen = {"reads": 0, "via": 0, "filled": 0}
    for _ in range(cases):
        kernels.clear()
        t, dmap = _rand_walk_trace(rng, kernels)
        modes = _modes(kernels)
        q = [(i, u) for i, op in enumerate(t.ops) for u in op.bufs]
        walks = unwritten.walk(t, dmap, q)
        for i, u in q:
            want = reads_ref(t, i, u, dmap, modes)
            assert unwritten.readers_of(t, dmap, walks[(i, u)]) == want, (i, u)
            assert walks[(i, u)]["filled"] == filled_before_ref(t, i, u, dmap, modes)
            seen["reads"] += bool(want)
            seen["via"] += any(v for _q, v in want)
            seen["filled"] += walks[(i, u)]["filled"]
    assert all(seen.values()), seen
