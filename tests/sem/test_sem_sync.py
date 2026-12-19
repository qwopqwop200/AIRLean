"""sem_ref: cross-threadgroup synchronisation through atomics (docs/apple-gpu.md C1),
spin-waits across threadgroups (C8) and same-simdgroup race messages (C3).

Message passing between threadgroups is a race unless release/acquire atomics or device-scope
fences order it (MEASURED on M4: 20-31% weak outcomes with plain data and a plain or relaxed
flag, 0 with release/acquire or seq_cst fences). The interpreter runs threadgroups one after
another, so it must model the happens-before edges itself.
"""
from __future__ import annotations

from functools import lru_cache
from pathlib import Path

import numpy as np
import pytest

from conftest import compile_test_kernel
from air_ref.parse import load_kernel
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from sem_ref import run_dispatch

pytestmark = pytest.mark.toolchain

KDIR = Path(__file__).parents[1] / "kernels"
FENCE = Path(__file__).parents[2] / "corpus/mlx/mlx/backend/metal/kernels/fence.metal"


@lru_cache(maxsize=None)
def _ll(src, std):
    return str(compile_test_kernel(src, std=std))


@lru_cache(maxsize=None)
def module(kernel, src=KDIR / "sem_sync.metal", std="metal4.1"):
    return load_kernel(_ll(src, std), kernel)


def buf(index, arr):
    data = np.ascontiguousarray(arr).tobytes()
    return BufferBinding(index=index, length=len(data), data=data, data_valid=True)


def run(kernel, ntg=2, tpt=32, nbuf=64, flag=0, src=KDIR / "sem_sync.metal", std="metal4.1",
        extra=()):
    d = Dispatch(kernel=kernel, dispatch_kind="threadgroups", grid=(ntg, 1, 1),
                 threads_per_threadgroup=(tpt, 1, 1),
                 buffers=[buf(0, np.zeros(nbuf, np.int32)), buf(1, np.array([flag], np.int32)),
                          buf(2, np.zeros(nbuf, np.int32))] + list(extra))
    r = run_dispatch(module(kernel, src, std), d)
    assert r.unsupported is None, r.unsupported
    return r


def kinds(r, tier):
    return sorted({f.kind for f in r.findings if f.tier == tier})


def dump(r):
    return [(f.kind, f.tier, f.line, f.message) for f in r.findings]


def out(r, n=1):
    return np.frombuffer(r.buffers_out[2], np.int32)[:n]


# --------------------------------------------------------------------------- C1
@pytest.mark.parametrize("k", ["mp_relacq", "mp_fence", "mp_barrier_relacq"])
def test_release_acquire_message_passing_is_not_a_race(k):
    r = run(k)
    assert r.findings == [], dump(r)
    assert out(r)[0] in (42, 1)


def test_relaxed_flag_message_passing_is_a_definite_race():
    # the consumer spins until it sees the flag, so the plain read happens in every schedule
    r = run("mp_relaxed_spin")
    races = [f for f in r.findings if f.kind == "race" and f.tier == DEFINITE]
    assert races, dump(r)
    assert races[0].details.get("relaxed_only"), races[0].message
    assert "relaxed atomics" in races[0].message


def test_flag_guarded_read_is_schedule_dependent():
    # `if (flag == 1) read`: whether the read happens depends on the value the relaxed load
    # returns, which depends on the schedule -> SUSPECT (still reported, with the relaxed note)
    r = run("mp_relaxed")
    assert kinds(r, DEFINITE) == [], dump(r)
    races = [f for f in r.findings if f.kind == "race"]
    assert races and "relaxed atomics" in races[0].message, dump(r)


def test_fence_on_one_side_only_is_a_race():
    r = run("mp_fence_one_side")
    assert kinds(r, DEFINITE) == ["race"], dump(r)


def test_barrier_plus_relaxed_flag_is_a_race():
    # threadgroup_barrier(mem_device) is threadgroup-scoped: with a relaxed flag it gives no
    # cross-threadgroup order (MEASURED: 3,338 / 163,840 weak message-passing outcomes). Here
    # the read is guarded by `if (ok == 1)`, a schedule-dependent value: SUSPECT, reported as a
    # relaxed-only race (the spin-wait form, splitk_relaxed, is DEFINITE)
    r = run("mp_barrier_relaxed")
    assert kinds(r, DEFINITE) == [], dump(r)
    races = [f for f in r.findings if f.kind == "race"]
    assert races and races[0].details.get("relaxed_only"), dump(r)


@pytest.mark.parametrize("k,definite", [("last_block_sum", []), ("last_block_sum_acqrel", []),
                                        ("last_block_sum_relaxed", [])])
def test_last_block_reduction(k, definite):
    # which threadgroup sees the last count is the schedule's choice: the relaxed variant's
    # race is reported, but SUSPECT (the fetch_add result is schedule-dependent)
    r = run(k, ntg=4)
    assert kinds(r, DEFINITE) == definite, dump(r)
    if k.endswith("relaxed"):
        assert "race" in kinds(r, SUSPECT), dump(r)
    assert out(r)[0] == 1 + 2 + 3 + 4


# decoupled look-back scan, split-K semaphore, last-block reduction (C1). The relaxed variants
# are races (eval/research/probes/sync.py measures them on the GPU; see docs/apple-gpu.md section 2)
def _scan_bufs(ntg):
    x = (np.arange(ntg * 32, dtype=np.int32) * 7) % 11
    return x, [buf(0, x), buf(1, np.zeros(ntg, np.int32)), buf(2, np.zeros(ntg * 32, np.int32)),
               buf(3, np.zeros(ntg, np.int32)), buf(4, np.zeros(ntg, np.int32))]


def _run_bufs(kernel, ntg, bufs):
    d = Dispatch(kernel=kernel, dispatch_kind="threadgroups", grid=(ntg, 1, 1),
                 threads_per_threadgroup=(32, 1, 1), buffers=bufs)
    r = run_dispatch(module(kernel), d)
    assert r.unsupported is None, r.unsupported
    return r


@pytest.mark.parametrize("k", ["dlb_scan_relacq", "dlb_scan_fence"])
def test_decoupled_lookback_scan_is_not_a_race(k):
    x, bufs = _scan_bufs(6)
    r = _run_bufs(k, 6, bufs)
    assert r.findings == [], dump(r)
    assert (np.frombuffer(r.buffers_out[2], np.int32) == np.cumsum(x)).all()


def test_decoupled_lookback_scan_relaxed_is_reported():
    # which flag value (aggregate or inclusive prefix) the look-back sees is the schedule's
    # choice, so the plain read it guards is a SUSPECT race, never silently accepted
    _, bufs = _scan_bufs(6)
    r = _run_bufs("dlb_scan_relaxed", 6, bufs)
    races = [f for f in r.findings if f.kind == "race"]
    assert races and "relaxed atomics" in races[0].message, dump(r)


def _splitk(kernel, ntg=5):
    p = np.arange(ntg * 32, dtype=np.int32)
    r = _run_bufs(kernel, ntg, [buf(0, p), buf(1, np.zeros(1, np.int32)),
                                buf(2, np.zeros(32, np.int32))])
    assert (np.frombuffer(r.buffers_out[2], np.int32) == p.reshape(ntg, 32).sum(0)).all()
    return r


@pytest.mark.parametrize("k", ["splitk_relacq", "splitk_fence"])
def test_splitk_semaphore_is_not_a_race(k):
    r = _splitk(k)
    assert r.findings == [], dump(r)


@pytest.mark.parametrize("k", ["splitk_relaxed", "splitk_tgfence"])
def test_splitk_semaphore_without_device_ordering_is_a_race(k):
    # relaxed semaphore + threadgroup_barrier(mem_device), or fences of threadgroup scope: the
    # Metal model gives no cross-threadgroup order (and the GPU shows weak outcomes)
    r = _splitk(k)
    assert "race" in kinds(r, DEFINITE), dump(r)


def test_last_block_wide_is_not_definite():
    r = run("last_block_wide", ntg=4, nbuf=4 * 32)
    assert kinds(r, DEFINITE) == [], dump(r)
    assert (out(r, 32) == 1 + 2 + 3 + 4).all()


# --------------------------------------------------------------------------- C8
# lean/AIRLean/Model/Progress.lean: when every wait is released by an earlier threadgroup or earlier
# inside its own threadgroup, every occupancy-bound execution finishes (obe_terminates), so no
# report; a release by a later threadgroup hangs only for some capacities (obe_hang,
# obe_hang_needs_all), so it is SUSPECT, never DEFINITE.
def test_spin_on_later_threadgroup_is_occupancy_hang():
    r = run("spin_on_later", ntg=4)
    assert kinds(r, DEFINITE) == [], dump(r)
    assert "occupancy-hang" in kinds(r, SUSPECT), dump(r)
    assert out(r)[0] == 42          # the parked threadgroup resumed and read the published value


def test_spin_on_earlier_threadgroup_is_fine():
    r = run("spin_on_earlier", ntg=4)
    assert r.findings == [], dump(r)
    assert out(r)[0] == 42


def test_spin_chain_released_earlier_is_fine():
    r = run("spin_chain", ntg=4)
    assert r.findings == [], dump(r)
    assert list(out(r, 4)) == [1, 2, 3, 4]


def test_spin_on_unset_flag_is_reported_quickly():
    r = run("spin_forever", ntg=1)
    assert kinds(r, DEFINITE) == [], dump(r)
    nt = [f for f in r.findings if f.kind == "nonterminating"]
    assert nt and "spin-waits" in nt[0].message, dump(r)
    assert r.steps < 200_000


# --------------------------------------------------------------------------- MLX fence.metal
def _fence(kernel, ts, value, grid=1):
    d = Dispatch(kernel=kernel, dispatch_kind="threads", grid=(grid, 1, 1),
                 threads_per_threadgroup=(min(grid, 32), 1, 1),
                 buffers=[buf(0, np.array(ts, np.uint32))],
                 bytes_args=[__import__("airlean.dispatch", fromlist=["BytesBinding"])
                             .BytesBinding(index=1, data=np.uint32(value).tobytes())])
    r = run_dispatch(module(kernel, FENCE, None), d)
    assert r.unsupported is None, r.unsupported
    return r


@pytest.mark.corpus(FENCE)
def test_mlx_fence_kernels():
    r = _fence("input_coherent", list(range(64)), 64, grid=64)
    assert r.findings == [], dump(r)
    r = _fence("fence_update", [0], 7)
    assert r.findings == [], dump(r)
    assert np.frombuffer(r.buffers_out[0], np.uint32)[0] == 7
    r = _fence("fence_wait", [9], 7)            # already signalled
    assert r.findings == [], dump(r)
    r = _fence("fence_wait", [3], 7)            # signalled by the host later: spins here
    assert kinds(r, DEFINITE) == [], dump(r)
    assert any(f.kind == "nonterminating" and "spin-waits" in f.message for f in r.findings)


# --------------------------------------------------------------------------- C3
def test_same_simdgroup_messages_convergent_vs_divergent():
    r = run("sg_convergent", ntg=1)
    assert kinds(r, DEFINITE) == [], dump(r)
    assert any("convergent" in f.message for f in r.findings if f.kind == "race"), dump(r)
    r = run("sg_divergent", ntg=1)
    assert kinds(r, DEFINITE) == [], dump(r)
    assert any("divergent branch" in f.message for f in r.findings if f.kind == "race"), dump(r)
    # neither block dominates the other, but the read region reaches the write region:
    # sequential under lock-step, not two arms (SimdOrder.before_ordered)
    r = run("sg_sequential", ntg=1)
    races = [f for f in r.findings if f.kind == "race"]
    assert races and all(f.tier == SUSPECT for f in races), dump(r)
    assert not any("divergent branch" in f.message for f in races), dump(r)


def test_divergent_collective_does_not_order_the_other_arm():
    """A collective orders two lanes' accesses only if both took part (SimdPhases.lean: every
    live lane does). Here the reading lanes returned before the collective of the other arm,
    which the GPU ran first (M4 Pro): the pair stays a SUSPECT race."""
    r = run("sg_divergent_collective", ntg=1)
    races = [f for f in r.findings if f.kind == "race"]
    assert races and all(f.tier == SUSPECT for f in races), dump(r)
    assert any("divergent branch" in f.message for f in races), dump(r)
    # lanes that returned before touching memory do not matter
    r = run("sg_collective_after_return", ntg=1)
    assert r.findings == [], dump(r)
    out = np.frombuffer(r.buffers_out[2], np.int32)[:24]
    assert list(out) == [(lane + 1) % 24 + 24 for lane in range(24)]


# --------------------------------------------------------------------------- RMW taint
def test_rmw_on_unknown_counter_stays_tainted():
    """Regression (PyTorch 2.15 cumsum_contig_decoupled_*): a tile counter claimed with
    atomic_fetch_add from a buffer without a valid snapshot must keep its taint after the first
    fetch_add; otherwise later threadgroups index memory with an "exact" huge tile id and get
    DEFINITE out-of-bounds findings."""
    big = np.array([1 << 20], np.int32)
    cnt = BufferBinding(index=1, length=4, data=big.tobytes(), data_valid=False)
    d = Dispatch(kernel="claim_tile", dispatch_kind="threadgroups", grid=(3, 1, 1),
                 threads_per_threadgroup=(32, 1, 1),
                 buffers=[buf(0, np.zeros(96, np.int32)), cnt, buf(2, np.zeros(96, np.int32))])
    r = run_dispatch(module("claim_tile"), d)
    assert r.unsupported is None, r.unsupported
    assert kinds(r, DEFINITE) == [], dump(r)
    assert any(f.kind.startswith("oob") for f in r.findings), dump(r)


def test_two_writes_in_the_partial_last_word_of_a_buffer():
    """A uchar buffer whose length is not a multiple of 4 ends in a partial word; a thread
    writing two of its bytes crashed the per-byte write record (IndexError, char integer
    functions on the GPU tests)."""
    d = Dispatch(kernel="bytes_in_partial_word", dispatch_kind="threads", grid=(1, 1, 1),
                 threads_per_threadgroup=(1, 1, 1), buffers=[buf(0, np.zeros(6, np.uint8))])
    r = run_dispatch(module("bytes_in_partial_word"), d)
    assert r.unsupported is None and r.findings == [], (r.unsupported, r.findings)
    assert r.buffers_out[0][4:] == b"\x01\x02"
