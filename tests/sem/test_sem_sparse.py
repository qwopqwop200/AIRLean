"""Sparse device buffers (machine.Sparse): a store of SPARSE_FROM bytes or more
is filled page by page on first access, with the same byte states as the dense setup."""
from __future__ import annotations

import tracemalloc

import numpy as np
import pytest
from sem_ref import SemOptions, machine, run_dispatch
from test_sem_ir import STORE, mod

from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.engine import runopts

# out[gid] = in[in[gid]]: exact inputs make the index exact, generated ones taint it
TWICE = """  %a = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %i = load i32, i32 addrspace(1)* %a, align 4
  %b = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %i
  %v = load i32, i32 addrspace(1)* %b, align 4
""" + STORE


def _run(body, inp, sparse_from, monkeypatch, n=4):
    monkeypatch.setattr(machine, "SPARSE_FROM", sparse_from)
    monkeypatch.setattr(runopts, "SPARSE_FROM", sparse_from)   # the Lean finder's
    data = None if inp is None else inp.tobytes()
    bufs = [BufferBinding(0, 4 * n, data=bytes(4 * n), data_valid=True, buffer_id="1"),
            BufferBinding(1, 4 * n, data=data, data_valid=data is not None, buffer_id="2")]
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1),
                 threads_per_threadgroup=(n, 1, 1), buffers=bufs)
    r = run_dispatch(mod(body), d)
    assert r.unsupported is None, r.unsupported
    return sorted((f.kind, f.tier) for f in r.findings)


@pytest.mark.parametrize("inp", [np.array([0, 1, 2, 9], np.int32), None])
def test_sparse_findings_equal_dense(inp, monkeypatch):
    dense = _run(TWICE, inp, 1 << 62, monkeypatch)
    assert dense == _run(TWICE, inp, 1, monkeypatch)
    assert (("oob-read", DEFINITE) in dense) == (inp is not None)


def test_pages_do_not_depend_on_order(monkeypatch):
    monkeypatch.setattr(machine, "SPARSE_FROM", 1)
    monkeypatch.setattr(runopts, "SPARSE_FROM", 1)   # the Lean finder's
    monkeypatch.setattr(machine, "PAGE", 64)
    monkeypatch.setattr(runopts, "PAGE", 64)   # the Lean finder's
    n = 1000
    snap = bytes(range(200))
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
                 buffers=[BufferBinding(0, 16, data=bytes(16), data_valid=True, buffer_id="1"),
                          BufferBinding(1, n, data=snap, data_valid=True, buffer_id="2")])
    got = []
    for order in (range(0, n, 64), reversed(range(0, n, 64))):
        M = machine.Machine(mod(STORE.replace("%v", "0")), d, SemOptions(), 3, 100)
        M.setup()
        a = M.buffer_views[1][0]
        for o in order:
            M.touch(a.sparse, o, o + 1)
        got.append((bytes(a.data[:n]), bytes(a.state[:n])))
    assert got[0] == got[1]
    data, state = got[0]
    assert data[:200] == snap and state == b"\x01" * 200 + b"\x02" * (n - 200)


def test_wrapped_offset_past_2_31_in_a_5_gib_buffer(monkeypatch):
    """in[sext(gid * 2^30)]: thread 1 reads at 4 GiB (in bounds), thread 2's index wraps to
    -2^31: DEFINITE, with two pages filled."""
    body = """  %m = mul i32 %gid, 1073741824
  %a = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %m
  %v = load i32, i32 addrspace(1)* %a, align 4
""" + STORE
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(3, 1, 1), threads_per_threadgroup=(3, 1, 1),
                 buffers=[BufferBinding(0, 12, data=bytes(12), data_valid=True, buffer_id="1"),
                          BufferBinding(1, 5 << 30, data=None, buffer_id="2")])
    m = mod(body)
    tracemalloc.start()         # sees NumPy and bytes allocations, also lazily zeroed ones
    try:
        r = run_dispatch(m, d)
        assert tracemalloc.get_traced_memory()[1] < 1 << 25          # 1 MB here
    finally:
        tracemalloc.stop()
    assert r.unsupported is None
    assert [(f.kind, f.tier) for f in r.findings if f.tier == DEFINITE] == [("oob-read", DEFINITE)]
    assert 1 not in r.buffers_out
