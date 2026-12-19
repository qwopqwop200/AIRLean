"""sem_ref: message and tier refinements from docs/apple-gpu.md section 9
(C4 uninitialised reads, C5 threadgroup OOB inside the window, C6 approximate operations,
C7 grid overflow, C10 two-word int64 atomic emulation)."""
from __future__ import annotations

from functools import lru_cache

import numpy as np
import pytest

from airlean.air.compile import compile_metal
from air_ref.parse import load_kernel
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.pipeline import check_launch
from sem_ref import SemOptions, fastdiv, mathtab, run_dispatch

pytestmark = pytest.mark.toolchain

SRC = r"""
#include <metal_stdlib>
using namespace metal;

kernel void uninit_tg(device int* out [[buffer(0)]], uint l [[thread_position_in_threadgroup]]) {
  threadgroup int t[64];
  if (l < 16) t[l] = 1;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  out[l] = t[l];
}

kernel void tg_oob_neighbour(device int* out [[buffer(0)]], device const int* k [[buffer(1)]],
                             uint l [[thread_position_in_threadgroup]]) {
  threadgroup int a[32];
  threadgroup int b[32];
  a[l] = 1; b[l] = 2;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  if (l == 0) a[k[0]] = 7;            // k = 40: past a, inside the 256-byte window
  threadgroup_barrier(mem_flags::mem_threadgroup);
  out[l] = a[l] + b[l];
}

kernel void idx_fast_exp(device const float* x [[buffer(0)]], device int* out [[buffer(1)]],
                         uint l [[thread_position_in_grid]]) {
  int i = int(fast::exp(x[l]));       // approximate on the GPU (up to 63 ulp)
  out[i] = 1;
}

kernel void idx_exact(device const float* x [[buffer(0)]], device int* out [[buffer(1)]],
                      uint l [[thread_position_in_grid]]) {
  int i = int(x[l] * x[l] * 220.0f);
  out[i] = 1;
}

kernel void idx_div(device const float* x [[buffer(0)]], device int* out [[buffer(1)]],
                    device const float* y [[buffer(2)]], uint l [[thread_position_in_grid]]) {
  int i = int(x[l] / y[0]);
  out[i] = 1;
}

// C6: an approximate value deciding a branch (SUSPECT) vs flowing only into data (DEFINITE)
kernel void br_fast_exp(device const float* x [[buffer(0)]], device int* out [[buffer(1)]],
                        device const int* k [[buffer(2)]], uint l [[thread_position_in_grid]]) {
  if (fast::exp(x[l]) > 22026.0f) out[k[0]] = 1;   // exp(10) = 22026.47: decided by ~1 ulp
}

kernel void data_fast_exp(device const float* x [[buffer(0)]], device float* out [[buffer(1)]],
                          device const int* k [[buffer(2)]], uint l [[thread_position_in_grid]]) {
  out[k[0] + l] = fast::exp(x[l]);                  // address exact, value approximate
}

// stream compaction: the slot a thread gets depends on the schedule
kernel void compact(device const int* x [[buffer(0)]], device atomic_uint* cnt [[buffer(1)]],
                    device int* out [[buffer(2)]], uint l [[thread_position_in_grid]]) {
  if (x[l] > 0) {
    uint i = atomic_fetch_add_explicit(cnt, 1, memory_order_relaxed);
    out[i] = x[l];
  }
}

kernel void early_return(device int* out [[buffer(0)]], constant uint& n [[buffer(1)]],
                         uint l [[thread_position_in_grid]],
                         uint t [[thread_position_in_threadgroup]]) {
  threadgroup int s[32];
  if (l >= n) return;
  s[t] = 1;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  out[l] = s[t];
}

// PyTorch c10::metal::AtomicType<long>::atomic_add
kernel void add_long(device atomic_uint* data [[buffer(0)]], device const long* v [[buffer(1)]],
                     uint l [[thread_position_in_grid]]) {
  const auto value_bits = as_type<ulong>(v[l]);
  const uint low = static_cast<uint>(value_bits);
  uint high = static_cast<uint>(value_bits >> 32);
  auto ptr = data;
  auto old_low = atomic_fetch_add_explicit(ptr, low, memory_order_relaxed);
  high += (old_low + low < old_low) ? 1 : 0;
  atomic_fetch_add_explicit(ptr + 1, high, memory_order_relaxed);
}
"""


@lru_cache(maxsize=None)
def _ll(fast):
    return str(compile_metal(text=SRC, std="metal3.2", fast_math=fast))


def mod(kernel, fast=False):
    return load_kernel(_ll(fast), kernel)


def buf(i, arr):
    d = np.ascontiguousarray(arr).tobytes()
    return BufferBinding(index=i, length=len(d), data=d, data_valid=True)


def run(kernel, n, bufs, tpt=None, fast=False, options=None):
    d = Dispatch(kernel=kernel, dispatch_kind="threads", grid=(n, 1, 1),
                 threads_per_threadgroup=(tpt or n, 1, 1), buffers=bufs)
    r = run_dispatch(mod(kernel, fast), d, options=options)
    assert r.unsupported is None, r.unsupported
    return r


def dump(r):
    return [(f.kind, f.tier, f.line, f.message) for f in r.findings]


def test_c4_uninit_read_says_m4_reads_zero():
    r = run("uninit_tg", 32, [buf(0, np.zeros(32, np.int32))])
    f = [f for f in r.findings if f.kind == "uninit-read"]
    assert f and f[0].tier == DEFINITE, dump(r)
    assert "reads as 0" in f[0].message


def test_c5_threadgroup_oob_inside_window_note():
    r = run("tg_oob_neighbour", 32, [buf(0, np.zeros(32, np.int32)), buf(1, np.array([40], np.int32))])
    f = [f for f in r.findings if f.kind == "oob-write"]
    assert f and f[0].tier == DEFINITE, dump(r)
    assert "validation does not report it" in f[0].message


def test_c6_address_from_fast_exp_is_suspect(monkeypatch):
    monkeypatch.setattr(mathtab, "tables", lambda: None)   # no measured tables: fast exp is approximate
    x = np.full(4, 10.0, np.float32)            # exp(10) = 22026 -> far out of bounds
    r = run("idx_fast_exp", 4, [buf(0, x), buf(1, np.zeros(16, np.int32))])
    oob = [f for f in r.findings if f.kind == "oob-write"]
    assert oob and all(f.tier == SUSPECT for f in oob), dump(r)


def test_c6_exact_arithmetic_stays_definite():
    x = np.full(4, 10.0, np.float32)
    r = run("idx_exact", 4, [buf(0, x), buf(1, np.zeros(16, np.int32))])
    assert [f.tier for f in r.findings if f.kind == "oob-write"] == [DEFINITE], dump(r)


@pytest.mark.parametrize("fast,model,tier", [(True, False, SUSPECT), (True, True, DEFINITE),
                                              (False, False, DEFINITE)])
def test_c6_fast_division(fast, model, tier, monkeypatch):
    """A fast division on an index path is exact only with the GPU's reciprocal table (I5)."""
    monkeypatch.setattr(fastdiv, "fast_div", (lambda: lambda x, y: x / y) if model else (lambda: None))
    x = np.full(4, 3.0, np.float32)             # 3 / 0.01 = 300 -> out of bounds
    r = run("idx_div", 4, [buf(0, x), buf(1, np.zeros(16, np.int32)),
                           buf(2, np.array([0.01], np.float32))], fast=fast)
    assert [f.tier for f in r.findings if f.kind == "oob-write"] == [tier], dump(r)


def test_c6_branch_on_approximate_value_is_suspect(monkeypatch):
    monkeypatch.setattr(mathtab, "tables", lambda: None)   # no measured tables: fast exp is approximate
    x = np.full(4, 10.0, np.float32)
    r = run("br_fast_exp", 4, [buf(0, x), buf(1, np.zeros(16, np.int32)),
                               buf(2, np.array([100], np.int32))])
    oob = [f for f in r.findings if f.kind == "oob-write"]
    assert oob and all(f.tier == SUSPECT for f in oob), dump(r)


def test_c6_data_only_approximate_value_stays_definite():
    x = np.full(4, 10.0, np.float32)
    r = run("data_fast_exp", 4, [buf(0, x), buf(1, np.zeros(16, np.float32)),
                                 buf(2, np.array([14], np.int32))])
    assert [f.tier for f in r.findings if f.kind == "oob-write"] == [DEFINITE], dump(r)


def test_c7_grid_overflow_counts_executed_threadgroups():
    d = Dispatch(kernel="k", dispatch_kind="threadgroups", grid=((1 << 26) + 3, 1, 1),
                 threads_per_threadgroup=(64, 1, 1))
    f, = check_launch(d)
    assert f.details["threadgroups_executed"] == 3 and "only 3 of" in f.message
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=((1 << 32) + 64, 1, 1),
                 threads_per_threadgroup=(64, 1, 1))
    f, = check_launch(d)
    assert f.details["threadgroups_executed"] == 1


def test_c10_two_word_int64_atomic_emulation_is_suspect():
    v = np.arange(1, 65, dtype=np.int64) << 31
    r = run("add_long", 64, [buf(0, np.zeros(2, np.uint32)), buf(1, v)], tpt=32)
    assert [f for f in r.findings if f.tier == DEFINITE] == [], dump(r)
    assert any(f.kind == "atomic64-emulation" for f in r.findings), dump(r)
    assert np.frombuffer(r.buffers_out[0], np.int64)[0] == v.sum()


def test_index_from_fetch_add_is_schedule_dependent():
    # 8 positive inputs, room for 4: the overflow is real, but which thread writes past the end
    # (and with which value) depends on the schedule -> SUSPECT, never DEFINITE
    x = np.ones(8, np.int32)
    r = run("compact", 8, [buf(0, x), buf(1, np.zeros(1, np.uint32)), buf(2, np.zeros(4, np.int32))])
    oob = [f for f in r.findings if f.kind == "oob-write"]
    assert oob and all(f.tier == SUSPECT for f in oob), dump(r)


def test_return_before_barrier_is_suspect():
    bufs = lambda: [buf(0, np.zeros(32, np.int32)), buf(1, np.array([20], np.uint32))]  # noqa: E731
    r = run("early_return", 32, bufs(), options=SemOptions(exit_before_barrier=False))
    assert not [f for f in r.findings if f.kind == "barrier-divergence"], dump(r)
    r = run("early_return", 32, bufs())
    f = [f for f in r.findings if f.kind == "barrier-divergence"]
    assert f and f[0].tier == SUSPECT and "UB per the Metal spec" in f[0].message, dump(r)


def test_oob_message_names_the_binding_of_a_shared_buffer():
    """One MTLBuffer bound twice (ggml binds K and V views of one KV buffer): an access past
    the end is named by the binding whose view starts last before it, not the first one."""
    from types import SimpleNamespace
    from sem_ref.machine import Machine
    m = Machine.__new__(Machine)
    a = SimpleNamespace(name="buffer(2) 'k' = buffer(3) 'v'")
    m.buffer_views, m.view_start = {2: (a, None, None), 3: (a, None, None)}, {2: 100, 3: 200}
    assert m._via_binding(a, 260) == "; past buffer(3) 'v', bound at +200"
    assert m._via_binding(a, 150) == "; past buffer(2) 'k', bound at +100"
    assert m._via_binding(SimpleNamespace(name="buffer(0) 'x'"), 5) == ""
