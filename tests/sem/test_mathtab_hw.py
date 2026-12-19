"""Measured math tables (airlean/gpu/mathtab.py; the models in tests/sem_ref/mathtab.py)
against the GPU.

* The tables of this GPU are the ones `airlean.gpu.mathtab.KNOWN` records.
* The fp32 models (fast rsqrt and sqrt, exp2, fast exp and exp10) give the GPU's result for every
  one of the 2^32 inputs: a kernel computes the model with integer operations from the tables and
  counts the inputs where it differs (a few seconds).
* The interpreter computes every tabled function bit for bit, and an index computed from one is
  exact, except where the back end rewrites the call with its neighbours (docs/apple-gpu.md 4.6).
"""
from __future__ import annotations

import numpy as np
import pytest
from air_ref.parse import load_kernel
from conftest import require_gpu_result
from sem_ref import mathtab, run_dispatch

from airlean.air.compile import compile_metal
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.gpu.mathtab import KNOWN

pytestmark = [pytest.mark.gpu, pytest.mark.toolchain]

runner = pytest.importorskip("airlean.gpu.runner")


@pytest.fixture(scope="module")
def tabs():
    from airlean.tools.doctor import device
    try:
        name = device()[0]
    except RuntimeError as e:
        pytest.skip(str(e))
    if name not in KNOWN:
        pytest.skip(f"no math tables of this GPU ({name})")
    t = mathtab.tables()
    assert t is not None, "the tables of this GPU differ from the ones gpu.mathtab.KNOWN records"
    return t


def _gpu(src, kernel, n, bufs, fast=True, tg=256):
    d = Dispatch(kernel=kernel, dispatch_kind="threads", grid=(n, 1, 1),
                 threads_per_threadgroup=(tg, 1, 1),
                 buffers=[BufferBinding(index=i, length=len(b), data=b, data_valid=True)
                          for i, b in enumerate(bufs)])
    ll = str(compile_metal(text=src, std="metal3.2", fast_math=fast))
    g = runner.run_on_gpu(d, code=ll, isolate=False, timeout_s=120)
    require_gpu_result(g)
    return ll, d, g


EXHAUSTIVE = r"""
#include <metal_stdlib>
using namespace metal;
uint exp2m(device const uint* t, float x) {
  uint b = as_type<uint>(x), e = (b >> 23) & 0xFF;
  if (e == 255 && (b & 0x7FFFFF)) return 0x7fc00000u;
  if (e < 104) return 0x3f800000u;
  if (x >= 128.0f) return 0x7f800000u;
  if (x < -160.0f) return 0u;
  int f = int(floor(x * 8388608.0f));
  uint v = t[f & 0x7FFFFF];
  int te = int((v >> 23) & 0xFF) + (f >> 23);
  return te >= 1 ? ((v & 0x7FFFFFu) | (uint(te) << 23)) : 0u;
}
uint rsqrtm(device const uint* r, uint b) {
  uint e = (b >> 23) & 0xFF, m = b & 0x7FFFFF;
  if (e == 255 && m) return 0x7fc00000u;
  if (e == 0) return (b & 0x80000000u) | 0x7f800000u;
  if (b >> 31) return 0x7fc00000u;
  if (e == 255) return 0u;
  uint p = (e - 127) & 1, v = r[p * 0x800000u + m];
  return (v & 0x7FFFFFu) | (uint(int((v >> 23) & 0xFF) - (int(e) - 127 - int(p)) / 2) << 23);
}
uint sqrtm(device const uint* r, uint b) {
  uint e = (b >> 23) & 0xFF;
  if ((e == 255 && (b & 0x7FFFFF)) || ((b >> 31) && e)) return 0x7fc00000u;
  if (e == 0) return b & 0x80000000u;
  if (e == 255) return b;
  return as_type<uint>(as_type<float>(b) * as_type<float>(rsqrtm(r, b)));
}
kernel void k(device const uint* t [[buffer(0)]], device const uint* r [[buffer(1)]],
              device atomic_uint* c [[buffer(2)]], constant uint& base [[buffer(3)]],
              uint i [[thread_position_in_grid]]) {
  uint b = base + i;
  float x = as_type<float>(b);
  uint bad = uint(as_type<uint>(fast::rsqrt(x)) != rsqrtm(r, b))
           | uint(as_type<uint>(fast::sqrt(x)) != sqrtm(r, b)) << 1
           | uint(as_type<uint>(precise::exp2(x)) != exp2m(t, x)) << 2
           | uint(as_type<uint>(fast::exp2(x)) != exp2m(t, x)) << 3
           | uint(as_type<uint>(fast::exp(x)) != exp2m(t, x * 1.44269504088896341f)) << 4
           | uint(as_type<uint>(fast::exp10(x)) != exp2m(t, x * 3.32192809488736235f)) << 5;
  for (uint j = 0; j < 6; j++)
    if (bad & (1u << j)) atomic_fetch_add_explicit(&c[j], 1, memory_order_relaxed);
  if ((b & 0xFFFF) == 0) atomic_fetch_add_explicit(&c[6], 1, memory_order_relaxed);   // ran
}
"""


def test_fp32_models_every_input(tabs):
    """fast::rsqrt, fast::sqrt, exp2 (precise and fast), fast::exp and fast::exp10 equal the
    models on all 2^32 fp32 bit patterns."""
    m = np.arange(2 * mathtab.N23, dtype=np.uint32)
    ref = np.array([mathtab.rsqrt_ref(0, 0), mathtab.rsqrt_ref(1, 0)])   # spot check of the reference
    x = ((m & 0x7FFFFF) | ((127 + (m >> 23)) << 23)).view(np.float32).astype(np.float64)
    r = (1.0 / np.sqrt(x)).astype(np.float32).view(np.uint32).astype(np.int64) + tabs.rsq
    assert list(r[[0, mathtab.N23]]) == list(ref + tabs.rsq[[0, mathtab.N23]])
    r, t = r.astype(np.uint32).tobytes(), tabs.exp2t.astype(np.uint32).tobytes()
    bad = np.zeros(7, np.int64)
    ch = 1 << 28
    for base in range(0, 1 << 32, ch):
        _, _, g = _gpu(EXHAUSTIVE, "k", ch, [t, r, bytes(28), np.uint32(base).tobytes()], fast=False)
        bad += np.frombuffer(g.buffers_out[2], np.uint32)
    assert bad.tolist() == [0] * 6 + [1 << 16]


VALUES = r"""
#include <metal_stdlib>
using namespace metal;
kernel void f32(device const float* x [[buffer(0)]], device float* o [[buffer(1)]],
                uint i [[thread_position_in_grid]]) {
  float a = x[i]; uint n = %(n)d;
  o[i] = fast::rsqrt(a); o[i + n] = fast::sqrt(a); o[i + 2 * n] = precise::exp2(a);
  o[i + 3 * n] = fast::exp(a); o[i + 4 * n] = fast::exp10(a);
  float4 v = float4(a, -a, a * 0.5f, 1.0f); o[i + 5 * n] = fast::sqrt(v).z;
}
kernel void f16(device const half* x [[buffer(0)]], device half* o [[buffer(1)]],
                uint i [[thread_position_in_grid]]) {
  half a = x[i]; uint n = %(n)d;
%(half)s
}
"""


def test_interpreter_bit_exact(tabs):
    """The interpreter's results of the tabled functions are the GPU's, bit for bit (NaNs count as
    equal: their sign depends on the kernel around them)."""
    rng = np.random.default_rng(5)
    n = 1 << 12
    x = (rng.standard_normal(n) * np.exp2(rng.integers(-40, 40, n))).astype(np.float32)
    x[:16] = np.array([0, 0x80000000, 1, 0x807FFFFF, 0x800000, 0x3F800000, 0x7F7FFFFF, 0x7F800000,
                       0xFF800000, 0x7FC00000, 0x33000000, 0xB3800000, 0x42FF0000, 0xC3200000,
                       0x43000000, 0xC2FC0000], np.uint32).view(np.float32)
    h = np.arange(0, 1 << 16, 16, dtype=np.uint16)
    body = "\n".join(f"  o[i + {j}u * n] = {f}(a);" for j, f in enumerate(mathtab.HALF_FNS))
    for kern, arr, outs, ut in (("f32", x, 6, np.uint32),
                                ("f16", h.view(np.float16), len(mathtab.HALF_FNS), np.uint16)):
        src = VALUES % {"n": len(arr), "half": body}
        out = arr.itemsize * len(arr) * outs
        ll, d, g = _gpu(src, kern, len(arr), [arr.tobytes(), bytes(out)])
        r = run_dispatch(load_kernel(ll, kern), d, tg_sample="all")
        assert r.unsupported is None, r.unsupported
        ri, gi = np.frombuffer(r.buffers_out[1], ut), np.frombuffer(g.buffers_out[1], ut)
        fl = np.float32 if ut is np.uint32 else np.float16
        bad = np.nonzero((ri != gi) & ~(np.isnan(ri.view(fl)) & np.isnan(gi.view(fl))))[0]
        assert len(bad) == 0, (kern, [(k // len(arr), hex(arr.view(ut)[k % len(arr)]), hex(ri[k]),
                                       hex(gi[k])) for k in bad[:5]])


INDEX = r"""
#include <metal_stdlib>
using namespace metal;
kernel void k(device const float* a [[buffer(0)]], device const half* h [[buffer(1)]],
              device float* o [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  o[int(%s)] = 1.0f;
}
"""


@pytest.mark.parametrize("expr,tier", [
    ("fast::sqrt(a[i])", DEFINITE),
    ("fast::exp(a[i] - a[i + 1])", DEFINITE),
    ("exp2(a[i])", DEFINITE),
    ("float(exp(h[i]))", DEFINITE),
    # rewritten by the back end: sqrt(x) * sqrt(x) is x, the constant factor joins log2(e)
    ("fast::sqrt(a[i]) * fast::sqrt(a[i]) * 0.5f", SUSPECT),
    ("fast::exp(a[i] * 0.3f)", SUSPECT),
])
def test_index_from_tabled_value(tabs, expr, tier):
    """An out-of-bounds write at an index computed by a tabled function is DEFINITE where the
    table decides the value, SUSPECT where the back end may rewrite the call."""
    a = np.full(64, 1000.0, np.float32)
    a[1::2] = 993.0
    hb = np.full(64, 7.5, np.float16)
    ll, d, g = _gpu(INDEX % expr, "k", 32, [a.tobytes(), hb.tobytes(), bytes(4 * 16)], tg=32)
    r = run_dispatch(load_kernel(ll, "k"), d, tg_sample="all")
    assert r.unsupported is None, r.unsupported
    tiers = {f.tier for f in r.findings if f.kind == "oob-write"}
    assert tiers == {tier}, (expr, r.findings)
