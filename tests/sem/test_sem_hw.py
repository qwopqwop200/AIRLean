"""Bit-exact checks of interpreter semantics that the Metal spec leaves open, against the GPU.

Each case compiles one MSL kernel to AIR, runs that AIR on the real GPU (airlean.gpu.runner)
and in the interpreter (sem_ref), and requires identical output bytes. The facts behind
them are measured by eval/research/probes (see docs/apple-gpu.md):

* fmin / fmax: NaN loses, fp32 operands compared with denormals flushed, result unflushed,
  ties (+0/-0, denormal vs zero) return the second operand (a constant first operand is moved
  second by the GPU back end, so it wins ties).
* fabs / copysign: sign-bit operations (no flush, NaN payload kept).
* clamp / fmax3 / fmin3: compositions of the fmin/fmax rule; saturate: NaN, <= 0 (incl. -0
  and flushed denormals) -> +0.
* bfloat arithmetic and float->bfloat conversion: through fp32 with denormals flushed.
* clamp(x, -0.0 / 0.0, 1.0) with constant bounds is a saturate; other constant bounds follow
  the fmin/fmax rule. fmedian3 = fmin(fmax(x, y), fmax(fmin(x, y), z)) with inner ties to the
  second and outer ties to the first operand (fp32: fmedian3(NaN, NaN, z) = NaN).
* SIMD-group reductions: simd_sum / simd_product / quad_sum are a butterfly over lane distances
  1, 2, 4, 8, 16; prefix sums are a Sklansky scan (exclusive = inclusive of the lane below,
  inclusive = exclusive + x); simd/quad max/min: NaN loses, fp32 compares flushed, the lowest
  lane wins ties, the operand is returned unflushed.
* NaN (C11): arithmetic and conversions return the canonical NaN (0x7fc00000 / 0x7e00 / 0x7fc0,
  positive, payload dropped); -x, fabs and copysign keep the payload and change only the sign.
"""
from __future__ import annotations

import itertools

import numpy as np
import pytest
from air_ref.parse import load_kernel
from conftest import require_gpu_result
from sem_ref import run_dispatch

from airlean.air.compile import compile_metal
from airlean.dispatch import BufferBinding, Dispatch

pytestmark = [pytest.mark.gpu, pytest.mark.toolchain]

runner = pytest.importorskip("airlean.gpu.runner")

SRC = r"""
#include <metal_stdlib>
using namespace metal;

kernel void minmax_f32(device const float* a [[buffer(0)]], device const float* b [[buffer(1)]],
                       device float* o [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  float x = a[i], y = b[i];
  o[i * 10 + 0] = fmin(x, y);
  o[i * 10 + 1] = fmax(x, y);
  o[i * 10 + 2] = fmax(-0.0f, x);      // constant first operand
  o[i * 10 + 3] = fmin(0.0f, x);
  o[i * 10 + 4] = fmax(x, 0.0f);
  o[i * 10 + 5] = fabs(x);
  o[i * 10 + 6] = copysign(x, y);
  o[i * 10 + 7] = precise::fmax(x, y);
  o[i * 10 + 8] = fast::fmin(x, y);
  o[i * 10 + 9] = -x;
}

kernel void clamp_f32(device const float* a [[buffer(0)]], device const float* b [[buffer(1)]],
                      device float* o [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  float x = a[i], y = b[i];
  o[i * 5 + 0] = clamp(x, -y, y);
  o[i * 5 + 1] = fmax3(x, y, -x);
  o[i * 5 + 2] = fmin3(-x, y, x);
  o[i * 5 + 3] = saturate(x);
  o[i * 5 + 4] = clamp(y, x, 1.0f);    // constant bound: tie rule differs (not modelled)
}

kernel void clamp_f16(device const half* a [[buffer(0)]], device const half* b [[buffer(1)]],
                      device half* o [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  half x = a[i], y = b[i];
  o[i * 3 + 0] = clamp(x, -y, y);
  o[i * 3 + 1] = fmax3(x, y, -x);
  o[i * 3 + 2] = saturate(x);
}

kernel void minmax_f16(device const half* a [[buffer(0)]], device const half* b [[buffer(1)]],
                       device half* o [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  half x = a[i], y = b[i];
  o[i * 4 + 0] = fmin(x, y);
  o[i * 4 + 1] = fmax(x, y);
  o[i * 4 + 2] = fabs(x);
  o[i * 4 + 3] = copysign(x, y);
}

kernel void bf16_ops(device const bfloat* a [[buffer(0)]], device const bfloat* b [[buffer(1)]],
                     device const float* f [[buffer(2)]], device bfloat* o [[buffer(3)]],
                     device float* of [[buffer(4)]], uint i [[thread_position_in_grid]]) {
  bfloat x = a[i], y = b[i];
  o[i * 6 + 0] = x * y;
  o[i * 6 + 1] = x + y;
  o[i * 6 + 2] = x - y;
  o[i * 6 + 3] = x / y;
  o[i * 6 + 4] = bfloat(f[i]);           // float -> bfloat conversion
  o[i * 6 + 5] = bfloat(f[i] * 0.5f);
  of[i] = float(x);                      // bfloat -> float (exact)
}

kernel void nan_f32(device const uint* a [[buffer(0)]], device const uint* b [[buffer(1)]],
                    device uint* o [[buffer(2)]], device ushort* oh [[buffer(3)]],
                    uint i [[thread_position_in_grid]]) {
  float x = as_type<float>(a[i]), y = as_type<float>(b[i]);
  uint k = i * 16;
  o[k + 0] = as_type<uint>(-x);
  o[k + 1] = as_type<uint>(fabs(x));
  o[k + 2] = as_type<uint>(copysign(x, y));
  o[k + 3] = as_type<uint>(x + y);
  o[k + 4] = as_type<uint>(y * x);
  o[k + 5] = as_type<uint>(y - x);
  o[k + 6] = as_type<uint>(fma(x, y, y));
  o[k + 7] = as_type<uint>(x / y);
  o[k + 8] = as_type<uint>(sqrt(x));
  o[k + 9] = as_type<uint>(fmin(x, y));
  o[k + 10] = as_type<uint>(fmax(x, y));
  o[k + 11] = as_type<uint>(float(half(x)));
  o[k + 12] = as_type<uint>(x > y ? x : y);
  o[k + 13] = uint(int(x));
  o[k + 14] = as_type<uint>(-(x + y));
  o[k + 15] = as_type<uint>(floor(x));
  oh[i * 4 + 0] = as_type<ushort>(half(x));
  oh[i * 4 + 1] = as_type<ushort>(bfloat(x));
  oh[i * 4 + 2] = as_type<ushort>(-half(x));
  oh[i * 4 + 3] = as_type<ushort>(half(y) * half(x));
}

template <typename T>
void ties(device const T* a, device const T* b, device T* o, uint i) {
  T x = a[i], y = b[i];
  o[i * 8 + 0] = clamp(x, T(0), T(1));
  o[i * 8 + 1] = clamp(x, T(-0.0), T(1));
  o[i * 8 + 2] = clamp(x, T(-1), T(0));
  o[i * 8 + 3] = clamp(x, T(-1), T(-0.0));
  o[i * 8 + 4] = clamp(x, y, T(1));
  o[i * 8 + 5] = clamp(x, T(-1), y);
  o[i * 8 + 6] = clamp(x, T(-0.0), T(0));
  // not clamp(y, x, 1) here: the back end merges fmax(x, y) and fmax(y, x) of one kernel
  // (commutative CSE), so their tie winner is the first occurrence's (not modelled)
  o[i * 8 + 7] = clamp(x, T(0), y);
}
kernel void ties_f32(device const float* a [[buffer(0)]], device const float* b [[buffer(1)]],
                     device float* o [[buffer(2)]], uint i [[thread_position_in_grid]]) { ties(a, b, o, i); }
kernel void ties_f16(device const half* a [[buffer(0)]], device const half* b [[buffer(1)]],
                     device half* o [[buffer(2)]], uint i [[thread_position_in_grid]]) { ties(a, b, o, i); }

template <typename T>
void med(device const T* a, device T* o, uint i) {
  T x = a[3 * i], y = a[3 * i + 1], z = a[3 * i + 2];
  o[i * 3 + 0] = fmedian3(x, y, z);
  o[i * 3 + 1] = fmedian3(x, T(0), z);
  o[i * 3 + 2] = fmedian3(T(-0.0), y, z);
}
kernel void med_f32(device const float* a [[buffer(0)]], device float* o [[buffer(1)]],
                    uint i [[thread_position_in_grid]]) { med(a, o, i); }
kernel void med_f16(device const half* a [[buffer(0)]], device half* o [[buffer(1)]],
                    uint i [[thread_position_in_grid]]) { med(a, o, i); }

template <typename T>
void red(device const T* a, device T* o, uint i) {
  T x = a[i];
  uint k = i * 13;
  o[k + 0] = simd_sum(x);
  o[k + 1] = simd_product(x);
  o[k + 2] = simd_max(x);
  o[k + 3] = simd_min(x);
  o[k + 4] = quad_sum(x);
  o[k + 5] = quad_max(x);
  o[k + 6] = quad_min(x);
  o[k + 7] = simd_prefix_inclusive_sum(x);
  o[k + 8] = simd_prefix_exclusive_sum(x);
  o[k + 9] = simd_prefix_inclusive_product(x);
  o[k + 10] = simd_prefix_exclusive_product(x);
  o[k + 11] = quad_prefix_inclusive_sum(x);
  o[k + 12] = quad_prefix_exclusive_sum(x);
}
kernel void red_f32(device const float* a [[buffer(0)]], device float* o [[buffer(1)]],
                    uint i [[thread_position_in_grid]]) { red(a, o, i); }
kernel void red_f16(device const half* a [[buffer(0)]], device half* o [[buffer(1)]],
                    uint i [[thread_position_in_grid]]) { red(a, o, i); }

kernel void nan_f16(device const ushort* a [[buffer(0)]], device uint* o [[buffer(1)]],
                    device ushort* oh [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  half h = as_type<half>(a[i]);
  o[i] = as_type<uint>(float(h));        // half -> float of a NaN payload
  oh[i * 4 + 0] = as_type<ushort>(-h);
  oh[i * 4 + 1] = as_type<ushort>(h + 1.0h);
  oh[i * 4 + 2] = as_type<ushort>(abs(h));
  oh[i * 4 + 3] = as_type<ushort>(half(float(h) * 2.0f));
}
"""


@pytest.fixture(scope="module")
def ll():
    return str(compile_metal(text=SRC, std="metal3.2"))


def _buf(i, arr):
    d = np.ascontiguousarray(arr).tobytes()
    return BufferBinding(index=i, length=len(d), data=d, data_valid=True)


def _run_both(ll, kernel, n, arrays):
    d = Dispatch(kernel=kernel, dispatch_kind="threads", grid=(n, 1, 1),
                 threads_per_threadgroup=(min(n, 64), 1, 1),
                 buffers=[_buf(i, a) for i, a in enumerate(arrays)])
    g = runner.run_on_gpu(d, code=ll, isolate=False)
    require_gpu_result(g)
    r = run_dispatch(load_kernel(ll, kernel), d)
    assert r.unsupported is None, r.unsupported
    assert [f for f in r.findings if f.tier != "SUSPECT"] == []
    return r, g


def _bits32(x):
    return np.array(x, np.float32).view(np.uint32)


D1 = float(np.ldexp(3.0, -140))      # fp32 denormals
D2 = float(np.ldexp(1.0, -140))
NAN_P = np.array([0x7FC12345], np.uint32).view(np.float32)[0]      # NaN with payload
NAN_N = np.array([0xFFA0BEEF], np.uint32).view(np.float32)[0]      # negative NaN


def _pairs():
    vals = [-1.0, -D1, -D2, -0.0, 0.0, D2, D1, 1.0, 2.5, float("nan")]
    a, b = zip(*itertools.product(vals, vals))
    a = np.array(a, np.float32)
    b = np.array(b, np.float32)
    a[-1] = NAN_P
    b[-2] = NAN_N
    return a, b


def test_fmin_fmax_fabs_copysign_f32_bit_exact(ll):
    a, b = _pairs()
    n = len(a)
    r, g = _run_both(ll, "minmax_f32", n, [a, b, np.zeros(n * 10, np.float32)])
    x = np.frombuffer(r.buffers_out[2], np.uint32).reshape(n, 10)
    y = np.frombuffer(g.buffers_out[2], np.uint32).reshape(n, 10)
    bad = np.argwhere(x != y)
    assert len(bad) == 0, [(int(i), int(c), hex(int(a.view(np.uint32)[i])), hex(int(b.view(np.uint32)[i])),
                            hex(int(x[i, c])), hex(int(y[i, c]))) for i, c in bad[:10]]


def test_clamp_fmax3_saturate_f32_bit_exact(ll):
    a, b = _pairs()
    n = len(a)
    r, g = _run_both(ll, "clamp_f32", n, [a, b, np.zeros(n * 5, np.float32)])
    x = np.frombuffer(r.buffers_out[2], np.uint32).reshape(n, 5)[:, :4]
    y = np.frombuffer(g.buffers_out[2], np.uint32).reshape(n, 5)[:, :4]
    bad = np.argwhere(x != y)
    assert len(bad) == 0, [(int(i), int(c), hex(int(x[i, c])), hex(int(y[i, c]))) for i, c in bad[:10]]


def test_clamp_saturate_f16_bit_exact(ll):
    vals = [-1.0, -2.0 ** -20, -0.0, 0.0, 2.0 ** -20, 0.5, 1.0, 2.0, float("nan")]
    a, b = zip(*itertools.product(vals, vals))
    a = np.array(a, np.float16)
    b = np.array(b, np.float16)
    n = len(a)
    r, g = _run_both(ll, "clamp_f16", n, [a, b, np.zeros(n * 3, np.float16)])
    assert r.buffers_out[2] == g.buffers_out[2]


def test_fmin_fmax_f16_bit_exact(ll):
    vals = [-1.0, -2.0 ** -20, -0.0, 0.0, 2.0 ** -20, 3 * 2.0 ** -24, 1.0, float("nan")]
    a, b = zip(*itertools.product(vals, vals))
    a = np.array(a, np.float16)
    b = np.array(b, np.float16)
    n = len(a)
    r, g = _run_both(ll, "minmax_f16", n, [a, b, np.zeros(n * 4, np.float16)])
    assert r.buffers_out[2] == g.buffers_out[2]


@pytest.fixture(scope="module")
def bf16(ll):
    """The bfloat case, run once on the GPU and in the interpreter: (r, g, x, y)."""
    rng = np.random.default_rng(3)
    n = 512
    f = np.concatenate([
        np.array([np.ldexp(3.0, -130), -np.ldexp(1.0, -127), np.ldexp(1.0, -126),
                  np.ldexp(1.0, -126) * (1 - 2.0 ** -20), 1e-38, 1.0, -0.0, np.inf], np.float32),
        (rng.standard_normal(n - 8) * np.exp2(rng.integers(-130, -110, n - 8))).astype(np.float32)])

    def to_bf16(x):
        u = np.asarray(x, np.float32).view(np.uint32).astype(np.uint64)
        return ((u + 0x7FFF + ((u >> 16) & 1)) >> 16).astype(np.uint16)
    a = to_bf16((rng.standard_normal(n) * np.exp2(rng.integers(-70, -50, n))).astype(np.float32))
    b = to_bf16((rng.standard_normal(n) * np.exp2(rng.integers(-70, -50, n))).astype(np.float32))
    a[:16] = to_bf16(np.ldexp(np.arange(1, 17, dtype=np.float64), -133).astype(np.float32))  # bf16 denormals
    r, g = _run_both(ll, "bf16_ops", n, [a, b, f, np.zeros(n * 6, np.uint16), np.zeros(n, np.float32)])
    x = np.frombuffer(r.buffers_out[3], np.uint16).reshape(n, 6)
    y = np.frombuffer(g.buffers_out[3], np.uint16).reshape(n, 6)
    return r, g, x, y


def test_bfloat_flushes_denormals_bit_exact(bf16):
    r, g, x, y = bf16
    # rows 0..15 divide a *denormal* bfloat by a tiny normal: covered by the next test
    x, y = x.copy(), y.copy()
    x[:16, 3] = y[:16, 3]
    bad = np.argwhere(x != y)
    assert len(bad) == 0, [(int(i), int(c), hex(int(x[i, c])), hex(int(y[i, c]))) for i, c in bad[:10]]
    # the flush matters for this input set (products of two ~2^-60 values are ~2^-120)
    assert ((y[:, 0] & 0x7FFF) == 0).sum() > 0
    assert r.buffers_out[4] == g.buffers_out[4]        # bfloat -> float keeps denormals


def test_bfloat_flushes_denormal_inputs(bf16):
    # bfloat arithmetic flushes denormal *inputs* too (the GPU computes it in fp32 with FTZ)
    r, g, x, y = bf16
    assert (x[:16, 3] == y[:16, 3]).all()


# --------------------------------------------------------------------------- C11: NaN
NAN_X = [0x7FC12345, 0xFFA0BEEF, 0x7F800001, 0xFF800001, 0x7FC00000, 0xFFC00000,
         0x3F800000, 0x80000000, 0x7F800000]
NAN_Y = [0x3F800000, 0x7FD00000, 0xC0000000, 0xFFC00001]


def test_nan_canonicalisation_f32_bit_exact(ll):
    a, b = (np.array(v, np.uint32) for v in zip(*itertools.product(NAN_X, NAN_Y)))
    n = len(a)
    r, g = _run_both(ll, "nan_f32", n, [a, b, np.zeros(n * 16, np.uint32), np.zeros(n * 4, np.uint16)])
    x = np.frombuffer(r.buffers_out[2], np.uint32).reshape(n, 16)
    y = np.frombuffer(g.buffers_out[2], np.uint32).reshape(n, 16)
    bad = np.argwhere(x != y)
    assert len(bad) == 0, [(int(c), hex(int(a[i])), hex(int(b[i])), hex(int(x[i, c])), hex(int(y[i, c])))
                           for i, c in bad[:10]]
    # every arithmetic result on a NaN input is the canonical positive NaN on the GPU
    nan_in = ((a >> 23) & 0xFF == 0xFF) & ((a & 0x7FFFFF) != 0)
    assert (y[nan_in][:, [3, 4, 5, 6, 7, 8]] == 0x7FC00000).all()
    assert (y[nan_in, 0] == (a[nan_in] ^ 0x80000000)).all()           # -x keeps the payload
    # column 2, -half(x): a half fneg of a NaN is canonical (0x7e00) when it is a stand-alone
    # instruction and a sign flip when the back end folds it into another one (not modelled)
    xh = np.frombuffer(r.buffers_out[3], np.uint16).reshape(n, 4)[:, [0, 1, 3]]
    yh = np.frombuffer(g.buffers_out[3], np.uint16).reshape(n, 4)[:, [0, 1, 3]]
    assert (yh[nan_in][:, [0, 2]] == 0x7E00).all()                 # (half)NaN, NaN * x
    bad = np.argwhere(xh != yh)
    assert len(bad) == 0, [(int(c), hex(int(a[i])), hex(int(b[i])), hex(int(xh[i, c])), hex(int(yh[i, c])))
                           for i, c in bad[:10]]


def test_nan_canonicalisation_f16_bit_exact(ll):
    h = np.array([0x7D23, 0xFE01, 0x7C01, 0xFC01, 0x7E00, 0xFE00, 0x3C00, 0x8000, 0x7C00],
                 np.uint16)
    n = len(h)
    r, g = _run_both(ll, "nan_f16", n, [h, np.zeros(n, np.uint32), np.zeros(n * 4, np.uint16)])
    assert r.buffers_out[1] == g.buffers_out[1], (
        [hex(int(v)) for v in np.frombuffer(r.buffers_out[1], np.uint32)],
        [hex(int(v)) for v in np.frombuffer(g.buffers_out[1], np.uint32)])
    # -h and abs(h) of a half NaN (columns 0 and 2) depend on the back end (see nan_f32)
    x = np.frombuffer(r.buffers_out[2], np.uint16).reshape(n, 4)
    y = np.frombuffer(g.buffers_out[2], np.uint16).reshape(n, 4)
    isnan = ((h & 0x7C00) == 0x7C00) & ((h & 0x3FF) != 0)
    assert (x[:, [1, 3]] == y[:, [1, 3]]).all(), ([hex(int(v)) for v in x.ravel()],
                                                  [hex(int(v)) for v in y.ravel()])
    assert (x[~isnan] == y[~isnan]).all()
    assert (y[isnan][:, [1, 3]] == 0x7E00).all()          # arithmetic: canonical


# --------------------------------------------------------------------------- tie rules
def _vals(dt):
    if dt == np.float32:
        return [-1.0, -D1, -D2, -0.0, 0.0, D2, D1, 1.0, 2.5, float("nan")]
    return [-1.0, -3 * 2.0 ** -24, -2.0 ** -24, -0.0, 0.0, 2.0 ** -24, 3 * 2.0 ** -24, 1.0, 2.5,
            float("nan")]


@pytest.mark.parametrize("dt,tag", [(np.float32, "f32"), (np.float16, "f16")])
def test_clamp_constant_bounds_bit_exact(ll, dt, tag):
    a, b = (np.array(v, dt) for v in zip(*itertools.product(_vals(dt), _vals(dt))))
    n = len(a)
    r, g = _run_both(ll, f"ties_{tag}", n, [a, b, np.zeros(n * 8, dt)])
    it = np.uint32 if dt == np.float32 else np.uint16
    x = np.frombuffer(r.buffers_out[2], it).reshape(n, 8)
    y = np.frombuffer(g.buffers_out[2], it).reshape(n, 8)
    bad = np.argwhere(x != y)
    assert len(bad) == 0, [(int(c), float(a[i]), float(b[i]), hex(int(x[i, c])), hex(int(y[i, c])))
                           for i, c in bad[:10]]


@pytest.mark.parametrize("dt,tag", [(np.float32, "f32"), (np.float16, "f16")])
def test_fmedian3_bit_exact(ll, dt, tag):
    t = np.array(list(itertools.product(_vals(dt), _vals(dt), _vals(dt))), dt)
    n = len(t)
    r, g = _run_both(ll, f"med_{tag}", n, [t.ravel(), np.zeros(n * 3, dt)])
    it = np.uint32 if dt == np.float32 else np.uint16
    x = np.frombuffer(r.buffers_out[1], it).reshape(n, 3)
    y = np.frombuffer(g.buffers_out[1], it).reshape(n, 3)
    # fp32 fmedian3(NaN, NaN, z) depends on the back end (NaN when the median is the only
    # min/max of its operands, z here): not modelled
    both = np.isnan(t[:, 0]) & np.isnan(t[:, 1])
    x, y = x[~both], y[~both]
    bad = np.argwhere(x != y)
    assert len(bad) == 0, [(int(c), [float(v) for v in t[i]], hex(int(x[i, c])), hex(int(y[i, c])))
                           for i, c in bad[:10]]


def _red_inputs(dt, ngroups, rng):
    n = ngroups * 32
    if dt == np.float32:
        x = (rng.standard_normal(n) * np.exp2(rng.integers(-20, 20, n))).astype(dt)
    else:
        x = (rng.standard_normal(n) * np.exp2(rng.integers(-5, 5, n))).astype(dt)
    v = np.array(_vals(dt), dt)
    sel = (np.arange(n) // 32) % 4
    x[sel == 1] = v[rng.integers(0, len(v), int((sel == 1).sum()))]          # ties, NaN
    x[sel == 2] = v[1 + rng.integers(0, 6, int((sel == 2).sum()))]           # +-0, denormals
    x[sel == 3] = (1 + rng.standard_normal(int((sel == 3).sum())) * 0.2).astype(dt)  # products
    return x


@pytest.mark.parametrize("dt,tag", [(np.float32, "f32"), (np.float16, "f16")])
@pytest.mark.parametrize("tpt", [32, 27, 6])
def test_simd_reductions_bit_exact(ll, dt, tag, tpt):
    # tpt < 32: every SIMD-group is partial (inactive lanes)
    rng = np.random.default_rng(11 + tpt)
    ng = 16
    x = _red_inputs(dt, ng, rng)[:ng * tpt]
    n = len(x)
    d = Dispatch(kernel=f"red_{tag}", dispatch_kind="threads", grid=(n, 1, 1),
                 threads_per_threadgroup=(tpt, 1, 1),
                 buffers=[_buf(0, x), _buf(1, np.zeros(n * 13, dt))])
    g = runner.run_on_gpu(d, code=ll, isolate=False)
    require_gpu_result(g)
    r = run_dispatch(load_kernel(ll, f"red_{tag}"), d)
    assert r.unsupported is None, r.unsupported
    it = np.uint32 if dt == np.float32 else np.uint16
    a = np.frombuffer(r.buffers_out[1], it).reshape(n, 13)
    b = np.frombuffer(g.buffers_out[1], it).reshape(n, 13)
    fa, fb = a.view(dt), b.view(dt)
    same = (a == b) | (np.isnan(fa) & np.isnan(fb))
    bad = np.argwhere(~same)
    assert len(bad) == 0, (len(bad), [(int(i), int(c), hex(int(a[i, c])), hex(int(b[i, c])))
                                      for i, c in bad[:10]])
    # NaN results are canonical on both sides
    assert (a == b).all(), [(int(i), int(c)) for i, c in np.argwhere(a != b)[:10]]
