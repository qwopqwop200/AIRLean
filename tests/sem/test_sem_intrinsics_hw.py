"""Intrinsics, interpreter against the GPU, in safe and fast math.

* `nextafter` (fp32, half): bit-exact on every pair of edge values (zeros, denormals, FLT_MIN,
  FLT_MAX, infinities, NaNs with payloads) and on random pairs; never flushed.
* `all` / `any` of bool2 / bool3 / bool4 (`air.all.vNi1`): exact.
* `sincos`: an accuracy model like `sin` / `cos` (APPROX); both results within 4 ulp (or
  2^-22 near a zero).
* `dot` of float2/3/4 and half2/3/4 (`air.dot`): bit-exact, the forward fma chain, on random
  inputs of mixed exponents and on zeros, denormals, infinities and NaNs; fp32 flushes every step.
* floor, ceil, trunc, rint, round, sign, step, fdim, fmod, ldexp, precise rsqrt and sqrt (fp32,
  half) on all pairs of edge values: bit-exact (round and sign give +0 for a zero result, round
  and fp32 ldexp return a NaN as it is, fp32 ldexp flushes, fmod has its own denormal and zero
  rules: tests/sem_ref/intrinsics.py `_fmod`, `_ldexp`).
* fma (fp32 up to the overflow threshold, half) and llvm.fmuladd.bf16 (an fp32 fma rounded to
  bfloat); simdgroup_matrix multiply_accumulate for float, half and bfloat results and half or
  bfloat inputs, with denormals.
* fp32 products, quotients and fmas (also in dot, simd_product and a bfloat fma) are flushed
  on their exact value: one below 2^-126 gives a zero of its sign also where it rounds to 2^-126.
* long / ulong -> half: RNE, except +-inf for a long with 65504 < |x| < 65520.
* fast-math `t = x * y; t + z` is fused (one rounding) by the back end: the interpreter marks
  it APPROX (compile.FnCompiler._contracted).

Facts: docs/apple-gpu.md 4.6, 4.7 and 4.14.
"""
from __future__ import annotations

import itertools
from pathlib import Path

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

kernel void na_f32(device const float* a [[buffer(0)]], device const float* b [[buffer(1)]],
                   device float* o [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  o[i] = nextafter(a[i], b[i]);
}
kernel void na_f16(device const half* a [[buffer(0)]], device const half* b [[buffer(1)]],
                   device half* o [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  o[i] = nextafter(a[i], b[i]);
}
kernel void sc_f32(device const float* a [[buffer(0)]], device float* o [[buffer(1)]],
                   uint i [[thread_position_in_grid]]) {
  float c;
  o[2 * i] = sincos(a[i], c);
  o[2 * i + 1] = c;
}
kernel void allany(device const uchar* a [[buffer(0)]], device uchar* o [[buffer(1)]],
                   uint i [[thread_position_in_grid]]) {
  uchar x = a[i];
  bool4 v = bool4(x & 1, x & 2, x & 4, x & 8);
  o[i * 6 + 0] = all(v.xy); o[i * 6 + 1] = any(v.xy);
  o[i * 6 + 2] = all(v.xyz); o[i * 6 + 3] = any(v.xyz);
  o[i * 6 + 4] = all(v); o[i * 6 + 5] = any(v);
}
#define DOT(T, N) kernel void dot_##T##N(device const T##N* a [[buffer(0)]], \
  device const T##N* b [[buffer(1)]], device T* o [[buffer(2)]], uint i [[thread_position_in_grid]]) \
  { o[i] = dot(a[i], b[i]); }
DOT(float, 2) DOT(float, 3) DOT(float, 4) DOT(half, 2) DOT(half, 3) DOT(half, 4)
#define EX(T, N, PRE) kernel void ex_##N(device const T* a [[buffer(0)]], \
  device const T* b [[buffer(1)]], device const int* n [[buffer(2)]], device T* o [[buffer(3)]], \
  uint i [[thread_position_in_grid]]) { T x = a[i], y = b[i]; uint k = i * 12; \
  o[k] = floor(x); o[k + 1] = ceil(x); o[k + 2] = trunc(x); o[k + 3] = rint(x); \
  o[k + 4] = round(x); o[k + 5] = sign(x); o[k + 6] = step(y, x); o[k + 7] = fdim(x, y); \
  o[k + 8] = PRE::fmod(x, y); o[k + 9] = ldexp(x, n[i]); o[k + 10] = PRE::rsqrt(x); \
  o[k + 11] = PRE::sqrt(x); }
EX(float, f32, precise) EX(half, f16, metal)
#define FMA(T, N, E) kernel void fma_##N(device const T* a [[buffer(0)]], \
  device const T* b [[buffer(1)]], device const T* c [[buffer(2)]], device T* o [[buffer(3)]], \
  uint i [[thread_position_in_grid]]) { o[i] = E; }
FMA(float, f32, fma(a[i], b[i], c[i])) FMA(half, f16, fma(a[i], b[i], c[i]))
FMA(bfloat, bf16, a[i] * b[i] + c[i])
template <typename T, typename TA>
void mac(device const TA* A, device const TA* B, device const T* C, device T* D) {
  simdgroup_matrix<TA, 8, 8> a, b; simdgroup_matrix<T, 8, 8> c, d;
  simdgroup_load(a, A, 8); simdgroup_load(b, B, 8); simdgroup_load(c, C, 8);
  simdgroup_multiply_accumulate(d, a, b, c);
  simdgroup_store(d, D, 8);
}
#define MAC(N, T, TA) kernel void mac_##N(device const TA* A [[buffer(0)]], \
  device const TA* B [[buffer(1)]], device const T* C [[buffer(2)]], device T* D [[buffer(3)]]) \
  { mac<T, TA>(A, B, C, D); }
MAC(f, float, float) MAC(h, half, half) MAC(b, bfloat, bfloat) MAC(fh, float, half)
MAC(fb, float, bfloat)
kernel void tiny_f32(device const float* a [[buffer(0)]], device const float* b [[buffer(1)]],
                     device const float* c [[buffer(2)]], device float* o [[buffer(3)]],
                     uint i [[thread_position_in_grid]], uint l [[thread_index_in_simdgroup]]) {
  float x = a[i], y = b[i], z = c[i];
  o[i * 6 + 0] = x * y;
  o[i * 6 + 1] = precise::divide(x, y);
  o[i * 6 + 2] = fma(x, y, z);
  o[i * 6 + 3] = dot(float2(x, z), float2(y, 1.0f));
  o[i * 6 + 4] = dot(float2(z, x), float2(1.0f, y));
  o[i * 6 + 5] = simd_product(l < 2 ? (l == 0 ? x : y) : 1.0f);
}
kernel void cv_s64(device const long* a [[buffer(0)]], device half* o [[buffer(1)]],
                   uint i [[thread_position_in_grid]]) {
  o[2 * i] = half(a[i]);
  o[2 * i + 1] = half(as_type<ulong>(a[i]));
}
kernel void mul_add(device const float* a [[buffer(0)]], device const float* b [[buffer(1)]],
                    device const float* c [[buffer(2)]], device float* o [[buffer(3)]],
                    uint i [[thread_position_in_grid]]) {
  float t = a[i] * b[i];
  o[i] = t + c[i];
}
"""


@pytest.fixture(scope="module", params=[False, True], ids=["safe", "fast"])
def ll(request):
    return str(compile_metal(text=SRC, std="metal3.2", fast_math=request.param))


def _run_both(ll, kernel, arrays, out_bytes, n=None):
    bufs = [BufferBinding(index=i, length=a.nbytes, data=a.tobytes(), data_valid=True)
            for i, a in enumerate(arrays)]
    bufs.append(BufferBinding(index=len(arrays), length=out_bytes, data=bytes(out_bytes),
                              data_valid=True))
    n = n or len(arrays[0])
    d = Dispatch(kernel=kernel, dispatch_kind="threads", grid=(n, 1, 1),
                 threads_per_threadgroup=(min(n, 64), 1, 1), buffers=bufs)
    g = runner.run_on_gpu(d, code=ll, isolate=False)
    require_gpu_result(g)
    r = run_dispatch(load_kernel(ll, kernel), d, tg_sample="all")
    assert r.unsupported is None, r.unsupported
    assert [f for f in r.findings if f.tier != "SUSPECT"] == []
    return r.buffers_out[len(arrays)], g.buffers_out[len(arrays)]


EDGE = {np.float32: [0, 0x80000000, 1, 0x80000001, 0x7FFFFF, 0x807FFFFF, 0x800000, 0x80800000,
                     0x3F800000, 0xBF800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000,
                     0x7FC00000, 0x7FC12345, 0xFFA0BEEF],
        np.float16: [0, 0x8000, 1, 0x8001, 0x3FF, 0x83FF, 0x400, 0x8400, 0x3C00, 0xBC00, 0x7BFF,
                     0xFBFF, 0x7C00, 0xFC00, 0x7E00, 0x7E01, 0xFE00]}
UINT = {np.float32: np.uint32, np.float16: np.uint16}


def _diff(r, g, ut, *inputs):
    r, g = np.frombuffer(r, ut), np.frombuffer(g, ut)
    bad = np.nonzero(r != g)[0]
    return [(len(bad), *(hex(int(x[k])) for x in inputs), hex(int(r[k])), hex(int(g[k])))
            for k in bad[:3]]


@pytest.mark.parametrize("dt,tag", [(np.float32, "f32"), (np.float16, "f16")])
def test_nextafter_bit_exact(ll, dt, tag):
    ut = UINT[dt]
    e = np.array(EDGE[dt], ut)
    rng = np.random.default_rng(3)
    a = np.concatenate([np.repeat(e, len(e)), rng.integers(0, np.iinfo(ut).max, 2048, ut)])
    b = np.concatenate([np.tile(e, len(e)), rng.integers(0, np.iinfo(ut).max, 2048, ut)])
    r, g = _run_both(ll, f"na_{tag}", [a.view(dt), b.view(dt)], a.nbytes)
    assert _diff(r, g, ut, a, b) == []


def test_bool_vector_all_any_bit_exact(ll):
    a = np.arange(16, dtype=np.uint8)
    r, g = _run_both(ll, "allany", [a], 16 * 6)
    assert r == g
    assert "air.all.v2i1" in Path(ll).read_text()


def test_sincos_within_accuracy_bound(ll):
    rng = np.random.default_rng(5)
    x = np.concatenate([rng.uniform(-100, 100, 4096), [0.0, -0.0, 1e-30, np.pi]]).astype(np.float32)
    r, g = _run_both(ll, "sc_f32", [x], 2 * x.nbytes)
    r, g = np.frombuffer(r, np.float32), np.frombuffer(g, np.float32)
    assert (np.abs(r - g) <= np.maximum(4 * np.spacing(np.abs(g)), 2.0 ** -22)).all()


def _dot_inputs(dt, n, k, rng):
    if dt == np.float32:
        x = rng.standard_normal((n, k)) * np.exp2(rng.integers(-60, 60, (n, k)))
    else:
        x = rng.standard_normal((n, k)) * np.exp2(rng.integers(-8, 8, (n, k)))
    x = x.astype(dt)
    ut = UINT[dt]
    e = np.array(EDGE[dt], ut).view(dt)
    sp = rng.random((n, k)) < 0.15                        # some zeros, denormals, inf, NaN
    x[sp] = e[rng.integers(0, len(e), int(sp.sum()))]
    return x


@pytest.mark.parametrize("dt,tag", [(np.float32, "float"), (np.float16, "half")])
@pytest.mark.parametrize("k", [2, 3, 4])
def test_dot_bit_exact(ll, dt, tag, k):
    rng = np.random.default_rng(7 + k)
    n = 4096
    kk = 4 if k == 3 else k                               # float3 / half3 are padded to 4
    a, b = (np.zeros((n, kk), dt) for _ in range(2))
    a[:, :k], b[:, :k] = _dot_inputs(dt, n, k, rng), _dot_inputs(dt, n, k, rng)
    r, g = _run_both(ll, f"dot_{tag}{k}", [a.reshape(-1), b.reshape(-1)], n * a.itemsize, n)
    ut = UINT[dt]
    rv, gv = np.frombuffer(r, ut), np.frombuffer(g, ut)
    same = (rv == gv) | (np.isnan(rv.view(dt)) & np.isnan(gv.view(dt)))
    bad = np.nonzero(~same)[0]
    assert len(bad) == 0, (len(bad), [(a[i, :k].tolist(), b[i, :k].tolist(), hex(int(rv[i])),
                                       hex(int(gv[i]))) for i in bad[:3]])


EX_EDGE = {np.float32: EDGE[np.float32] + [0x3F000000, 0xBF000000, 0x3EFFFFFF, 0xBE99999A, 0x3FC00000,
                                           0xC0200000, 0x4B000001, 0x4AFFFFFF, 0x00400000, 0x80000003],
           np.float16: EDGE[np.float16] + [0x3800, 0xB800, 0x37FF, 0x3E00, 0xC100, 0x6401, 0x200]}


@pytest.mark.parametrize("dt,tag", [(np.float32, "f32"), (np.float16, "f16")])
def test_rounding_and_exact_math_bit_exact(ll, dt, tag):
    ut = UINT[dt]
    e = np.array(EX_EDGE[dt], ut)
    rng = np.random.default_rng(11)
    x = (rng.standard_normal((2, 1024)) * np.exp2(rng.integers(-12, 12, (2, 1024)))).astype(dt).view(ut)
    a = np.concatenate([np.repeat(e, len(e)), x[0]])
    b = np.concatenate([np.tile(e, len(e)), x[1]])
    n = np.resize(np.array([0, 1, -1, 2, -127, 127, -149, 128, -20, 30, 1 << 30, -24], np.int32), len(a))
    r, g = _run_both(ll, f"ex_{tag}", [a.view(dt), b.view(dt), n], 12 * a.nbytes)
    assert _diff(r, g, ut, np.repeat(a, 12), np.repeat(b, 12), np.repeat(n, 12)) == []


def _bf16(x):
    f = np.asarray(x, np.float32).view(np.uint32)
    return ((f + 0x7FFF + ((f >> 16) & 1)) >> 16).astype(np.uint16)


@pytest.mark.parametrize("tag", ["f32", "f16", "bf16"])
def test_fma_bit_exact(ll, tag):
    rng = np.random.default_rng(13)
    if tag == "bf16":
        if "@llvm.fmuladd.bf16" not in Path(ll).read_text():
            pytest.skip("fast math: fmul + fadd, APPROX (test_fast_mul_add_is_fused)")
        x = _bf16(rng.standard_normal((3, 4096)) * np.exp2(rng.integers(-8, 8, (3, 4096))))
        r, g = _run_both(ll, "fma_bf16", list(x), x[0].nbytes)
        assert _diff(r, g, np.uint16, *x) == []
        return
    dt = np.float32 if tag == "f32" else np.float16
    ut = UINT[dt]
    e = np.array(EDGE[dt], ut)
    tri = np.array(list(itertools.product(e[::2], e[::2], e[::2])), ut).T
    x = (rng.standard_normal((3, 2048)) * np.exp2(rng.integers(-12, 12, (3, 2048)))).astype(dt).view(ut)
    x = np.concatenate([tri, x], axis=1)
    if dt == np.float32:          # a * b is the overflow threshold 2^128 - 2^103: fma gives FLT_MAX
        big = np.array([[18631 * 2.0 ** 60] * 2, [1801 * 2.0 ** 43] * 2, [-1.0, -0.5]], np.float32)
        x = np.concatenate([x, big.view(ut)], axis=1)
    r, g = _run_both(ll, f"fma_{tag}", [c.view(dt) for c in x], x[0].nbytes)
    assert _diff(r, g, ut, *x) == []


def _tiny_inputs(rng, n):
    """fp32 (a, b, c) with a * b near +-2^-126 (within 2^-22 of it, both sides) and c zero,
    +-2^-126 or +-2^-125, so that a * b + c is near +-2^-126 too; the last quarter has products
    near 2^-152 added to c = +-2^-126. Thread pairs share their values (simd_product of lanes 0
    and 1). The first two are the measured a * b = 2^-126 (1 - 2^-24), whose rounding is 2^-126
    and which the GPU flushes, and (1 - 2^-24) / 2^126, the only kind of fp32 quotient that does."""
    h = n // 2
    a = rng.uniform(1, 2, h) * np.exp2(rng.integers(-60, 0, h)) * rng.choice([-1, 1], h)
    t = 2.0 ** -126 * (1 + rng.uniform(-1, 1, h) * 2.0 ** -22) * rng.choice([-1, 1], h)
    b = (t / a).astype(np.float32).view(np.uint32) + rng.integers(-1, 2, h).astype(np.uint32)
    c = rng.choice([0.0, 2.0 ** -126, -2.0 ** -126, 2.0 ** -125, -2.0 ** -125], h)
    q = h * 3 // 4
    a[q:] = rng.uniform(1, 2, h - q) * 2.0 ** -76 * rng.choice([-1, 1], h - q)
    b[q:] = (rng.uniform(1, 2, h - q) * 2.0 ** -76).astype(np.float32).view(np.uint32)
    c[q:] = rng.choice([2.0 ** -126, -2.0 ** -126], h - q)
    x = np.array([a.astype(np.float32).view(np.uint32), b, c.astype(np.float32).view(np.uint32)])
    x[:, :2] = [[0x20000800, 0x3F7FFFFF], [0x1FFFF000, 0x7E800000], [0, 0]]
    return np.repeat(x, 2, axis=1)


def test_tiny_results_flush_on_the_exact_value(ll):
    """fp32 x * y, precise::divide, fma, dot (first product and fma step), simd_product and a
    bfloat a * b + c whose exact value is below 2^-126 give a zero of its sign, also where
    rounding would give 2^-126 (fp.rz32): bit-exact in safe and fast math."""
    from sem_ref import fp
    rng = np.random.default_rng(23)
    x = _tiny_inputs(rng, 4096)
    r, g = _run_both(ll, "tiny_f32", [c.view(np.float32) for c in x], 6 * x[0].nbytes)
    assert _diff(r, g, np.uint32, *(np.repeat(c, 6) for c in x)) == []
    g = np.frombuffer(g, np.uint32).reshape(-1, 6)
    assert g[0, 0] == g[2, 1] == 0           # the two measured cases: +0
    a, b = (c.view(np.float32).astype(np.float64) for c in x[:2])
    window = (np.abs(a * b) < fp.FLT_MIN) & (np.abs(a * b).astype(np.float32) == np.float32(fp.FLT_MIN))
    assert window.sum() > 100                # products the old round-then-flush model kept
    if "@llvm.fmuladd.bf16" in Path(ll).read_text():
        y = (x.view(np.float32).astype(np.float64) * [[2.0 ** 8], [2.0 ** -8], [1.0]])
        y = (y.astype(np.float32).view(np.uint32) >> 16).astype(np.uint16)
        r, g = _run_both(ll, "fma_bf16", list(y), y[0].nbytes)
        assert _diff(r, g, np.uint16, *y) == []


def test_dot_flushes_every_step(ll):
    a = np.array([[2.0 ** -70, 2.0 ** -63], [2.0 ** -70, 2.0 ** -63]], np.float32)
    b = np.array([[2.0 ** -60, 2.0 ** -63], [-2.0 ** -60, 2.0 ** -63]], np.float32)
    r, g = _run_both(ll, "dot_float2", [a.reshape(-1), b.reshape(-1)], 8, 2)
    assert r == g == np.full(2, 2.0 ** -126, np.float32).tobytes()


@pytest.mark.parametrize("tag", ["f", "h", "b", "fh", "fb"])
def test_simdgroup_matrix_mac_bit_exact(ll, tag):
    """fp32 and bfloat results accumulate in fp32 with denormals flushed, half rounds every
    step; trial 0 of bfloat sums to 1 + 2^-8 + 2^-20, which only an fp32 accumulator rounds
    down to 1. A third of the trials spread the exponents wide, where the order of the chain
    shows (a reverse chain differs in most elements); trial 2 sums tiny products into
    +-2^-126, where a step whose exact value is below 2^-126 gives zero even if it rounds to
    2^-126 (docs/apple-gpu.md 4.17)."""
    rng = np.random.default_rng(17)
    ta, tc = {"f": ("f", "f"), "h": ("h", "h"), "b": ("b", "b"), "fh": ("h", "f"), "fb": ("b", "f")}[tag]
    for trial in range(48):
        def mk(t, which):
            spread = (-12, 12) if trial % 3 == 2 and t != "h" else (-4, 4)
            x = rng.standard_normal(64) * np.exp2(rng.integers(*spread, 64))
            if trial % 3 == 1:
                x *= {"f": 2.0 ** -125, "h": 2.0 ** -14, "b": 2.0 ** -125}[t]     # denormals
            if trial == 0 and t == "b":
                x = np.zeros(64)
                x[[0, 1, 2, 8, 9, 10] if which == 0 else [0, 8, 16] if which == 1 else []] = \
                    [1.0, 2.0 ** -8, 2.0 ** -20, 2.0 ** -20, 2.0 ** -8, 1.0] if which == 0 else 1.0
            if trial == 2 and t != "h":
                x = (rng.choice([-1.0, 1.0], 64) * 2.0 ** -126 if which == 2 else
                     rng.standard_normal(64) * 2.0 ** -76)
            return _bf16(x) if t == "b" else x.astype(np.float32 if t == "f" else np.float16)
        A, B, C = mk(ta, 0), mk(ta, 1), mk(tc, 2)
        r, g = _run_both(ll, f"mac_{tag}", [A, B, C], C.nbytes, 32)
        ut = np.uint32 if tc == "f" else np.uint16
        assert r == g, (trial, _diff(r, g, ut, C.view(ut)))


def test_i64_to_half_bit_exact(ll):
    """long / ulong -> half: RNE, except that a long with 65504 < |x| < 65520 gives +-inf
    (docs/apple-gpu.md 4.7)."""
    x = np.arange(65480, 65560, dtype=np.int64)
    rng = np.random.default_rng(3)
    a = np.concatenate([x, -x, rng.integers(-2**63, 2**63 - 1, 96, dtype=np.int64)])
    r, g = _run_both(ll, "cv_s64", [a], 4 * len(a))
    assert _diff(r, g, np.uint16, np.repeat(a, 2)) == []


def test_fast_mul_add_is_fused(ll):
    """Fact behind compile.FnCompiler._contracted: with fast math, `t = x * y; t + z` is one
    fma on the GPU, not the unfused sum of the AIR (`fmul fast`, `fadd fast`)."""
    if "fmul fast" not in Path(ll).read_text():
        pytest.skip("safe math: no fast-math flags")
    from sem_ref import fp
    rng = np.random.default_rng(19)
    x = (rng.standard_normal((3, 1024)) * np.exp2(rng.integers(-6, 6, (3, 1024)))).astype(np.float32)
    _, g = _run_both(ll, "mul_add", list(x), x[0].nbytes)
    fused = np.array([fp.fma_round(*map(float, v), fp.r32) for v in x.T], np.float32)
    assert (np.frombuffer(g, np.float32) == fused).all()
