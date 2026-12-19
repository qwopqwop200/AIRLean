"""Q4 floating point on the GPU: rounding of + - * / sqrt (fp32/fp16/bf16), FMA contraction,
denormal flushing per type / op / math mode, NaN propagation, math-function accuracy in ULP
(precise:: and fast::), float->int and float->half/bfloat conversions.

References are computed on the CPU in binary64 and rounded once (correct rounding), with and
without flush-to-zero, so each GPU result is classified as matching one of them."""
from __future__ import annotations

import numpy as np

from eval.research.harness import gpu

HDR = "#include <metal_stdlib>\nusing namespace metal;\n"
rng = np.random.default_rng(1234)

# ----------------------------------------------------------------------------- helpers
F32_MIN = np.float32(1.1754943508222875e-38)


def ftz32(x):
    x = np.asarray(x, np.float32)
    return np.where((np.abs(x) < F32_MIN) & (x != 0), np.copysign(np.float32(0), x), x).astype(np.float32)


def bf16_from_f32(x):
    """RNE float32 -> bfloat16 (returned as float32 values). NaN kept as quiet NaN."""
    b = np.asarray(x, np.float32).view(np.uint32).astype(np.uint64)
    r = ((b + 0x7FFF + ((b >> 16) & 1)) & 0xFFFF0000).astype(np.uint32)
    out = r.view(np.float32)
    return np.where(np.isnan(x), np.float32(np.nan), out).astype(np.float32)


def bf16_trunc(x):
    b = np.asarray(x, np.float32).view(np.uint32) & np.uint32(0xFFFF0000)
    return b.view(np.float32)


def rand_f32(n, lo_exp=-30, hi_exp=30):
    m = rng.uniform(1, 2, n)
    e = rng.integers(lo_exp, hi_exp, n)
    s = rng.choice([-1.0, 1.0], n)
    return (s * np.ldexp(m, e)).astype(np.float32)


def ulp_diff(a, b):
    """Distance in units in the last place between float arrays a and b (same dtype)."""
    it = {2: np.int16, 4: np.int32}[a.dtype.itemsize]
    bits = 8 * a.dtype.itemsize
    ai = a.view(it).astype(np.int64)
    bi = b.view(it).astype(np.int64)
    ai = np.where(ai < 0, -(ai & ((1 << (bits - 1)) - 1)), ai)
    bi = np.where(bi < 0, -(bi & ((1 << (bits - 1)) - 1)), bi)
    d = np.abs(ai - bi)
    d = np.where(np.isnan(a) & np.isnan(b), 0, d)
    return d


def ulp_err(gpu_vals, ref64, dtype=np.float32):
    """Error of gpu_vals against an (accurate) binary64 reference, in ulps of the format."""
    ref64 = np.asarray(ref64, np.float64)
    g = np.asarray(gpu_vals, dtype).astype(np.float64)
    r_rounded = ref64.astype(dtype)
    with np.errstate(all="ignore"):
        ulp = np.spacing(np.abs(r_rounded).astype(dtype)).astype(np.float64)
        err = np.abs(g - ref64) / ulp
    both_nan = np.isnan(g) & np.isnan(ref64)
    same_inf = np.isinf(g) & np.isinf(ref64) & (np.sign(g) == np.sign(ref64))
    err = np.where(both_nan | same_inf, 0.0, err)
    err = np.where(np.isnan(err), np.inf, err)
    return err


# ----------------------------------------------------------------------------- arithmetic
ARITH = HDR + r"""
inline float sq(float x) { return sqrt(abs(x)); }
inline half sq(half x) { return sqrt(abs(x)); }
inline bfloat sq(bfloat x) { return bfloat(sqrt(abs(float(x)))); }   // no bfloat sqrt in MSL
template <typename T>
void ops(device const T* a, device const T* b, device T* o, uint i, uint n) {
  T x = a[i], y = b[i];
  o[0 * n + i] = x + y;
  o[1 * n + i] = x - y;
  o[2 * n + i] = x * y;
  o[3 * n + i] = x / y;
  o[4 * n + i] = sq(x);
  o[5 * n + i] = T(1) / y;
}
kernel void ar_f32(device const float* a [[buffer(0)]], device const float* b [[buffer(1)]],
                   device float* o [[buffer(2)]], constant uint& n [[buffer(3)]], uint i [[thread_position_in_grid]]) { ops(a, b, o, i, n); }
kernel void ar_f16(device const half* a [[buffer(0)]], device const half* b [[buffer(1)]],
                   device half* o [[buffer(2)]], constant uint& n [[buffer(3)]], uint i [[thread_position_in_grid]]) { ops(a, b, o, i, n); }
kernel void ar_bf16(device const bfloat* a [[buffer(0)]], device const bfloat* b [[buffer(1)]],
                   device bfloat* o [[buffer(2)]], constant uint& n [[buffer(3)]], uint i [[thread_position_in_grid]]) { ops(a, b, o, i, n); }
"""
OPS = ["add", "sub", "mul", "div", "sqrt", "recip"]


def _ref_ops(x64, y64):
    with np.errstate(all="ignore"):
        return [x64 + y64, x64 - y64, x64 * y64, x64 / y64, np.sqrt(np.abs(x64)), 1.0 / y64]


def arithmetic(n=1 << 20):
    g = gpu()
    out = {}
    nn = np.array([n], np.uint32)
    # fp32: mixture of random normals and some denormal / huge values
    a = rand_f32(n, -60, 60)
    b = rand_f32(n, -60, 60)
    a[:2048] = (rng.uniform(-1, 1, 2048) * 2.0 ** -127).astype(np.float32)   # denormals
    b[2048:4096] = (rng.uniform(-1, 1, 2048) * 2.0 ** -127).astype(np.float32)
    for fast in (False, True):
        r = g.run(ARITH, "ar_f32", (n,), (256,), [a, b, np.zeros(6 * n, np.float32), nn], fast=fast)
        o = r.bufs[2].reshape(6, n)
        refs = _ref_ops(a.astype(np.float64), b.astype(np.float64))
        refs_ftz = _ref_ops(ftz32(a).astype(np.float64), ftz32(b).astype(np.float64))
        res = {}
        for k, name in enumerate(OPS):
            cr = refs[k].astype(np.float32)
            cr_ftz = ftz32(refs_ftz[k].astype(np.float32))
            gg = o[k]
            normal = slice(4096, n)
            res[name] = {
                "bit_exact_vs_correctly_rounded_ftz": float((ulp_diff(gg, cr_ftz) == 0).mean()),
                "bit_exact_vs_correctly_rounded_no_ftz": float((ulp_diff(gg, cr) == 0).mean()),
                "normal_inputs_max_ulp_vs_cr": int(ulp_diff(gg[normal], cr[normal]).max()),
                "normal_inputs_mismatch_fraction": float((ulp_diff(gg[normal], cr[normal]) != 0).mean()),
            }
        out[f"f32_{'fast' if fast else 'safe'}"] = res
    # fp16
    ah = (rng.standard_normal(n) * 8).astype(np.float16)
    bh = (rng.standard_normal(n) * 8).astype(np.float16)
    ah[:1024] = (rng.uniform(-1, 1, 1024) * 2.0 ** -14).astype(np.float16)    # half denormals
    for fast in (False, True):
        r = g.run(ARITH, "ar_f16", (n,), (256,), [ah, bh, np.zeros(6 * n, np.float16), nn], fast=fast)
        o = r.bufs[2].reshape(6, n)
        refs = _ref_ops(ah.astype(np.float64), bh.astype(np.float64))
        res = {}
        for k, name in enumerate(OPS):
            cr = refs[k].astype(np.float16)
            d = ulp_diff(o[k], cr)
            res[name] = {"bit_exact_vs_correctly_rounded": float((d == 0).mean()), "max_ulp": int(d.max()),
                         "denormal_inputs_exact": float((d[:1024] == 0).mean())}
        out[f"f16_{'fast' if fast else 'safe'}"] = res
    # bf16 (stored as uint16)
    ab32 = bf16_from_f32(rand_f32(n, -20, 20))
    bb32 = bf16_from_f32(rand_f32(n, -20, 20))
    ab32[:1024] = bf16_from_f32((rng.uniform(-1, 1, 1024) * 2.0 ** -127).astype(np.float32))
    ab = (ab32.view(np.uint32) >> 16).astype(np.uint16)
    bb = (bb32.view(np.uint32) >> 16).astype(np.uint16)
    for fast in (False, True):
        r = g.run(ARITH, "ar_bf16", (n,), (256,), [ab, bb, np.zeros(6 * n, np.uint16), nn], fast=fast)
        o = (r.bufs[2].astype(np.uint32) << 16).view(np.float32).reshape(6, n)
        refs = _ref_ops(ab32.astype(np.float64), bb32.astype(np.float64))
        refs_ftz = _ref_ops(ftz32(ab32).astype(np.float64), ftz32(bb32).astype(np.float64))
        res = {}
        for k, name in enumerate(OPS):
            cr = bf16_from_f32(refs[k].astype(np.float32))
            cr_ftz = bf16_from_f32(ftz32(refs_ftz[k].astype(np.float32)))
            # alternative: computed in fp32 (correctly rounded, flushed), then RNE to bf16
            d = ulp_diff(o[k], cr)
            res[name] = {"bit_exact_vs_correctly_rounded": float((d == 0).mean()),
                         "bit_exact_vs_cr_ftz": float((ulp_diff(o[k], cr_ftz) == 0).mean()),
                         "max_ulp": int(d[1024:].max()),
                         "denormal_inputs_exact_vs_cr": float((d[:1024] == 0).mean()),
                         "denormal_inputs_exact_vs_cr_ftz": float((ulp_diff(o[k][:1024], cr_ftz[:1024]) == 0).mean())}
        out[f"bf16_{'fast' if fast else 'safe'}"] = res
    return out


# ----------------------------------------------------------------------------- contraction
CONTRACT = HDR + r"""
kernel void mad_plain(device const float* a [[buffer(0)]], device const float* b [[buffer(1)]],
                      device const float* c [[buffer(2)]], device float* o [[buffer(3)]], uint i [[thread_position_in_grid]]) {
  o[i] = a[i] * b[i] + c[i];
}
kernel void mad_nocontract(device const float* a [[buffer(0)]], device const float* b [[buffer(1)]],
                      device const float* c [[buffer(2)]], device float* o [[buffer(3)]], uint i [[thread_position_in_grid]]) {
#pragma clang fp contract(off)
  o[i] = a[i] * b[i] + c[i];
}
kernel void mad_fma(device const float* a [[buffer(0)]], device const float* b [[buffer(1)]],
                      device const float* c [[buffer(2)]], device float* o [[buffer(3)]], uint i [[thread_position_in_grid]]) {
  o[i] = fma(a[i], b[i], c[i]);
}
kernel void mad_half(device const half* a [[buffer(0)]], device const half* b [[buffer(1)]],
                      device const half* c [[buffer(2)]], device half* o [[buffer(3)]], uint i [[thread_position_in_grid]]) {
  o[i] = a[i] * b[i] + c[i];
}
kernel void mad_half_nocontract(device const half* a [[buffer(0)]], device const half* b [[buffer(1)]],
                      device const half* c [[buffer(2)]], device half* o [[buffer(3)]], uint i [[thread_position_in_grid]]) {
#pragma clang fp contract(off)
  o[i] = a[i] * b[i] + c[i];
}
"""


def _fma64(a, b, c):
    """Correctly rounded fp32 fma via exact binary64 product (24+24 bits) and TwoSum."""
    from sem_ref import fp as mfp
    return np.array([mfp.fma_round(float(x), float(y), float(z), mfp.r32)
                     for x, y, z in zip(a, b, c)], np.float32)


def contraction(n=1 << 16):
    g = gpu()
    a = rand_f32(n, -4, 4)
    b = rand_f32(n, -4, 4)
    c = (-(a.astype(np.float64) * b.astype(np.float64)) * (1 + rng.uniform(-1e-6, 1e-6, n))).astype(np.float32)
    fused = _fma64(a, b, c)
    unfused = (a * b).astype(np.float32) + c
    out = {}
    for fast in (False, True):
        for k in ("mad_plain", "mad_nocontract", "mad_fma"):
            r = g.run(CONTRACT, k, (n,), (256,), [a, b, c, np.zeros(n, np.float32)], fast=fast)
            o = r.bufs[3]
            out[f"{k}_{'fast' if fast else 'safe'}"] = {
                "eq_fused": float((ulp_diff(o, fused) == 0).mean()),
                "eq_unfused": float((ulp_diff(o, unfused) == 0).mean())}
    ah, bh = (rng.standard_normal(n) * 4).astype(np.float16), (rng.standard_normal(n) * 4).astype(np.float16)
    ch = (-(ah.astype(np.float64) * bh.astype(np.float64)) * (1 + rng.uniform(-1e-2, 1e-2, n))).astype(np.float16)
    fused_h = (ah.astype(np.float64) * bh.astype(np.float64) + ch.astype(np.float64)).astype(np.float16)
    unfused_h = ((ah.astype(np.float64) * bh.astype(np.float64)).astype(np.float16).astype(np.float64)
                 + ch.astype(np.float64)).astype(np.float16)
    for fast in (False, True):
        for k in ("mad_half", "mad_half_nocontract"):
            r = g.run(CONTRACT, k, (n,), (256,), [ah, bh, ch, np.zeros(n, np.float16)], fast=fast)
            o = r.bufs[3]
            out[f"{k}_{'fast' if fast else 'safe'}"] = {
                "eq_fused": float((ulp_diff(o, fused_h) == 0).mean()),
                "eq_unfused": float((ulp_diff(o, unfused_h) == 0).mean())}
    return out


# ----------------------------------------------------------------------------- denormals
DENORM = HDR + r"""
kernel void dn_f32(device const float* in [[buffer(0)]], device float* o [[buffer(1)]], uint i [[thread_position_in_grid]]) {
  float x = in[0];      // a fp32 denormal
  float one = in[1];    // 1.0
  float big = in[2];    // 2^-100
  float sm = in[3];     // 2^-30
  float zero = in[4];
  float r[24];
  r[0] = x + zero; r[1] = x * one; r[2] = fma(x, one, zero); r[3] = x / one; r[4] = sqrt(x);
  r[5] = fmin(x, one); r[6] = fmax(x, -one); r[7] = abs(x); r[8] = -x;
  r[9] = (x == zero) ? 1.0f : 2.0f;
  r[10] = big * sm;                 // 2^-130: denormal result
  r[11] = big / (one / sm);         // 2^-130 via division
  r[12] = (float)(half)x;           // conversion of a fp32 denormal to half and back
  r[13] = as_type<float>(as_type<uint>(x));   // bit copy
  r[14] = (x != zero) ? x : 5.0f;   // select keeps the denormal?
  r[15] = float(int(x * 0x1p126f * 0x1p23f)); // product with 2^149: x flushed before multiply?
  r[16] = clamp(x, -one, one);
  r[17] = x * 0x1p126f;             // if x flushed -> 0, else x*2^126 (normal)
  r[18] = metal::precise::sqrt(x);
  r[19] = rint(x * 0x1p126f * 0x1p23f);
  r[20] = metal::fast::fmin(x, one);
  r[21] = (x > zero) ? 1.0f : 2.0f;
  r[22] = saturate(x);
  r[23] = copysign(x, one);
  o[i * 24 + 0] = 0;
  for (int k = 0; k < 24; ++k) o[i * 24 + k] = r[k];
}
kernel void dn_f16(device const half* in [[buffer(0)]], device half* o [[buffer(1)]],
                   device float* of [[buffer(2)]], device const float* inf [[buffer(3)]], uint i [[thread_position_in_grid]]) {
  half x = in[0];     // half denormal
  half one = in[1];
  half a = in[2];     // 2^-8
  half b = in[3];     // 2^-10  (a*b = 2^-18: half denormal)
  half zero = in[4];
  o[0] = x + zero; o[1] = x * one; o[2] = fma(x, one, zero); o[3] = a * b; o[4] = x / one;
  o[5] = fmin(x, one); o[6] = (half)inf[0];     // fp32 2^-20 -> half denormal
  o[7] = sqrt(x);
  of[0] = (float)x;                               // half denormal -> fp32 (normal)
  of[1] = (float)x * 1.0f;
}
kernel void dn_bf16(device const bfloat* in [[buffer(0)]], device bfloat* o [[buffer(1)]],
                    device float* of [[buffer(2)]], device const float* inf [[buffer(3)]], uint i [[thread_position_in_grid]]) {
  bfloat x = in[0];   // bf16 denormal
  bfloat one = in[1];
  bfloat a = in[2];   // 2^-100
  bfloat b = in[3];   // 2^-30
  bfloat zero = in[4];
  o[0] = x + zero; o[1] = x * one; o[2] = a * b; o[3] = x / one; o[4] = (bfloat)inf[0];  // f32 denormal -> bf16
  o[5] = bfloat(fma(float(x), float(one), float(zero)));
  of[0] = (float)x;
}
"""
DN32 = ["x+0", "x*1", "fma(x,1,0)", "x/1", "sqrt(x)", "fmin(x,1)", "fmax(x,-1)", "abs(x)", "-x",
        "x==0 ? 1 : 2", "2^-100*2^-30", "2^-100/(1/2^-30)", "(float)(half)x", "as_type bitcopy",
        "select(x!=0, x)", "int(x*2^149)", "clamp(x,-1,1)", "x*2^126", "precise::sqrt(x)",
        "rint(x*2^149)", "fast::fmin(x,1)", "x>0 ? 1 : 2", "saturate(x)", "copysign(x,1)"]


def denormals():
    g = gpu()
    x = np.float32(np.ldexp(3.0, -140))   # 3*2^-140, denormal
    inp = np.array([x, 1.0, 2.0 ** -100, 2.0 ** -30, 0.0], np.float32)
    out = {"x_f32": float(x)}
    for fast in (False, True):
        r = g.run(DENORM, "dn_f32", (1,), (1,), [inp, np.zeros(24, np.float32)], fast=fast)
        o = r.bufs[1]
        out[f"f32_{'fast' if fast else 'safe'}"] = {k: f"{float(v):.6g}" for k, v in zip(DN32, o)}
    xh = np.float16(np.ldexp(3.0, -20))   # half denormal
    inh = np.array([xh, 1, 2.0 ** -8, 2.0 ** -10, 0], np.float16)
    for fast in (False, True):
        r = g.run(DENORM, "dn_f16", (1,), (1,), [inh, np.zeros(8, np.float16), np.zeros(2, np.float32),
                                                np.array([2.0 ** -20], np.float32)], fast=fast)
        names = ["x+0", "x*1", "fma(x,1,0)", "2^-8*2^-10", "x/1", "fmin(x,1)", "(half)(float)2^-20", "sqrt(x)"]
        d = {k: f"{float(v):.6g}" for k, v in zip(names, r.bufs[1])}
        d["(float)x"] = f"{float(r.bufs[2][0]):.6g}"
        d["(float)x*1.0f"] = f"{float(r.bufs[2][1]):.6g}"
        out[f"f16_{'fast' if fast else 'safe'}"] = d
    out["x_f16"] = float(xh)
    xb = bf16_from_f32(np.array([np.ldexp(3.0, -130)], np.float32))[0]
    inb32 = np.array([xb, 1, 2.0 ** -100, 2.0 ** -30, 0], np.float32)
    inb = (inb32.view(np.uint32) >> 16).astype(np.uint16)
    for fast in (False, True):
        r = g.run(DENORM, "dn_bf16", (1,), (1,), [inb, np.zeros(6, np.uint16), np.zeros(1, np.float32),
                                                  np.array([2.0 ** -130], np.float32)], fast=fast)
        vals = (r.bufs[1].astype(np.uint32) << 16).view(np.float32)
        names = ["x+0", "x*1", "2^-100*2^-30", "x/1", "(bfloat)(float)2^-130", "fma(x,1,0)"]
        d = {k: f"{float(v):.6g}" for k, v in zip(names, vals)}
        d["(float)x"] = f"{float(r.bufs[2][0]):.6g}"
        out[f"bf16_{'fast' if fast else 'safe'}"] = d
    out["x_bf16"] = float(xb)
    return out


# ----------------------------------------------------------------------------- NaN
NANK = HDR + r"""
kernel void nan_f32(device const uint* in [[buffer(0)]], device uint* o [[buffer(1)]], device ushort* oh [[buffer(2)]]) {
  float p = as_type<float>(in[0]);    // NaN with payload
  float q = as_type<float>(in[1]);    // negative NaN with another payload
  float one = as_type<float>(in[2]);
  float zero = as_type<float>(in[3]);
  float inf = as_type<float>(in[4]);
  o[0] = as_type<uint>(p + one);
  o[1] = as_type<uint>(one + p);
  o[2] = as_type<uint>(p * one);
  o[3] = as_type<uint>(p + q);
  o[4] = as_type<uint>(q + p);
  o[5] = as_type<uint>(-p);
  o[6] = as_type<uint>(abs(q));
  o[7] = as_type<uint>(zero / zero);
  o[8] = as_type<uint>(inf - inf);
  o[9] = as_type<uint>(sqrt(-one));
  o[10] = as_type<uint>(fmin(p, one));
  o[11] = as_type<uint>(fmax(p, one));
  o[12] = as_type<uint>(fma(p, one, zero));
  o[13] = as_type<uint>(zero * inf);
  o[14] = as_type<uint>(p / one);
  o[15] = as_type<uint>(log(-one));
  o[16] = as_type<uint>(min(p, one));
  o[17] = as_type<uint>(max(p, one));
  o[18] = as_type<uint>((float)(half)p);
  o[19] = (uint)(int)p;
  o[20] = (uint)p;
  o[21] = as_type<uint>(exp(p));
  o[22] = as_type<uint>(sqrt(q));
  o[23] = as_type<uint>(copysign(p, -one));
  oh[0] = as_type<ushort>((half)p);
  oh[1] = as_type<ushort>((half)q);
  oh[2] = as_type<ushort>((bfloat)p);
  oh[3] = as_type<ushort>((half)(zero/zero));
}
"""
NAN_NAMES = ["p+1", "1+p", "p*1", "p+q", "q+p", "-p", "abs(q)", "0/0", "inf-inf", "sqrt(-1)",
             "fmin(p,1)", "fmax(p,1)", "fma(p,1,0)", "0*inf", "p/1", "log(-1)", "min(p,1)",
             "max(p,1)", "(float)(half)p", "(int)p", "(uint)p", "exp(p)", "sqrt(q)",
             "copysign(p,-1)"]


def nans():
    g = gpu()
    inp = np.array([0x7FC12345, 0xFFA0BEEF, np.float32(1).view(np.uint32), 0,
                    np.float32(np.inf).view(np.uint32)], np.uint32)
    out = {"p": "0x7fc12345", "q": "0xffa0beef (negative, quiet)"}
    for fast in (False, True):
        r = g.run(NANK, "nan_f32", (1,), (1,), [inp, np.zeros(24, np.uint32), np.zeros(4, np.uint16)], fast=fast)
        d = {k: hex(int(v)) for k, v in zip(NAN_NAMES, r.bufs[1])}
        for k, v in zip(["(half)p", "(half)q", "(bfloat)p", "(half)(0/0)"], r.bufs[2]):
            d[k] = hex(int(v))
        out["fast" if fast else "safe"] = d
    return out


# ----------------------------------------------------------------------------- math ULP
MATHK = HDR + r"""
#define F1(name, NS) kernel void m_##NS##_##name(device const float* x [[buffer(0)]], device float* o [[buffer(1)]], uint i [[thread_position_in_grid]]) { o[i] = metal::NS::name(x[i]); }
#define BOTH(name) F1(name, precise) F1(name, fast)
BOTH(exp) BOTH(exp2) BOTH(exp10) BOTH(log) BOTH(log2) BOTH(log10) BOTH(sin) BOTH(cos) BOTH(tan)
BOTH(tanh) BOTH(sinh) BOTH(cosh) BOTH(rsqrt) BOTH(sqrt) BOTH(atan) BOTH(asin) BOTH(acos)
BOTH(sinpi) BOTH(cospi) BOTH(asinh) BOTH(acosh) BOTH(atanh)
kernel void m_precise_pow(device const float* x [[buffer(0)]], device float* o [[buffer(1)]], device const float* y [[buffer(2)]], uint i [[thread_position_in_grid]]) { o[i] = metal::precise::pow(x[i], y[i]); }
kernel void m_fast_pow(device const float* x [[buffer(0)]], device float* o [[buffer(1)]], device const float* y [[buffer(2)]], uint i [[thread_position_in_grid]]) { o[i] = metal::fast::pow(x[i], y[i]); }
kernel void m_plain_div(device const float* x [[buffer(0)]], device float* o [[buffer(1)]], device const float* y [[buffer(2)]], uint i [[thread_position_in_grid]]) { o[i] = x[i] / y[i]; }
#define H1(name) kernel void h_##name(device const half* x [[buffer(0)]], device half* o [[buffer(1)]], uint i [[thread_position_in_grid]]) { o[i] = name(x[i]); }
H1(exp) H1(log) H1(sin) H1(cos) H1(tanh) H1(rsqrt) H1(exp2) H1(log2)
"""

DOMAINS = {
    "exp": (-87, 88), "exp2": (-126, 127), "exp10": (-37, 38), "log": "pos", "log2": "pos",
    "log10": "pos", "sin": (-100, 100), "cos": (-100, 100), "tan": (-100, 100), "tanh": (-10, 10),
    "sinh": (-88, 88), "cosh": (-88, 88), "rsqrt": "pos", "sqrt": "pos", "atan": (-100, 100),
    "asin": (-1, 1), "acos": (-1, 1), "sinpi": (-50, 50), "cospi": (-50, 50), "asinh": (-1e4, 1e4),
    "acosh": (1, 1e4), "atanh": (-1, 1)}
SPEC_PRECISE = {"exp": 4, "exp2": 4, "exp10": 4, "log": 4, "log2": 4, "log10": 4, "sin": 4,
                "cos": 4, "tan": 6, "tanh": 5, "sinh": 4, "cosh": 4, "rsqrt": 0.5, "sqrt": 0.5,
                "atan": 5, "asin": 4, "acos": 4, "sinpi": 4, "cospi": 4, "asinh": 4, "acosh": 4,
                "atanh": 5, "pow": 16}
REF = {"exp": np.exp, "exp2": np.exp2, "exp10": lambda x: np.power(10.0, x), "log": np.log,
       "log2": np.log2, "log10": np.log10, "sin": np.sin, "cos": np.cos, "tan": np.tan,
       "tanh": np.tanh, "sinh": np.sinh, "cosh": np.cosh, "rsqrt": lambda x: 1 / np.sqrt(x),
       "sqrt": np.sqrt, "atan": np.arctan, "asin": np.arcsin, "acos": np.arccos,
       "sinpi": lambda x: np.sin(np.pi * x), "cospi": lambda x: np.cos(np.pi * x),
       "asinh": np.arcsinh, "acosh": np.arccosh, "atanh": np.arctanh}


def _inputs(dom, n):
    if dom == "pos":
        return np.concatenate([rand_f32(n // 2, -126, 127).__abs__(),
                               rng.uniform(0.25, 4, n - n // 2).astype(np.float32)])
    lo, hi = dom
    return rng.uniform(lo, hi, n).astype(np.float32)


def math_ulp(n=1 << 20):
    g = gpu()
    out = {}
    for name, dom in DOMAINS.items():
        x = _inputs(dom, n)
        if name in ("sinpi", "cospi"):
            ref = REF[name](x.astype(np.float64) % 2.0)
        else:
            with np.errstate(all="ignore"):
                ref = REF[name](x.astype(np.float64))
        ent = {"spec_precise_ulp": SPEC_PRECISE[name]}
        for ns in ("precise", "fast"):
            r = g.run(MATHK, f"m_{ns}_{name}", (n,), (256,), [x, np.zeros(n, np.float32)])
            e = ulp_err(r.bufs[1], ref)
            finite = np.isfinite(ref) & (np.abs(ref) < 3.0e38)
            e = e[finite]
            absd = np.abs(r.bufs[1].astype(np.float64) - ref)[finite]
            ent[ns] = {"max_ulp": round(float(e.max()), 2), "p99_99_ulp": round(float(np.quantile(e, 0.9999)), 2),
                       "correctly_rounded_fraction": float((e <= 0.5).mean()),
                       "max_abs_err": float(absd.max())}
        out[name] = ent
    x = rand_f32(n, -4, 4).__abs__()
    y = rng.uniform(-8, 8, n).astype(np.float32)
    ref = np.power(x.astype(np.float64), y.astype(np.float64))
    ent = {"spec_precise_ulp": 16}
    for ns in ("precise", "fast"):
        r = g.run(MATHK, f"m_{ns}_pow", (n,), (256,), [x, np.zeros(n, np.float32), y])
        e = ulp_err(r.bufs[1], ref)
        fin = np.isfinite(ref) & (ref < 3e38) & (ref > 1.2e-38)
        ent[ns] = {"max_ulp": round(float(e[fin].max()), 2),
                   "correctly_rounded_fraction": float((e[fin] <= 0.5).mean())}
    out["pow"] = ent
    # division in fast mode vs safe (the plain operator)
    x = rand_f32(n, -60, 60)
    y = rand_f32(n, -60, 60)
    ref = x.astype(np.float64) / y.astype(np.float64)
    for fast in (False, True):
        r = g.run(MATHK, "m_plain_div", (n,), (256,), [x, np.zeros(n, np.float32), y], fast=fast)
        e = ulp_err(r.bufs[1], ref)
        out[f"div_{'fast' if fast else 'safe'}"] = {"max_ulp": round(float(e.max()), 2),
                                                    "correctly_rounded_fraction": float((e <= 0.5).mean())}
    # half
    hres = {}
    for name in ("exp", "log", "sin", "cos", "tanh", "rsqrt", "exp2", "log2"):
        dom = {"exp": (-9, 10), "exp2": (-14, 15), "log": "posh", "log2": "posh", "rsqrt": "posh",
               "sin": (-10, 10), "cos": (-10, 10), "tanh": (-5, 5)}[name]
        if dom == "posh":
            xh = rng.uniform(1e-3, 6e4, n).astype(np.float16)
        else:
            xh = rng.uniform(*dom, n).astype(np.float16)
        with np.errstate(all="ignore"):
            ref = REF[name](xh.astype(np.float64))
        r = g.run(MATHK, f"h_{name}", (n,), (256,), [xh, np.zeros(n, np.float16)])
        e = ulp_err(r.bufs[1], ref, np.float16)
        fin = np.isfinite(ref) & (np.abs(ref) < 65504) & (np.abs(ref) > 6.1e-5)
        hres[name] = {"max_ulp": round(float(e[fin].max()), 2), "correctly_rounded_fraction":
                      float((e[fin] <= 0.5).mean()), "spec_ulp": 1}
    out["half"] = hres
    return out


# ----------------------------------------------------------------------------- conversions
CONV = HDR + r"""
kernel void cv(device const float* x [[buffer(0)]], device half* h [[buffer(1)]], device ushort* bf [[buffer(2)]],
               device int* si [[buffer(3)]], device uint* ui [[buffer(4)]], device char* s8 [[buffer(5)]],
               device short* s16 [[buffer(6)]], device float* back [[buffer(7)]], uint i [[thread_position_in_grid]]) {
  float v = x[i];
  h[i] = (half)v;
  bf[i] = as_type<ushort>((bfloat)v);
  si[i] = (int)v;
  ui[i] = (uint)v;
  s8[i] = (char)v;
  s16[i] = (short)v;
  back[i] = (float)(bfloat)v;
}
kernel void cv_int(device const int* x [[buffer(0)]], device const uint* u [[buffer(1)]], device float* f [[buffer(2)]],
                   device half* h [[buffer(3)]], device float* fu [[buffer(4)]], uint i [[thread_position_in_grid]]) {
  f[i] = (float)x[i]; h[i] = (half)x[i]; fu[i] = (float)u[i];
}
"""


def conversions(n=1 << 20):
    g = gpu()
    bits = rng.integers(0, 1 << 32, n, dtype=np.uint64).astype(np.uint32)
    x = bits.view(np.float32).copy()
    x[:64] = np.array([np.nan, -np.nan, np.inf, -np.inf, 3e9, -3e9, 2.2e9, 4.3e9, -1, -0.5, 0.5,
                       127.5, 128, -129, 255.5, 256, 32767.5, 32768, -32769, 65504, 65519.99,
                       65520, 1e-8, 2.0 ** -24, 2.0 ** -25, 3 * 2.0 ** -26, 2.0 ** -14 * 1.5,
                       2.0 ** 31, 2.0 ** 32, -2.0 ** 31, -2.0 ** 31 - 256, 1.00390625, 1.005859375,
                       3.4e38, 1.17e-38, 1e-40, -1e-40, float.fromhex("0x1.fffep127"), float.fromhex("0x1.ffffp127"), 0.0,
                       -0.0] + [0.0] * 23, np.float32)
    out = {}
    for fast in (False, True):
        r = g.run(CONV, "cv", (n,), (256,),
                  [x, np.zeros(n, np.float16), np.zeros(n, np.uint16), np.zeros(n, np.int32),
                   np.zeros(n, np.uint32), np.zeros(n, np.int8), np.zeros(n, np.int16),
                   np.zeros(n, np.float32)], fast=fast)
        h, bf, si, ui, s8, s16 = r.bufs[1:7]
        with np.errstate(all="ignore"):
            ref_h = x.astype(np.float16)              # numpy: correctly rounded float->half
            ref_h_ftz = ftz32(x).astype(np.float16)
        ref_bf = (bf16_from_f32(x).view(np.uint32) >> 16).astype(np.uint16)
        ref_bf_ftz = (bf16_from_f32(ftz32(x)).view(np.uint32) >> 16).astype(np.uint16)
        trunc_bf = (bf16_trunc(x).view(np.uint32) >> 16).astype(np.uint16)
        nanm = np.isnan(x)

        def sat(lo, hi):
            v = np.where(nanm, 0, np.clip(np.trunc(np.nan_to_num(x.astype(np.float64), nan=0, posinf=hi, neginf=lo)), lo, hi))
            return v

        res = {
            "half_eq_rne": float(((h.view(np.uint16) == ref_h.view(np.uint16)) | (np.isnan(h) & nanm)).mean()),
            "half_eq_rne_ftz_input": float(((h.view(np.uint16) == ref_h_ftz.view(np.uint16)) | (np.isnan(h) & nanm)).mean()),
            "bf16_eq_rne": float(((bf == ref_bf) | (nanm & ((bf & 0x7FFF) > 0x7F80))).mean()),
            "bf16_eq_rne_ftz_input": float(((bf == ref_bf_ftz) | (nanm & ((bf & 0x7FFF) > 0x7F80))).mean()),
            "bf16_eq_trunc": float((bf == trunc_bf).mean()),
            "int32_eq_saturating_trunc_nan0": float((si == sat(-2 ** 31, 2 ** 31 - 1)).mean()),
            "uint32_eq_saturating_trunc_nan0": float((ui.astype(np.float64) == sat(0, 2 ** 32 - 1)).mean()),
            "int8_eq_saturating": float((s8 == sat(-128, 127)).mean()),
            "int16_eq_saturating": float((s16 == sat(-32768, 32767)).mean()),
            "specials": {f"{float(v)!r}": {"half": hex(int(hh.view(np.uint16))), "bf16": hex(int(b)), "int": int(s),
                                           "uint": int(u), "char": int(c), "short": int(ss)}
                         for v, hh, b, s, u, c, ss in list(zip(x[:41], h[:41], bf[:41], si[:41], ui[:41], s8[:41], s16[:41]))},
        }
        out["fast" if fast else "safe"] = res
    # int -> float rounding
    xi = rng.integers(-2 ** 31, 2 ** 31, n, dtype=np.int64).astype(np.int32)
    xu = rng.integers(0, 2 ** 32, n, dtype=np.uint64).astype(np.uint32)
    r = g.run(CONV, "cv_int", (n,), (256,), [xi, xu, np.zeros(n, np.float32), np.zeros(n, np.float16),
                                            np.zeros(n, np.float32)])
    out["int_to_float"] = {
        "i32_to_f32_rne": float((r.bufs[2] == xi.astype(np.float64).astype(np.float32)).mean()),
        "u32_to_f32_rne": float((r.bufs[4] == xu.astype(np.float64).astype(np.float32)).mean()),
        "i32_to_f16_rne": float(((r.bufs[3] == xi.astype(np.float64).astype(np.float16)) |
                                 (np.isinf(r.bufs[3]) & (np.abs(xi) > 65519))).mean()),
    }
    return out


FRACT_MIX_SIGN = """#include <metal_stdlib>
using namespace metal;
kernel void f_fract16(device const ushort* a [[buffer(0)]], device ushort* o [[buffer(1)]],
                      uint i [[thread_position_in_grid]]) {
    o[i] = as_type<ushort>(fract(as_type<half>(a[i])));
}
kernel void f_fract32(device const uint* a [[buffer(0)]], device uint* o [[buffer(1)]],
                      uint i [[thread_position_in_grid]]) {
    o[i] = as_type<uint>(precise::fract(as_type<float>(a[i])));
}
kernel void f_fast_fract32(device const uint* a [[buffer(0)]], device uint* o [[buffer(1)]],
                           uint i [[thread_position_in_grid]]) {
    o[i] = as_type<uint>(fast::fract(as_type<float>(a[i])));
}
kernel void f_sign16(device const ushort* a [[buffer(0)]], device ushort* o [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    o[i] = as_type<ushort>(sign(as_type<half>(a[i])));
}
kernel void f_sign32(device const uint* a [[buffer(0)]], device uint* o [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    o[i] = as_type<uint>(sign(as_type<float>(a[i])));
}
kernel void f_mix16(device const ushort* x [[buffer(0)]], device const ushort* y [[buffer(1)]],
                    device const ushort* a [[buffer(2)]], device ushort* o [[buffer(3)]],
                    uint i [[thread_position_in_grid]]) {
    o[i] = as_type<ushort>(mix(as_type<half>(x[i]), as_type<half>(y[i]), as_type<half>(a[i])));
}
kernel void f_mix16_2fma(device const ushort* x [[buffer(0)]], device const ushort* y [[buffer(1)]],
                         device const ushort* a [[buffer(2)]], device ushort* o [[buffer(3)]],
                         uint i [[thread_position_in_grid]]) {
    half hx = as_type<half>(x[i]), hy = as_type<half>(y[i]), ha = as_type<half>(a[i]);
    o[i] = as_type<ushort>(fma(ha, hy, fma(-ha, hx, hx)));
}
kernel void f_mix32(device const uint* x [[buffer(0)]], device const uint* y [[buffer(1)]],
                    device const uint* a [[buffer(2)]], device uint* o [[buffer(3)]],
                    uint i [[thread_position_in_grid]]) {
    o[i] = as_type<uint>(mix(as_type<float>(x[i]), as_type<float>(y[i]), as_type<float>(a[i])));
}
kernel void f_mix32_2fma(device const uint* x [[buffer(0)]], device const uint* y [[buffer(1)]],
                         device const uint* a [[buffer(2)]], device uint* o [[buffer(3)]],
                         uint i [[thread_position_in_grid]]) {
    float fx = as_type<float>(x[i]), fy = as_type<float>(y[i]), fa = as_type<float>(a[i]);
    o[i] = as_type<uint>(fma(fa, fy, fma(-fa, fx, fx)));
}
"""


def fract_mix_sign():
    """Measure bit-exactness of `fract`, `mix`, and `sign` on float and half (safe and fast math).
    Supports lean/AIRLean/Sem/Float.lean (F4):
      - sign(x): bit-exact on all 65,536 half and edge+random float (with fp32 FTZ) in safe & fast;
      - fract(x): bit-exact for air.fract.f32 on all inputs (with fp32 FTZ) and air.fract.f16 on
        all 63,486 finite half values; fast_fract.f32 omits the 0x3f7fffff clamp and fast-math
        fract.f16 maps inf/NaN to 0x3bff;
      - mix(x, y, a): bit-exact two-FMA `fma(a, y, fma(-a, x, x))` for float & half in safe & fast."""
    g = gpu()
    out = {}
    all16 = np.arange(65536, dtype=np.uint16)
    f16_vals = all16.view(np.float16).astype(np.float64)
    finite16 = np.isfinite(f16_vals)
    # Reference half sign & fract
    ref_s16 = np.where(np.isnan(f16_vals) | (f16_vals == 0.0), 0x0000,
                       np.where(f16_vals < 0.0, 0xBC00, 0x3C00)).astype(np.uint16)
    with np.errstate(all="ignore"):
        d16 = (f16_vals - np.floor(f16_vals)).astype(np.float16)
        top16 = np.float16(0.99951171875)
        r16 = np.where(d16 < top16, d16, top16).astype(np.float16)
        r16 = np.where(r16 == 0, np.float16(0.0), r16)
    ref_fr16 = np.where(np.isnan(f16_vals), 0x7E00,
                        np.where(np.isinf(f16_vals), 0x0000, r16.view(np.uint16))).astype(np.uint16)

    rng = np.random.default_rng(42)
    edges32 = np.array([
        0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007FFFFF, 0x807FFFFF,
        0x00800000, 0x80800000, 0x3F7FFFFF, 0xBF7FFFFF, 0x3F800000, 0xBF800000,
        0x3FC00000, 0xBFC00000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000,
        0x7FC00000, 0xFFC00000, 0x7FC00001, 0x7F800001,
    ], dtype=np.uint32)
    u32 = np.concatenate([edges32, rng.integers(0, 1 << 32, 10000, dtype=np.uint32)])
    u32_ftz = np.where(((u32 >> 23) & 0xFF) == 0, u32 & 0x80000000, u32).astype(np.uint32)
    f32_vals = u32_ftz.view(np.float32).astype(np.float64)
    ref_s32 = np.where(np.isnan(f32_vals) | (f32_vals == 0.0), 0x00000000,
                       np.where(f32_vals < 0.0, 0xBF800000, 0x3F800000)).astype(np.uint32)
    with np.errstate(all="ignore"):
        d32 = (f32_vals - np.floor(f32_vals)).astype(np.float32)
        top32 = np.array([0x3F7FFFFF], dtype=np.uint32).view(np.float32)[0]
        r32 = np.where(d32 < top32, d32, top32).astype(np.float32)
        r32 = np.where(r32 == 0, np.float32(0.0), r32)
    r32_u = r32.view(np.uint32)
    r32_u = np.where(((r32_u >> 23) & 0xFF) == 0, r32_u & 0x80000000, r32_u).astype(np.uint32)
    ref_fr32 = np.where(np.isnan(f32_vals), 0x7FC00000,
                        np.where(np.isinf(f32_vals), 0x00000000, r32_u)).astype(np.uint32)

    m_n = 20000
    mx32, my32, ma32 = (rng.integers(0, 1 << 32, m_n, dtype=np.uint32) for _ in range(3))
    mx16, my16, ma16 = (rng.integers(0, 1 << 16, m_n, dtype=np.uint16) for _ in range(3))

    for fast in (False, True):
        s16 = g.run(FRACT_MIX_SIGN, "f_sign16", (65536,), (256,),
                    [all16, np.zeros(65536, np.uint16)], fast=fast).bufs[1]
        fr16 = g.run(FRACT_MIX_SIGN, "f_fract16", (65536,), (256,),
                     [all16, np.zeros(65536, np.uint16)], fast=fast).bufs[1]
        s32 = g.run(FRACT_MIX_SIGN, "f_sign32", (len(u32),), (256,),
                    [u32, np.zeros(len(u32), np.uint32)], fast=fast).bufs[1]
        fr32 = g.run(FRACT_MIX_SIGN, "f_fract32", (len(u32),), (256,),
                     [u32, np.zeros(len(u32), np.uint32)], fast=fast).bufs[1]
        ffr32 = g.run(FRACT_MIX_SIGN, "f_fast_fract32", (len(u32),), (256,),
                      [u32, np.zeros(len(u32), np.uint32)], fast=fast).bufs[1]
        m32 = g.run(FRACT_MIX_SIGN, "f_mix32", (m_n,), (256,),
                    [mx32, my32, ma32, np.zeros(m_n, np.uint32)], fast=fast).bufs[3]
        m32_ref = g.run(FRACT_MIX_SIGN, "f_mix32_2fma", (m_n,), (256,),
                        [mx32, my32, ma32, np.zeros(m_n, np.uint32)], fast=fast).bufs[3]
        m16 = g.run(FRACT_MIX_SIGN, "f_mix16", (m_n,), (256,),
                    [mx16, my16, ma16, np.zeros(m_n, np.uint16)], fast=fast).bufs[3]
        m16_ref = g.run(FRACT_MIX_SIGN, "f_mix16_2fma", (m_n,), (256,),
                        [mx16, my16, ma16, np.zeros(m_n, np.uint16)], fast=fast).bufs[3]
        out["fast" if fast else "safe"] = {
            "sign_f16_mismatches": int((s16 != ref_s16).sum()),
            "sign_f32_mismatches": int((s32 != ref_s32).sum()),
            "fract_f16_finite_mismatches": int(((fr16 != ref_fr16) & finite16).sum()),
            "fract_f16_nonfinite_mismatches": int(((fr16 != ref_fr16) & ~finite16).sum()),
            "precise_fract_f32_mismatches": int((fr32 != ref_fr32).sum()),
            "fast_fract_f32_vs_precise_mismatches": int((ffr32 != ref_fr32).sum()),
            "mix_f32_2fma_mismatches": int((m32 != m32_ref).sum()),
            "mix_f16_2fma_mismatches": int((m16 != m16_ref).sum()),
        }
    return out


def run_all():
    return {"arithmetic": arithmetic(), "contraction": contraction(), "denormals": denormals(),
            "nan": nans(), "math_ulp": math_ulp(), "conversions": conversions(),
            "fract_mix_sign": fract_mix_sign()}


if __name__ == "__main__":
    import json
    print(json.dumps(run_all(), indent=1))
