"""Back-end anomalies found while probing (not hardware semantics, but they decide whether
the interpreter's answer and the GPU's answer can differ for a correct program).

float -> bfloat conversion of a *uniform* value (a scalar loaded from a constant buffer,
    or any buffer load in a kernel without per-thread inputs) is sometimes compiled as a
    float -> half conversion: the stored bfloat holds the IEEE-half bit pattern
    (1.0 -> 0x3c00 instead of 0x3f80). The AIR is a plain `fptrunc float %x to bfloat`.
    Whether it triggers depends on the surrounding kernel; both kernels below reproduce it
    on M4 Pro / macOS 27.2 (runtime compilation and offline metallib alike).

half(min(c, x)) (docs/apple-gpu.md section 4): float -> half of min / max / clamp / a compare-select
    with a float constant c that half cannot represent. `half_minmax_constant` measures, per
    constant and form, how many results differ from the correctly rounded (RNE) conversion
    the spec asks for, and whether the constant was rounded toward zero instead.

udiv / urem with a constant dividend near 2^32 (airsmith, docs/apple-gpu.md section 4.10): `C / d` and
    `C % d` (uint) with a literal C >= 2^32 - 128 are wrong for some small divisors d; the AIR
    is a plain `udiv i32 C, %d`. A dividend loaded from memory is computed correctly.

fmin / fmax ties after constant folding (airsmith): the back end moves a constant first
    operand to the second slot (a tie returns it), also when the operand only becomes a
    constant after the back end folds it: fmin(rint(fmax(0, 0.5)), x) returns +0 for x = -0.

popcount of a selected all-ones value (airsmith): popcount(c ? 0xFFFFFFFFu : 0u) is 16.
"""
from __future__ import annotations

import numpy as np

from eval.research.harness import gpu

SRC = r"""
#include <metal_stdlib>
using namespace metal;
// all-uniform kernel: no thread position argument
kernel void a1_uniform(device const float* in [[buffer(0)]], device ushort* oh [[buffer(1)]],
                       device bfloat* ob [[buffer(2)]]) {
  float one = in[0];
  oh[0] = as_type<ushort>(bfloat(one));
  ob[0] = bfloat(one);
  ob[1] = bfloat(in[1]);
  ob[2] = bfloat(in[1] + one);
}
// per-thread kernel: only the direct conversion of the constant-buffer scalar is affected
constant float FC [[function_constant(0)]];
kernel void a1_mixed(device const float* in [[buffer(0)]], device bfloat* ob [[buffer(1)]],
                     constant float& cf [[buffer(2)]], constant float* carr [[buffer(3)]],
                     uint i [[thread_position_in_grid]], uint tg [[threadgroup_position_in_grid]]) {
  ob[i * 10 + 0] = bfloat(in[0]);
  ob[i * 10 + 1] = bfloat(cf);
  ob[i * 10 + 2] = bfloat(cf * 2.0f);
  ob[i * 10 + 3] = bfloat(carr[1]);
  ob[i * 10 + 4] = bfloat(carr[i & 1]);
  ob[i * 10 + 5] = bfloat(in[tg]);
  ob[i * 10 + 6] = bfloat(FC);
  ob[i * 10 + 7] = bfloat(in[i]);
  ob[i * 10 + 8] = bfloat(cf + in[i]);
  half hv = half(cf); ob[i * 10 + 9] = bfloat(float(hv));
}
"""


def bf16_uniform_conversion():
    g = gpu()
    r = g.run(SRC, "a1_uniform", (1,), (1,), [np.array([1.0, 3.0], np.float32), np.zeros(2, np.uint16),
                                             np.zeros(3, np.uint16)])
    out = {"expected": {"bf16(1.0)": "0x3f80", "bf16(3.0)": "0x4040", "bf16(4.0)": "0x4080",
                        "half(1.0)": "0x3c00", "half(3.0)": "0x4200"}}
    out["a1_uniform"] = {"as_type(bfloat(in[0]=1))": hex(int(r.bufs[1][0])),
                         "store bfloat(in[0]=1)": hex(int(r.bufs[2][0])),
                         "store bfloat(in[1]=3)": hex(int(r.bufs[2][1])),
                         "store bfloat(in[1]+in[0])": hex(int(r.bufs[2][2]))}
    r = g.run(SRC, "a1_mixed", (2,), (2,), [np.array([3.0, 5.0], np.float32), np.zeros(20, np.uint16),
                                           np.array([3.0], np.float32), np.array([3.0, 5.0], np.float32)],
              consts={0: (3.0, np.float32)})
    names = ["bfloat(in[0])", "bfloat(cf)", "bfloat(cf*2)", "bfloat(carr[1])", "bfloat(carr[i&1])",
             "bfloat(in[tg])", "bfloat(FC)", "bfloat(in[i])", "bfloat(cf+in[i])", "bfloat(float(half(cf)))"]
    out["a1_mixed_thread0"] = {k: hex(int(v)) for k, v in zip(names, r.bufs[1][:10])}
    out["a1_mixed_note"] = "cf = 3.0: correct 0x4040, half pattern 0x4200"
    out["reproduced"] = out["a1_uniform"]["store bfloat(in[1]=3)"] == "0x4200" or \
        out["a1_mixed_thread0"]["bfloat(cf)"] == "0x4200"
    return out


# float constants: half cannot represent most of them; 2050, 0.5 and 1.5 are exact controls
MINMAX_CONSTS = [2051.0, 2049.5, -2051.0, -65501.0, 65519.0, 70000.0, 0.7, -0.7, 1e-7, 3e-5,
                 2050.0, 0.5, 1.5]
# (name, expression of float x and constant C; `cu` is C from a constant buffer, `y` is C from
# a per-thread buffer), converted to half (bfloat for the last form)
MINMAX_FORMS = [("min(C,x)", "min(C, x)"), ("max(C,x)", "max(C, x)"),
                ("min(x,C)", "min(x, C)"), ("fmin(C,x)", "fmin(C, x)"),
                ("x>C?C:x", "x > C ? C : x"), ("x<C?C:x", "x < C ? C : x"),
                ("clamp(x,-M,C)", "clamp(x, -FLT_MAX, C)"), ("clamp(x,C,M)", "clamp(x, C, FLT_MAX)"),
                ("min(C,x).x vec4", "min(float4(C), float4(x, x + 1.0f, x, x)).x"),
                ("half4(min(C,x)) lane i&3", "half4(min(float4(C), float4(x, x, x, x)))[i & 3]"),
                ("min(cu,x) uniform", "min(cu, x)"), ("min(y,x) per-thread", "min(y[i], x)"),
                ("min(C,x)*1", "min(C, x) * w[0]"), ("bfloat min(C,x)", "min(C, x)")]


def _minmax_src():
    """One kernel per (constant, form): a min / max whose float result has other uses is not
    narrowed, so the forms must not share it."""
    k = []
    for j, c in enumerate(MINMAX_CONSTS):
        for f, (_, e) in enumerate(MINMAX_FORMS):
            conv = "bfloat" if f == len(MINMAX_FORMS) - 1 else "half" if "half4" not in e else ""
            k.append(f"kernel void mm{j}_{f}(device const float* in [[buffer(0)]], device ushort* o [[buffer(1)]],\n"
                     f"    constant float& cu [[buffer(2)]], device const float* y [[buffer(3)]],\n"
                     f"    device const float* w [[buffer(4)]], uint i [[thread_position_in_grid]]) {{\n"
                     f"  const float C = {c!r}f;\n  float x = in[i];\n"
                     f"  o[i] = as_type<ushort>({conv}({e}));\n}}\n")
    return "#include <metal_stdlib>\nusing namespace metal;\n" + "".join(k)


def _minmax_inputs(c, n=4096):
    rng = np.random.default_rng(7)
    a = abs(c)
    near = c + a * rng.uniform(-0.02, 0.02, n - 16)
    special = [0.0, -0.0, 1.0, -1.0, 1e6, -1e6, 1e30, -1e30, 65504.0, -65504.0, 65520.0, -65520.0,
               np.inf, -np.inf, c, np.nextafter(np.float32(c), np.float32(np.inf))]
    return np.concatenate([near, special]).astype(np.float32)


def _ref(vals, bf):
    v = np.asarray(vals, np.float32)
    if bf:
        from eval.research.probes.fp import bf16_from_f32, ftz32
        return (bf16_from_f32(ftz32(v)).view(np.uint32) >> 16).astype(np.uint16)
    return v.astype(np.float16).view(np.uint16)


def _rtz16(c):
    """c rounded toward zero to half (half max for |c| beyond it)."""
    h = np.float32(c).astype(np.float16)
    if not np.isfinite(h) or abs(float(h)) > abs(c):
        h = np.nextafter(h, np.float16(0))
    return int(np.float16(h).view(np.uint16))


def half_minmax_constant(fast=False):
    """Per constant and form (MTLMathModeSafe, or fast with fast=True), over 4,096 inputs
    mostly within 2% of the constant: "D/W rtz R, x-won X" = D results differ from RNE of the
    float result, the constant won in W, R of the D are the constant rounded toward zero, X
    of the D are results where x won."""
    g = gpu()
    src = _minmax_src()
    nf = len(MINMAX_FORMS)
    out = {"by_constant": {}}
    for j, c in enumerate(MINMAX_CONSTS):
        x = _minmax_inputs(c)
        n = len(x)
        got = np.zeros((n, nf), np.uint16)
        for f in range(nf):
            r = g.run(src, f"mm{j}_{f}", (n,), (64,), fast=fast,
                      bufs=[x, np.zeros(n, np.uint16), np.array([c], np.float32),
                            np.full(n, c, np.float32), np.array([1.0], np.float32)])
            if not r.ok:
                raise RuntimeError(r.error)
            got[:, f] = r.bufs[1]
        out["by_constant"][repr(c)] = _minmax_row(c, x, got)
    return out


@np.errstate(over="ignore")
def _minmax_row(c, x, got):
    nf = len(MINMAX_FORMS)
    cf = np.float32(c)
    lo, hi = np.minimum(cf, x), np.maximum(cf, x)
    exact = [lo, hi, lo, lo, np.where(x > cf, cf, x), np.where(x < cf, cf, x), lo, hi] + [lo] * (nf - 8)
    row = {"half_exact": bool(float(np.float16(c)) == c)}
    for f, (name, _) in enumerate(MINMAX_FORMS):
        bf = f == nf - 1
        bad = got[:, f] != _ref(exact[f], bf)
        won = exact[f] == cf
        rtz = 0 if bf else int((got[bad, f] == _rtz16(c)).sum())
        row[name] = f"{int(bad.sum())}/{int(won.sum())} rtz {rtz}, x-won {int((bad & ~won).sum())}"
    return row


def udiv_constant_dividend():
    """Per constant dividend 2^32 - k: how many of the divisors 1..2^20 and of 2^20 random
    divisors give a wrong C / d or C % d, and the largest wrong divisor."""
    g = gpu()
    n = 1 << 20
    divs = [np.arange(1, n + 1, dtype=np.uint32),
            np.random.default_rng(1).integers(1, 2**32, n, dtype=np.uint64).astype(np.uint32)]
    out = {}
    for k in (1, 2, 3, 32, 64, 127, 128, 129, 256, 65536):
        c = 2**32 - k
        src = ("#include <metal_stdlib>\nusing namespace metal;\n"
               "kernel void k(device const uint* x [[buffer(0)]], device uint* o [[buffer(1)]],\n"
               "              device const uint* cr [[buffer(2)]], uint i [[thread_position_in_grid]]) {\n"
               f"  uint d = x[i];\n  o[3*i] = {c}u / d; o[3*i+1] = {c}u % d; o[3*i+2] = cr[0] / d;\n}}\n")
        bad, runtime, worst = 0, 0, 0
        for x in divs:
            r = g.run(src, "k", (n,), (256,), [x, np.zeros(3 * n, np.uint32), np.array([c], np.uint32)])
            if not r.ok:
                raise RuntimeError(r.error)
            o, d = r.bufs[1].reshape(n, 3).astype(np.uint64), x.astype(np.uint64)
            wrong = (o[:, 0] != c // d) | (o[:, 1] != c % d)
            bad += int(wrong.sum())
            runtime += int((o[:, 2] != c // d).sum())
            worst = max([worst] + [int(v) for v in d[wrong]])
        out[f"2^32-{k}"] = {"wrong": bad, "largest wrong divisor": worst, "runtime dividend wrong": runtime}
    return out


def minmax_folded_tie():
    """fmin / fmax of x = -0 (and a denormal) with a first operand that the back end folds to +0."""
    src = r"""
#include <metal_stdlib>
using namespace metal;
kernel void k(device const float* in [[buffer(0)]], device uint* o [[buffer(1)]], uint i [[thread_position_in_grid]]) {
  float x = in[i], z = in[2];
  o[4*i+0] = as_type<uint>(fmin(rint(fmax(0.0f, 0.5f)), x));   // folds to fmin(+0, x)
  o[4*i+1] = as_type<uint>(fmax(rint(fmax(0.0f, 0.5f)), x));
  o[4*i+2] = as_type<uint>(fmin(z, x));                         // z = +0 loaded: x wins ties
  o[4*i+3] = as_type<uint>(fmin(0.0f, x));                      // literal: swapped, +0 wins
}
"""
    x = np.array([-0.0, -1e-45, 0.0], np.float32)
    r = gpu().run(src, "k", (3,), (3,), [x, np.zeros(12, np.uint32)])
    names = ["fmin(folded +0, x)", "fmax(folded +0, x)", "fmin(loaded +0, x)", "fmin(0.0f, x)"]
    return {f"x={v!r}": {nm: hex(int(b)) for nm, b in zip(names, r.bufs[1][4 * j:4 * j + 4])}
            for j, v in enumerate([-0.0, -1e-45, 0.0])}


def popcount_all_ones():
    """popcount(c ? K : 0) and related forms for c true (in = 1) and false (in = 0)."""
    src = r"""
#include <metal_stdlib>
using namespace metal;
kernel void k(device const uint* in [[buffer(0)]], device ulong* o [[buffer(1)]], uint i [[thread_position_in_grid]]) {
  bool c = in[i] > 0;
  o[6*i+0] = popcount(c ? 0xFFFFFFFFu : 0u);
  o[6*i+1] = popcount(c ? -1 : 0);
  o[6*i+2] = popcount(c ? ~0ul : 0ul);
  o[6*i+3] = popcount(c ? 0xFFFFFFFFu : 6u);
  o[6*i+4] = popcount(c ? 0xFFFFFFFEu : 0u);
  o[6*i+5] = popcount(in[i] * 0xFFFFFFFFu);
}
"""
    r = gpu().run(src, "k", (2,), (2,), [np.array([1, 0], np.uint32), np.zeros(12, np.uint64)])
    names = ["uint c?~0:0 (32)", "int c?-1:0 (32)", "ulong c?~0:0 (64)", "uint c?~0:6 (32)",
             "uint c?~1:0 (31)", "uint in*~0 (32)"]
    return {nm: int(v) for nm, v in zip(names, r.bufs[1][:6])}


def run_all():
    return {"bf16_uniform_conversion": bf16_uniform_conversion(),
            "udiv_constant_dividend": udiv_constant_dividend(),
            "minmax_folded_tie": minmax_folded_tie(),
            "popcount_all_ones": popcount_all_ones(),
            "half_minmax_constant": half_minmax_constant(),
            "half_minmax_constant_fast": half_minmax_constant(fast=True)}
