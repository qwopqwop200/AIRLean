"""Stage D (airlean.gpu.diffexec): interpreter-vs-GPU differential execution.

Negative: exact integer / conversion / float-arithmetic paths and approximate paths (SIMD
sums, transcendentals) give no finding on the real GPU. Tiering rules are tested with a fake
GPU result (the reference run's output with a byte changed), so they need only the Metal
toolchain. The reference run is Lean's (`diffexec.lean_run`); tests/lean/test_diffexec_lean.py
compares it with the interpreter's.
"""
from __future__ import annotations

import struct
from functools import cache
from pathlib import Path

import numpy as np
import pytest
from air_ref import air_file
from air_ref.parse import load_kernel

from airlean.air.compile import compile_metal
from airlean.dispatch import CONFIRMED, SUSPECT, BufferBinding, BytesBinding, Dispatch
from airlean.gpu import diffexec

KDIR = Path(__file__).parents[1] / "kernels"
SRC = KDIR / "diffexec_cases.metal"


@cache
def ll(fast_math: bool = False) -> str:
    return str(compile_metal(SRC, fast_math=fast_math))


def buf(i, arr):
    b = np.ascontiguousarray(arr).tobytes()
    return BufferBinding(index=i, length=len(b), data=b, data_valid=True, buffer_id=f"b{i}")


def disp(kernel, n, tg, buffers, bytes_args=(), tgmem=None):
    return Dispatch(kernel=kernel, dispatch_kind="threads", grid=(n, 1, 1),
                    threads_per_threadgroup=(tg, 1, 1), buffers=list(buffers),
                    bytes_args=list(bytes_args), threadgroup_memory=tgmem or {})


rng = np.random.default_rng(3)


def int_mix(n=128, tg=32):
    return disp("dx_int_mix", n, tg, [buf(0, rng.integers(-2**20, 2**20, n, dtype=np.int64)
                                          .astype(np.int32)),
                                      buf(1, rng.integers(0, 2**32, n, dtype=np.uint64)
                                          .astype(np.uint32)),
                                      buf(2, np.zeros(n, np.int32)),
                                      buf(3, np.zeros(n, np.uint32))])


def convert(n=128):
    special = np.array([np.nan, np.inf, -np.inf, 3e9, -3e9, 65504, 65520, 1e-8, 1.1754942e-38,
                        3.0e-39, -2.9e-39, 1.00390625, 1.005859375, -0.0, 0.5, 255.5],
                       np.float32)
    x = np.concatenate([special, (rng.standard_normal(n - len(special)) * 300)
                        .astype(np.float32)])
    return disp("dx_convert", n, 32, [buf(0, x), buf(1, np.zeros(n, np.float16)),
                                      buf(2, np.zeros(n, np.uint16)), buf(3, np.zeros(n, np.int32)),
                                      buf(4, np.zeros(n, np.float32))])


def arith(n=128):
    return disp("dx_arith", n, 32, [buf(0, rng.standard_normal(n).astype(np.float32)),
                                    buf(1, rng.standard_normal(n).astype(np.float32)),
                                    buf(2, np.zeros(n, np.float32))])


def reduce_(n=128):
    return disp("dx_reduce", n, 64, [buf(0, rng.standard_normal(n).astype(np.float32)),
                                     buf(1, np.zeros(n // 64, np.float32)),
                                     buf(2, np.zeros(n // 32, np.float32))], tgmem={"0": 64 * 4 * 2})


def math_(n=128):
    return disp("dx_math", n, 32, [buf(0, (rng.standard_normal(n) * 2).astype(np.float32)),
                                   buf(1, np.zeros(n, np.float32)), buf(2, np.zeros(n, np.float16))])


def narrow_sqrt(n=1024):
    h = np.arange(0x3C00, 0x3C00 + n, dtype=np.uint16).view(np.float16)     # every half in [1, 2)
    return disp("dx_narrow_sqrt", n, 64, [buf(0, h), buf(1, h.astype(np.float32)),
                                          buf(2, np.zeros(4 * n, np.float32))])


def half_minmax(n=256):
    x = np.concatenate([np.linspace(-70000, 70000, n - 64), np.linspace(2040, 2060, 32),
                        np.linspace(0.69, 0.71, 32)]).astype(np.float32)
    return disp("dx_half_minmax", n, 64, [buf(0, x), buf(1, np.zeros(4 * n, np.float16))])


def _rtz_constants(o, x):
    """The GPU's half(min(c, x)) (docs/apple-gpu.md 4.1): the constant rounded toward zero
    where it wins. o: the correctly rounded results of dx_half_minmax, shape (n, 4)."""
    o = o.copy()
    o[x >= 2051, 0] = 2050
    o[x > np.float32(0.7), 1] = np.float16(0.69970703)
    o[x >= -65501, 2] = -65472
    return o


def bf_mixed():
    return disp("bf_mixed", 4, 4, [buf(0, np.array([3.0, 5.0, 7.0, 9.0], np.float32)),
                                   buf(1, np.zeros(16, np.uint16))],
                [BytesBinding(2, np.float32(3.0).tobytes())])


# --------------------------------------------------------------------------- pure helpers

def sig(kind, expect_bits, got_bits):
    """The format signature verdictcheck gives one differing element (Verdict.decide)."""
    from airlean.lean import verdict
    n = 2 if kind in ("half", "bfloat") else 4
    req = {"op": "mismatch", "path": "exact", "kind": kind, "caps": ["sampled"], "full": False, "mis": False,
           "elements": [[n, expect_bits, got_bits, True]]}
    return verdict.decide("a format signature", req)["signatures"][0]


def test_format_signature():
    bf = lambda v: struct.unpack("<I", struct.pack("<f", v))[0] >> 16     # noqa: E731
    hf = lambda v: struct.unpack("<H", struct.pack("<e", v))[0]           # noqa: E731
    assert sig("bfloat", bf(3.0), hf(3.0)) == "half-bits-in-bfloat"
    assert sig("bfloat", bf(0.0898), hf(0.0898)) == "half-bits-in-bfloat"
    assert sig("half", hf(0.75), bf(0.75)) == "bfloat-bits-in-half"
    assert sig("bfloat", bf(3.0), bf(3.5)) is None
    assert sig("bfloat", bf(3.0), bf(3.0)) is None
    assert sig("float", 1, 2) is None


def test_format_signature_needs_a_wrong_value_in_the_declared_format():
    """Near 2.0 the two 16-bit formats read nearby bits as nearby values: bfloat 0x4008 is
    2.125 and half 2.0156, half 0x4001 is 2.002 and bfloat 2.0156. A GPU value a few ulp off
    in its own format is not a format confusion."""
    assert sig("bfloat", 0x4000, 0x4008) is None
    assert sig("bfloat", 0x3FFF, 0x3FFE) is None
    assert sig("half", 0x4000, 0x4001) is None


def test_format_signature_compares_exactly():
    """The tolerance tests are exact (lean/AIRLean/Verdict/Diffexec.lean `formatSignature`):
    half 2^-24 against the bfloat reading -2^-133 of the GPU's bits is 2^-24 + 2^-133 away, past
    the absolute 2^-24, though the float64 difference rounds to 2^-24."""
    assert sig("half", 0x0001, 0x8001) is None


def test_format_signature_ignores_values_near_zero():
    """Near zero both formats read the GPU's bits as about zero, which says nothing about the
    format: a bfloat 0 where the interpreter has a tiny value (a flushed subnormal, a
    cancellation) or a half 2^-23 where it has 2^-24 (one subnormal ulp) is no format
    confusion. The other format's encoding still is, also of a half subnormal."""
    fs = sig
    bf = lambda v: struct.unpack("<I", struct.pack("<f", v))[0] >> 16     # noqa: E731
    hf = lambda v: struct.unpack("<H", struct.pack("<e", v))[0]           # noqa: E731
    assert fs("bfloat", 0x0001, 0x0000) is None and fs("bfloat", bf(1e-9), 0x0000) is None
    assert fs("bfloat", bf(1e-9), 0x0001) is None             # half 2^-24: not 1e-9 rounded to half
    assert fs("half", 0x0001, 0x0000) is None and fs("half", 0x0001, 0x0002) is None
    w = struct.unpack("<f", struct.pack("<I", bf(1e-5) << 16))[0]
    assert fs("bfloat", bf(1e-5), hf(w)) == "half-bits-in-bfloat"
    assert fs("half", 0x0001, bf(2.0 ** -24)) == "bfloat-bits-in-half"


# --------------------------------------------------------------------------- back-end choices
# docs/apple-gpu.md 4.4 / 4.5: results the GPU's back end decides and the interpreter does not
# model are approximate in stage D's strict run. (In its 'noapprox' run the bits of a NaN stay
# approximate in Lean, which does not see where a NaN came from: those bytes are not compared.)

def _states(body, inp, extra):
    from test_sem_ir import mod
    n = len(inp)
    d = disp("k", n, n, [buf(0, np.zeros(n, np.int32)), buf(1, inp.view(np.int32))])
    m = mod(body, extra)
    strict = diffexec.lean_run(air_file(m), d, "strict")
    assert strict.unsupported is None and all(strict.views[0].written)
    return list(np.frombuffer(strict.views[0].state, np.uint8)[::4])


LOAD = ("  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid\n"
        "  %x = load i32, i32 addrspace(1)* %p, align 4\n")
STORE = ("  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid\n"
         "  store i32 %v, i32 addrspace(1)* %q, align 4\n  ret void")


@pytest.mark.parametrize("op", ["  %n = fneg half %h\n",
                                "  %n = call half @air.fabs.f16(half %h)\n"])
def test_half_negation_of_a_nan_is_approximate(op):
    """Half -h and abs(h) of a NaN: 0x7e00 stand-alone, a sign flip when folded (4.5)."""
    body = (LOAD + "  %t = trunc i32 %x to i16\n  %h = bitcast i16 %t to half\n" + op
            + "  %u = bitcast half %n to i16\n  %v = zext i16 %u to i32\n" + STORE)
    inp = np.array([0x7E01, 0x3C00, 0xFE01, 0], np.uint32)     # not 0x7e00: arithmetic-like (4.5)
    assert _states(body, inp, "declare half @air.fabs.f16(half)\n") == [2, 1, 2, 1]


FMAX2 = (" %i0 = and i32 %gid, 2\n  %i1 = or i32 %i0, 1\n"
         "  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %i0\n"
         "  %p1 = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %i1\n"
         "  %f0 = bitcast i32 addrspace(1)* %p0 to float addrspace(1)*\n"
         "  %f1 = bitcast i32 addrspace(1)* %p1 to float addrspace(1)*\n"
         "  %a = load float, float addrspace(1)* %f0, align 4\n"
         "  %b = load float, float addrspace(1)* %f1, align 4\n"
         "  %m1 = call float @air.fmax.f32(float %a, float %b)\n")


@pytest.mark.parametrize("twin,want", [(True, [2, 2, 1, 1]), (False, [1, 1, 1, 1])])
def test_fmax_tie_with_a_commuted_twin_is_approximate(twin, want):
    """The back end merges fmax(x, y) and fmax(y, x); the second then returns the first's tie
    winner (4.4). Without the twin the measured tie rule stays exact."""
    second = ("  %m2 = call float @air.fmax.f32(float %b, float %a)\n" if twin else
              "  %m2 = fadd float %m1, 0.0\n")
    body = (FMAX2 + second + "  %o = and i32 %gid, 1\n  %c = icmp eq i32 %o, 0\n"
            "  %m = select i1 %c, float %m1, float %m2\n  %v = bitcast float %m to i32\n" + STORE)
    inp = np.array([0, 0x80000000, 0x3F800000, 0x3F800000], np.uint32)
    assert _states(body, inp, "declare float @air.fmax.f32(float, float)\n") == want


def test_fp32_fmedian3_of_two_nans_is_approximate():
    """fp32 fmedian3(NaN, NaN, z) depends on the back end (4.4)."""
    body = (LOAD + "  %a = bitcast i32 %x to float\n"
            "  %m = call float @air.fmedian3.f32(float %a, float %a, float 1.0)\n"
            "  %v = bitcast float %m to i32\n" + STORE)
    inp = np.array([0x7FC00000, 0x40000000], np.uint32)
    assert _states(body, inp, "declare float @air.fmedian3.f32(float, float, float)\n") == [2, 1]


def _strict_states(body, inp, extra=""):
    from test_sem_ir import mod
    n = len(inp)
    d = disp("k", n, n, [buf(0, np.zeros(n, np.int32)), buf(1, inp.view(np.int32))])
    r = diffexec.lean_run(air_file(mod(body, extra)), d, "strict")
    assert r.unsupported is None
    return list(np.frombuffer(r.views[0].state, np.uint8)[::4])


NAN_ADD = LOAD + "  %f = bitcast i32 %x to float\n  %r = fadd float %f, 1.0\n"
NAN_IN = np.array([0xFFC00001, 0x3F800000, 0x7FC00000], np.uint32)     # -NaN, 1.0, NaN


@pytest.mark.parametrize("tail, want", [
    ("  %v = bitcast float %r to i32\n", [2, 1, 2]),
    # isnan as metal_stdlib writes it: the same for every NaN, exact
    ("  %b = bitcast float %r to i32\n  %m = and i32 %b, 2147483647\n"
     "  %c = icmp ugt i32 %m, 2139095040\n  %v = zext i1 %c to i32\n", [1, 1, 1]),
    # signbit: depends on the sign
    ("  %b = bitcast float %r to i32\n  %v = lshr i32 %b, 31\n", [2, 1, 2]),
    ("  %s = call float @llvm.copysign.f32(float 1.0, float %r)\n  %v = fptosi float %s to i32\n",
     [2, 1, 2]),
    # a NaN read from memory keeps its bits, except the canonical one arithmetic gives (the
    # interpreter: [1, 1, 2]); Lean's values do not show where a NaN came from, so the bits of
    # every NaN are approximate (lean/AIRLean/Sem/ApproxRules.lean)
    ("  %v = bitcast float %f to i32\n", [2, 1, 2]),
    # stored as a float and read back as an integer
    ("  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid\n"
     "  %qf = bitcast i32 addrspace(1)* %q to float addrspace(1)*\n"
     "  store float %r, float addrspace(1)* %qf, align 4\n"
     "  %v = load i32, i32 addrspace(1)* %q, align 4\n", [2, 1, 2]),
], ids=["bitcast", "isnan", "signbit", "copysign", "loaded", "reload"])
def test_bits_of_an_arithmetic_nan_are_approximate(tail, want):
    """The GPU returns the canonical NaN at run time, but the compiler keeps the sign and
    payload of a NaN it folds (fma(FN, 2, x) with a NaN function constant FN gives FN's bits;
    docs/apple-gpu.md 4.5): what depends on them is APPROX, whether a value is NaN is not."""
    assert _strict_states(NAN_ADD + tail + STORE, NAN_IN,
                          "declare float @llvm.copysign.f32(float, float)\n") == want


# --------------------------------------------------------------------------- classification

@pytest.mark.toolchain
def test_strict_and_noapprox_classification():
    m = load_kernel(ll(), "dx_math")
    d = math_()
    a = diffexec.lean_run(air_file(m), d, "strict")
    b = diffexec.lean_run(air_file(m), d, "noapprox")
    va, vb = a.views[1], b.views[1]
    assert all(va.written) and set(va.state) == {2}        # transcendentals: approximate
    assert set(vb.state) == {1}                             # ... and nothing else
    # plain fadd / conversions: normal/finite lanes exact; NaN and fp32-subnormal inputs to
    # float->bfloat (lanes 0, 8, 9, 10) stay APPROX for cross-generation M1/M2/M4/M6 soundness.
    m2 = load_kernel(ll(), "dx_convert")
    c = diffexec.lean_run(air_file(m2), convert(), "strict")
    assert all(c.views[4].written)
    st4 = np.frombuffer(c.views[4].state, np.uint8).reshape(-1, 4)
    approx_lanes = {0, 8, 9, 10}
    assert all(set(st4[i]) == ({2} if i in approx_lanes else {1}) for i in range(len(st4)))
    # llvm.fmuladd with an inexact product: fused or not is the back end's choice
    m3 = load_kernel(ll(), "dx_arith")
    assert "llvm.fmuladd" in Path(ll()).read_text()
    e = diffexec.lean_run(air_file(m3), arith(), "strict")
    assert set(e.views[2].state) == {2}


@pytest.mark.toolchain
def test_fast_math_flags_are_approximate():
    m = load_kernel(ll(fast_math=True), "dx_arith")
    assert "fast" in Path(ll(fast_math=True)).read_text()
    r = diffexec.lean_run(air_file(m), arith(), "strict")
    assert set(r.views[2].state) == {2}
    r2 = diffexec.lean_run(air_file(m), arith(), "noapprox")
    assert set(r2.views[2].state) == {1}


@pytest.mark.toolchain
def test_simd_float_sum_is_approximate_threadgroup_tree_is_exact():
    m = load_kernel(ll(), "dx_reduce")
    r = diffexec.lean_run(air_file(m), reduce_(), "strict")
    assert set(r.views[1].state) == {1}          # barrier tree: fixed order, exact
    assert set(r.views[2].state) == {2}          # simd_sum: order unspecified


# --------------------------------------------------------------------------- tiering (fake GPU)

def _fake_gpu(monkeypatch, d, kernel, change=None, nondet=None):
    """GPU results = the reference run's ('noapprox' run) output, with `change` = {binding: (offset,
    bytes)} applied to every run and `nondet` = {binding: offset} flipped in the second run."""
    from airlean.gpu.runner import GpuResult
    m = load_kernel(ll(), kernel)
    base = diffexec.lean_run(air_file(m), d, "noapprox", tg_sample="all")
    outs = {}
    for idx, v in base.views.items():
        outs[idx] = bytearray(v.data)
    for idx, (off, bs) in (change or {}).items():
        outs[idx][off:off + len(bs)] = bs
    calls = []

    def fake(d_, code, n, opts):
        calls.append(code)
        res = []
        for k in range(max(1, n)):
            o = {i: bytes(b) for i, b in outs.items()}
            if nondet and k == 1:
                for idx, off in nondet.items():
                    bb = bytearray(o[idx])
                    bb[off] ^= 0xFF
                    o[idx] = bytes(bb)
            res.append(GpuResult(buffers_out=o))
        return res, None
    monkeypatch.setattr(diffexec, "_gpu_runs", fake)
    return calls


@pytest.mark.toolchain
def test_exact_mismatch_confirmed(monkeypatch):
    d = int_mix()
    _fake_gpu(monkeypatch, d, "dx_int_mix", change={2: (8, b"\x01\x02\x03\x04")})
    r = diffexec.diff_dispatch(d, diffexec.DiffOptions(), ll=ll())
    assert r.status == "compared"
    assert [(f.kind, f.tier, f.details["binding"]) for f in r.findings] == \
        [("gpu-interp-mismatch", CONFIRMED, 2)]
    assert r.findings[0].details["elements"][0]["offset"] == 8


@pytest.mark.toolchain
def test_nondeterministic_bytes_are_not_compared(monkeypatch):
    d = int_mix()
    _fake_gpu(monkeypatch, d, "dx_int_mix", change={2: (8, b"\x01\x02\x03\x04")},
              nondet={2: 8})
    r = diffexec.diff_dispatch(d, diffexec.DiffOptions(), ll=ll())
    assert r.findings == [] or all(f.details["elements"][0]["offset"] != 8 for f in r.findings)
    assert r.stats["nondet_bytes"] >= 1


@pytest.mark.toolchain
def test_sampled_dispatch_is_suspect(monkeypatch):
    d = int_mix(n=32 * 100, tg=32)                       # 100 threadgroups: sampled
    m = load_kernel(ll(), "dx_int_mix")
    a = diffexec.lean_run(air_file(m), d, "strict")
    assert not a.full
    tg = sorted(set(a.tgs_run))[1][0]
    _fake_gpu(monkeypatch, d, "dx_int_mix", change={2: (tg * 32 * 4, b"\x05\x06\x07\x08")})
    r = diffexec.diff_dispatch(d, diffexec.DiffOptions(full_time=0.0), ll=ll())
    assert [f.tier for f in r.findings] == [SUSPECT]
    assert any("sampled" in c for c in r.findings[0].details["caps"])
    # with a full re-run allowed it becomes CONFIRMED
    r2 = diffexec.diff_dispatch(d, diffexec.DiffOptions(full_time=1e9), ll=ll())
    assert [f.tier for f in r2.findings] == [CONFIRMED] and r2.stats.get("full_rerun")


@pytest.mark.toolchain
def test_full_rerun_also_judges_the_approximate_elements(monkeypatch):
    """An exact mismatch makes every threadgroup run again; the approximate path then uses
    that full run, so an element of a threadgroup the first run did not sample is judged."""
    n, tg = 32 * 150, 32
    d = narrow_sqrt(n=n)
    d.threads_per_threadgroup = (tg, 1, 1)
    m = load_kernel(ll(), "dx_narrow_sqrt")
    ran = {t[0] for t in diffexec.lean_run(air_file(m), d, "strict").tgs_run}
    assert len(ran) < 150
    hit, miss = min(ran), min(set(range(150)) - ran)
    v = np.frombuffer(diffexec.lean_run(air_file(m), d, "noapprox", tg_sample="all").views[2].data,
                      np.float32).copy()
    v[4 * tg * hit + 3] = np.nextafter(v[4 * tg * hit + 3], np.float32(np.inf))   # exact
    v[4 * tg * miss] *= 3                                                         # approx
    _fake_gpu(monkeypatch, d, "dx_narrow_sqrt", change={2: (0, v.tobytes())})
    r = diffexec.diff_dispatch(d, diffexec.DiffOptions(full_time=1e9), ll=ll())
    assert r.stats.get("full_rerun") and r.stats["approx_elems"] == 3 * n
    assert sorted((f.details["path"], f.tier, f.details["elements"][0]["offset"])
                  for f in r.findings) == [("approx", SUSPECT, 16 * tg * miss),
                                           ("exact", CONFIRMED, 16 * tg * hit + 12)]


@pytest.mark.toolchain
def test_approx_path_tolerance(monkeypatch):
    d = math_()
    x0 = np.frombuffer(d.buffers[1].data, np.float32)  # zeros; we patch outputs below
    m = load_kernel(ll(), "dx_math")
    base = diffexec.lean_run(air_file(m), d, "noapprox")
    v = np.frombuffer(base.views[1].data, np.float32).copy()
    # 1 ulp off: inside the tolerance
    near = v.copy()
    near[5] = np.nextafter(near[5], np.float32(np.inf))
    _fake_gpu(monkeypatch, d, "dx_math", change={1: (0, near.tobytes())})
    r = diffexec.diff_dispatch(d, diffexec.DiffOptions(), ll=ll())
    assert r.findings == [] and r.stats["approx_elems"] > 0
    # grossly wrong: SUSPECT on the approximate path
    far = v.copy()
    far[5] = far[5] * 3 + 7
    _fake_gpu(monkeypatch, d, "dx_math", change={1: (0, far.tobytes())})
    r = diffexec.diff_dispatch(d, diffexec.DiffOptions(), ll=ll())
    assert [(f.tier, f.details["path"]) for f in r.findings] == [(SUSPECT, "approx")]
    assert r.findings[0].details["elements"][0]["offset"] == 20
    del x0


@pytest.mark.toolchain
def test_approx_path_infinity_against_a_finite_value(monkeypatch):
    """An infinity counts as the largest finite value of its sign, which is still far from a
    finite expected value (and from the other infinity)."""
    d = math_()
    m = load_kernel(ll(), "dx_math")
    v = np.frombuffer(diffexec.lean_run(air_file(m), d, "noapprox").views[1].data, np.float32).copy()
    assert np.isfinite(v[5])
    for bad in (np.inf, -np.inf):
        w = v.copy()
        w[5] = bad
        _fake_gpu(monkeypatch, d, "dx_math", change={1: (0, w.tobytes())})
        r = diffexec.diff_dispatch(d, diffexec.DiffOptions(), ll=ll())
        assert [(f.tier, f.details["path"]) for f in r.findings] == [(SUSPECT, "approx")]
        assert r.findings[0].details["elements"][0]["offset"] == 20


@pytest.mark.toolchain
def test_sqrt_of_half_converted_to_float_is_approximate(monkeypatch):
    """fp32 precise sqrt / rsqrt / 1.0/x of float(half) are compared with a
    tolerance (the GPU is 1 ulp off on 27.6% of halfs); sqrt of a float stays exact."""
    d = narrow_sqrt(n=64)
    m = load_kernel(ll(), "dx_narrow_sqrt")
    state = np.frombuffer(diffexec.lean_run(air_file(m), d, "strict").views[2].state, np.uint8)
    state = state.reshape(-1, 4, 4)[:, :, 0]                # one byte per float element
    assert set(state[:, :3].ravel()) == {2} and set(state[:, 3]) == {1}
    v = np.frombuffer(diffexec.lean_run(air_file(m), d, "noapprox").views[2].data, np.float32)
    up = np.nextafter(v, np.float32(np.inf))
    near = v.copy()
    near[0::4] = up[0::4]                                   # 1 ulp on every sqrt(float(h))
    _fake_gpu(monkeypatch, d, "dx_narrow_sqrt", change={2: (0, near.tobytes())})
    r = diffexec.diff_dispatch(d, diffexec.DiffOptions(), ll=ll())
    assert r.findings == [] and r.stats["approx_elems"] > 0
    off = v.copy()
    off[3] = up[3]                                          # 1 ulp on sqrt(float): CONFIRMED
    _fake_gpu(monkeypatch, d, "dx_narrow_sqrt", change={2: (0, off.tobytes())})
    r = diffexec.diff_dispatch(d, diffexec.DiffOptions(), ll=ll())
    assert [(f.tier, f.details["elements"][0]["offset"]) for f in r.findings] == [(CONFIRMED, 12)]


@pytest.mark.toolchain
def test_half_of_min_with_inexact_constant_is_approximate(monkeypatch):
    """docs/apple-gpu.md 4.1: the GPU's half(min(c, x)) rounds an inexact c toward zero. With
    the measured GPU results diffexec reports nothing; a 1-ulp change of the exact-constant
    slot nearby stays CONFIRMED."""
    d = half_minmax()
    x = np.frombuffer(d.buffer(0).data, np.float32)
    m = load_kernel(ll(), "dx_half_minmax")
    o = np.frombuffer(diffexec.lean_run(air_file(m), d, "noapprox").views[1].data, np.float16).reshape(-1, 4)
    hw = _rtz_constants(o, x)
    assert (hw != o).sum() > 100
    _fake_gpu(monkeypatch, d, "dx_half_minmax", change={1: (0, hw.tobytes())})
    r = diffexec.diff_dispatch(d, diffexec.DiffOptions(), ll=ll())
    assert r.findings == [] and r.stats["approx_elems"] > 0
    k = int(np.argmax(x >= 2051))
    hw[k, 3] = np.nextafter(hw[k, 3], np.float16(0))
    _fake_gpu(monkeypatch, d, "dx_half_minmax", change={1: (0, hw.tobytes())})
    r = diffexec.diff_dispatch(d, diffexec.DiffOptions(), ll=ll())
    assert [(f.tier, f.details["elements"][0]["offset"]) for f in r.findings] == [(CONFIRMED, 8 * k + 6)]


@pytest.mark.toolchain
def test_half_of_min_with_inexact_constant_grounds_no_definite():
    """An index from half(min(2051.0f, x)) is 2050 on the GPU and 2052 (one past the end) in
    the interpreter: SUSPECT. half(min(2052.0f, x)) is out of bounds on both: DEFINITE."""
    from sem_ref import run_dispatch

    from airlean.dispatch import DEFINITE
    d = disp("dx_half_min_index", 1, 1, [buf(0, np.array([1e6], np.float32)),
                                         buf(1, np.zeros(2052, np.float32)),
                                         buf(2, np.zeros(2, np.float32))])
    r = run_dispatch(load_kernel(ll(), "dx_half_min_index"), d)
    assert [(f.kind, f.tier) for f in sorted(r.findings, key=lambda f: f.line)] == \
        [("oob-read", SUSPECT), ("oob-read", DEFINITE)]


# --------------------------------------------------------------------------- real GPU

def _gpu_or_skip():
    from conftest import metal_device
    if not metal_device():
        pytest.skip("no Metal device")


@pytest.mark.gpu
@pytest.mark.toolchain
@pytest.mark.parametrize("make", [int_mix, convert, arith, reduce_, math_],
                         ids=["int", "convert", "arith", "reduce", "math"])
def test_negative_real_gpu(make):
    _gpu_or_skip()
    d = make()
    r = diffexec.diff_dispatch(d, diffexec.DiffOptions(), ll=ll())
    assert r.status == "compared", r.reason
    assert r.findings == [], [f.message for f in r.findings]
    assert r.stats["exact_bytes"] + r.stats["approx_elems"] + r.stats["tainted_equal_bytes"] > 0


@pytest.mark.gpu
@pytest.mark.toolchain
def test_sqrt_of_half_converted_to_float_real_gpu():
    """float(half) sqrt on the GPU: the 1-ulp differences are there, and not reported."""
    _gpu_or_skip()
    from airlean.gpu.runner import run_on_gpu
    d = narrow_sqrt()
    g = run_on_gpu(d, code=ll(), isolate=False)
    assert g.status == "ok", g.error
    x = np.arange(0x3C00, 0x3C00 + 1024, dtype=np.uint16).view(np.float16).astype(np.float64)
    o = np.frombuffer(g.buffers_out[2], np.float32).reshape(-1, 4)
    assert (o[:, 3] == np.sqrt(x).astype(np.float32)).all()        # sqrt(float): CR
    assert (o[:, 0] != np.sqrt(x).astype(np.float32)).sum() > 100  # sqrt(float(h)): not CR
    r = diffexec.diff_dispatch(d, diffexec.DiffOptions(), ll=ll())
    assert r.status == "compared", r.reason
    assert r.findings == [], [f.message for f in r.findings]


@pytest.mark.gpu
@pytest.mark.toolchain
def test_half_of_min_with_inexact_constant_real_gpu():
    """docs/apple-gpu.md 4.1 on the GPU: the constant rounded toward zero, and not reported."""
    _gpu_or_skip()
    from airlean.gpu.runner import run_on_gpu
    d = half_minmax()
    x = np.frombuffer(d.buffer(0).data, np.float32)
    g = run_on_gpu(d, code=ll(), isolate=False)
    assert g.status == "ok", g.error
    o = np.frombuffer(g.buffers_out[1], np.float16).reshape(-1, 4)
    with np.errstate(over="ignore"):                       # |x| up to 70000: half inf
        rne = np.stack([np.minimum(np.float32(2051), x), np.where(x > np.float32(0.7), np.float32(0.7), x),
                        np.minimum(x, np.float32(-65501)), np.minimum(np.float32(2050), x)], 1).astype(np.float16)
    assert (o == _rtz_constants(rne, x)).all()
    r = diffexec.diff_dispatch(d, diffexec.DiffOptions(), ll=ll())
    assert r.status == "compared", r.reason
    assert r.findings == [], [f.message for f in r.findings]


FOLD_SRC = """#include <metal_stdlib>
using namespace metal;
constant uint FU [[function_constant(0)]];
constant float FN [[function_constant(1)]];
kernel void k(device const float* in [[buffer(0)]], device uint* o [[buffer(1)]],
              uint i [[thread_position_in_grid]]) {
  o[i] = %s;
}
"""
FOLD_FCS = {"0": {"type": "uint", "value": 0xFFFFFFFF},
            "1": {"type": "float", "raw": "AQDA/w==", "value": None}}      # 0xffc00001


@pytest.mark.gpu
@pytest.mark.toolchain
@pytest.mark.parametrize("expr, flags, exact", [
    # the sign of fma(-NaN constant, 2, x): kept by the compiler's folding, + in the interpreter
    ("as_type<uint>(fma(FN, 2.0f, in[i])) >> 31", (), lambda x: np.zeros_like(x, np.uint32)),
    # 0xFFFFFFFF / x through a function constant: the back end folds it like a literal
    ("FU / uint(in[i])", (), lambda x: (0xFFFFFFFF // x.astype(np.uint64)).astype(np.uint32)),
    # known-RS1 at -O0: half(min(2051, x)) is 2050 for x >= 2051 (RNE: 2052)
    ("as_type<ushort>(half(min(2051.0f, in[i])))", ("-O0",),
     lambda x: np.minimum(np.float32(2051), x).astype(np.float16).view(np.uint16).astype(np.uint32)),
], ids=["nan-sign", "udiv-function-constant", "rs1-O0"])
def test_folded_constant_deviations_real_gpu(expr, flags, exact, tmp_path):
    """The GPU differs from the exact model where the back end folds a function constant or a
    constant behind -O0 private variables, and stage D reports nothing CONFIRMED there."""
    _gpu_or_skip()
    from airlean.gpu.runner import run_on_gpu
    x = np.concatenate([np.arange(1, 17), np.linspace(2045, 2060, 16)]).astype(np.float32)
    code = str(compile_metal(text=FOLD_SRC % expr, out_dir=tmp_path, extra_flags=flags))
    d = disp("k", 32, 32, [buf(0, x), buf(1, np.zeros(32, np.uint32))])
    d.function_constants = FOLD_FCS
    g = run_on_gpu(d, code=code, isolate=False)
    assert g.status == "ok", g.error
    assert (np.frombuffer(g.buffers_out[1], np.uint32) != exact(x)).any()
    r = diffexec.diff_dispatch(d, diffexec.DiffOptions(), ll=code)
    assert r.status == "compared", r.reason
    assert [f.message for f in r.findings if f.tier == CONFIRMED] == []


@pytest.mark.toolchain
def test_bytes_before_binding_offset_without_snapshot_are_not_exact():
    """MLX g1_copy with stride -1 binds a 10-byte MTLBuffer at offset 8 and reads bytes 0-7,
    which the recorder did not capture (no data_before). The interpreter fills them with
    generated data; they must not be compared as exact."""
    src = BufferBinding(index=0, offset=8, length=2, alloc_length=10, buffer_id="src",
                        data=np.float16([0.5]).tobytes(), data_valid=True)
    d = disp("dx_neg_stride", 5, 4, [src, buf(1, np.zeros(8, np.float16))],
             [BytesBinding(2, np.int64(-1).tobytes())])
    m = load_kernel(ll(), "dx_neg_stride")
    r = diffexec.lean_run(air_file(m), d, "strict")
    st = list(r.views[1].state)
    assert st[0:2] == [1, 1]                 # element 0 comes from the snapshot
    assert set(st[2:10]) == {3}              # elements 1-4 come from unknown bytes


@pytest.mark.toolchain
def test_gpu_replay_applies_only_the_pointer_fixups_the_interpreter_applies():
    """The recorder lists every address-like 8-byte value as a pointer fixup. In a numeric
    holder (an MLX bool mask in gemv_t_outmask) it is data: the interpreter keeps it, so the
    GPU replay must keep it too, or the two sides run on different inputs."""
    d = disp("dx_neg_stride", 4, 4, [buf(0, np.zeros(16, np.float16)),
                                     buf(1, np.zeros(4, np.float16))],
             [BytesBinding(2, np.int64(1).tobytes())])
    d.pointer_fixups = [{"in": "buffer", "index": 0, "offset": 8, "target": "t",
                         "target_offset": 0},
                        {"in": "bytes", "index": 2, "offset": 0, "target": "t",
                         "target_offset": 0}]
    m = load_kernel(ll(), "dx_neg_stride")
    g = diffexec.gpu_view_of_dispatch(d, air_file(m))
    assert [f["index"] for f in g.pointer_fixups] == [2]     # `constant long&` may hold one
    assert len(d.pointer_fixups) == 2                         # the recording is not modified


# --------------------------------------------------------------------------- misaligned loads
# docs/apple-gpu.md 3.4: a vector load whose elements are aligned but whose vector is not (a
# half4 at +2) gives the per-element value when compiled alone, but consecutive such loads are
# merged by Apple's back end and the merged load reads from the address rounded down to 4 bytes.

MIS_N = 16
MIS_BASE = (np.arange(16 * MIS_N + 32) % 7 + 1).astype(np.float16) * np.float16(1.5) \
    - np.arange(16 * MIS_N + 32).astype(np.float16) * np.float16(0.25)


def mis(kernel, off):
    out = {"dx_mis_unrolled": 16 * MIS_N, "dx_mis_single": 4 * MIS_N, "dx_mis_dot": MIS_N}[kernel]
    bb = [buf(0, MIS_BASE), buf(2, np.zeros(out, np.float32))]
    if kernel == "dx_mis_dot":
        bb.append(buf(3, (np.arange(16) % 5 + 1).astype(np.float32)))
    return disp(kernel, MIS_N, MIS_N, bb, [BytesBinding(1, np.uint32(off).tobytes())])


def _fake_outs(monkeypatch, outs):
    from airlean.gpu.runner import GpuResult

    def fake(d_, code, n, opts):
        return [GpuResult(buffers_out={i: bytes(b) for i, b in outs.items()})
                for _ in range(max(1, n))], None
    monkeypatch.setattr(diffexec, "_gpu_runs", fake)


@pytest.mark.toolchain
def test_element_aligned_misaligned_load_gives_the_per_element_value():
    m = load_kernel(ll(), "dx_mis_unrolled")
    r = diffexec.lean_run(air_file(m), mis("dx_mis_unrolled", 2), "strict")
    assert any(f.kind == "misaligned" and f.tier == SUSPECT
               and f.details.get("element_aligned") == 2 for f in r.findings)
    v = r.views[2]
    assert set(v.state) == {1}                       # exact, not tainted
    raw = MIS_BASE.tobytes()[2:2 + 2 * 16 * MIS_N]
    want = np.frombuffer(raw, np.float16).astype(np.float32)
    assert np.array_equal(np.frombuffer(v.data, np.float32), want)
    # the rounding model reads +0 for the load at +2
    x = diffexec.lean_run(air_file(m), mis("dx_mis_unrolled", 2), "strict", misaligned_round=4)
    assert x.rounded > 0
    want4 = np.frombuffer(MIS_BASE.tobytes()[:8], np.float16).astype(np.float32)
    assert np.array_equal(np.frombuffer(x.views[2].data, np.float32)[:4], want4)


@pytest.mark.toolchain
@pytest.mark.parametrize("kernel", ["dx_mis_unrolled", "dx_mis_dot"])
def test_misaligned_model_match_confirms(monkeypatch, kernel):
    """Fake GPU = the rounded-to-4 model's output: CONFIRMED misaligned (observed) and
    CONFIRMED gpu-interp-mismatch."""
    d = mis(kernel, 2)
    m = load_kernel(ll(), kernel)
    x = diffexec.lean_run(air_file(m), d, "noapprox", tg_sample="all", misaligned_round=4)
    _fake_outs(monkeypatch, {i: v.data for i, v in x.views.items()})
    r = diffexec.diff_dispatch(d, diffexec.DiffOptions(shipped_check=False), ll=ll())
    assert [(f.kind, f.tier) for f in r.findings] == \
        [("misaligned", CONFIRMED), (diffexec.KIND, CONFIRMED)]
    assert r.findings[0].details["observed"] is True and r.findings[0].details["round_to"] == 4
    assert r.stats["misaligned_model"] == 4


@pytest.mark.toolchain
def test_misaligned_without_model_match_stays_suspect(monkeypatch):
    """A GPU result that no rounding model explains on every element stays SUSPECT: the
    per-element result with one element changed, and the model's result with one element
    changed."""
    d = mis("dx_mis_unrolled", 2)
    m = load_kernel(ll(), "dx_mis_unrolled")
    for R in (0, 4):
        x = diffexec.lean_run(air_file(m), d, "noapprox", tg_sample="all", misaligned_round=R)
        o = bytearray(x.views[2].data)
        o[40:44] = np.float32(1234.5).tobytes()
        _fake_outs(monkeypatch, {0: x.views[0].data, 2: bytes(o)})
        r = diffexec.diff_dispatch(d, diffexec.DiffOptions(shipped_check=False), ll=ll())
        assert [(f.kind, f.tier) for f in r.findings] == [(diffexec.KIND, SUSPECT)], R
        assert r.stats["misaligned_model"] == "no match"


@pytest.mark.gpu
@pytest.mark.toolchain
def test_misaligned_unrolled_half4_real_gpu():
    """Unrolled half4 loads at +2: CONFIRMED where the back end merges them (M4 Pro, macOS
    27.2); at +4 (merged loads are right) and a single half4 at +2 nothing is CONFIRMED."""
    _gpu_or_skip()
    r = diffexec.diff_dispatch(mis("dx_mis_unrolled", 2), diffexec.DiffOptions(), ll=ll())
    if not r.findings:
        pytest.skip("this GPU compiler does not merge the misaligned loads")
    assert [(f.kind, f.tier) for f in r.findings] == \
        [("misaligned", CONFIRMED), (diffexec.KIND, CONFIRMED)]
    assert r.stats["misaligned_model"] == 4
    for d in (mis("dx_mis_unrolled", 4), mis("dx_mis_single", 2), mis("dx_mis_single", 6)):
        r = diffexec.diff_dispatch(d, diffexec.DiffOptions(), ll=ll())
        assert r.status == "compared" and r.stats["exact_bytes"] > 0
        assert not [f for f in r.findings if f.tier == CONFIRMED], [f.message for f in r.findings]
