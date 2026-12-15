"""Stage B's Lean finder takes `air.sincos` and the float `air.atomic` compare-exchange as the
interpreter (sem_ref, the test reference) runs them: the same findings, message, address
and details. A float compare-exchange whose old value is a NaN, or whose old and expected
values are zeros of different signs (where the interpreter's float equality and the GPU's
bitwise comparison differ), is not taken. Needs `lake` (marker lean)."""
from __future__ import annotations

import numpy as np
import pytest

from airlean import leanstageb
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from air_ref import air_file
from sem_ref import SemOptions, run_dispatch
from test_sem_ir import mod

pytestmark = pytest.mark.lean


@pytest.fixture(scope="module", autouse=True)
def built():
    leanstageb.ready()


def _launch(inp, out=None, n=4):
    out = np.zeros(n, dtype=np.int32) if out is None else out
    bufs = [BufferBinding(0, out.nbytes, data=out.tobytes(), data_valid=True),
            BufferBinding(1, inp.nbytes, data=inp.tobytes(), data_valid=True)]
    return Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1),
                    threads_per_threadgroup=(n, 1, 1), buffers=bufs)


def _view(r, skip=("count",)):
    return [(f.kind, f.tier, f.line, f.thread, f.other_thread, f.address, f.message,
             {k: v for k, v in f.details.items() if k not in skip}) for f in r.findings]


def _taken(got) -> bool:
    """Did the Lean finder run the launch (not "not taken")?"""
    return not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN)


def _ints(*v):
    return np.array(v, dtype=np.int64).astype(np.int32)


def _bits(*f):
    return np.array(f, dtype=np.float32).view(np.int32)


_LOADF = ("  %q = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid\n"
          "  %xi = load i32, i32 addrspace(1)* %q, align 4\n  %x = bitcast i32 %xi to float\n")
_AT = ("  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %j\n"
       "  store i32 1, i32 addrspace(1)* %p, align 4\n  ret void")
_SINKF = "  %b = bitcast float %r to i32\n  %j = add i32 %b, 4\n" + _AT

# --------------------------------------------------------------------------- air.sincos
_SC_DECL = ("declare float @air.sincos.f32(float, float*)\n"
            "declare float @air.fast_sincos.f32(float, float*)\n"
            "declare half @air.sincos.f16(half, half*)\n")
_SC = "  %a = alloca float, align 4\n" + _LOADF + \
    "  %s = call float @air.{fn}.f32(float %x, float* %a)\n  %c = load float, float* %a, align 4\n"
_SC_HALF = "  %a = alloca half, align 2\n" + _LOADF + \
    "  %hx = fptrunc float %x to half\n  %hs = call half @air.sincos.f16(half %hx, half* %a)\n" \
    "  %hc = load half, half* %a, align 2\n"

_SINCOS = {
    # the value returned and the one stored, both approximate (SUSPECT)
    "sin": (_SC.format(fn="sincos") + "  %r = fadd float %s, 0.0\n" + _SINKF, _bits(1, 2, 3, 4), False, SUSPECT),
    "cos": (_SC.format(fn="sincos") + "  %r = fadd float %c, 0.0\n" + _SINKF, _bits(1, 2, 3, 4), False, SUSPECT),
    "fast_cos": (_SC.format(fn="fast_sincos") + "  %r = fadd float %c, 0.0\n" + _SINKF,
                 _bits(0.5, -2, 30, 1e6), False, SUSPECT),
    "cos_ftz": (_SC.format(fn="sincos") + "  %r = fadd float %c, 0.0\n" + _SINKF, _ints(5, 6, 7, 8), True, SUSPECT),
    "cos_half": (_SC_HALF + "  %r = fpext half %hc to float\n" + _SINKF, _bits(1, 2, 3, 4), False, SUSPECT),
    # what does not depend on them stays DEFINITE
    "beside": (_SC.format(fn="sincos") + "  %j = add i32 %gid, 4\n" + _AT, _bits(1, 2, 3, 4), False, DEFINITE),
}


@pytest.mark.parametrize("name", list(_SINCOS))
def test_lean_finder_takes_sincos_as_the_interpreter(name):
    """`air.sincos(x, T* c)` returns sin(x) and stores cos(x) through `c`, both the accuracy
    model of sin and cos (`intrinsics._sincos`)."""
    body, inp, ftz, tier = _SINCOS[name]
    m, d = mod(body, _SC_DECL), _launch(inp)
    opt = SemOptions(ftz=True) if ftz else None
    want = run_dispatch(m, d, options=opt)
    got = leanstageb.run_dispatch(air_file(m), d, options=opt)
    assert _taken(got), (got.unsupported)
    assert [(f.kind, f.tier) for f in want.findings] == [("oob-write", tier)]
    assert _view(got) == _view(want)


# --------------------------------------------------------------------------- float cmpxchg
_CAS_DECL = ("declare float @air.atomic.global.load.f32(float addrspace(1)*, i32, i32, i1)\n"
             "declare float @air.atomic.global.cmpxchg.weak.f32(float addrspace(1)*, float*, float, "
             "i32, i32, i32, i1)\n"
             "declare float @air.fmin.f32(float, float)\n")
_SLOT = "  %o = bitcast i32 addrspace(1)* %out to float addrspace(1)*\n"
# PyTorch's atomic min of a float (index_reduce amin): a compare-exchange loop
_MIN_LOOP = ("entry:\n  %a = alloca float, align 4\n" + _LOADF + _SLOT +
             "  %cur = call float @air.atomic.global.load.f32(float addrspace(1)* %o, i32 0, i32 2, i1 true)\n"
             "  br label %loop\nloop:\n"
             "  %e = phi float [ %cur, %entry ], [ %nx, %loop ]\n"
             "  %m = call float @air.fmin.f32(float %e, float %x)\n"
             "  store float %e, float* %a, align 4\n"
             "  %r = call float @air.atomic.global.cmpxchg.weak.f32(float addrspace(1)* %o, float* %a, "
             "float %m, i32 0, i32 0, i32 2, i1 true)\n"
             "  %eq = fcmp ueq float %e, %r\n  %nx = load float, float* %a, align 4\n"
             "  br i1 %eq, label %done, label %loop\ndone:\n")
# one compare-exchange with the expected value `{exp}`; `%n` is the expected value after it
_ONE = ("  %a = alloca float, align 4\n" + _LOADF + _SLOT +
        "  store float {exp}, float* %a, align 4\n"
        "  %r = call float @air.atomic.global.cmpxchg.weak.f32(float addrspace(1)* %o, float* %a, "
        "float %x, i32 0, i32 0, i32 2, i1 true)\n  %n = load float, float* %a, align 4\n")
_NSINK = "  %nb = bitcast float %n to i32\n  %j = add i32 %nb, %gid\n  %j2 = add i32 %j, 4\n" + \
    _AT.replace("%j\n", "%j2\n")

_CAS = {
    # (taint_fallback: past the loop's tainted branch the finder taints everything, the
    # interpreter the allocations the loop writes; the integer loop does so too)
    "min_loop": (_MIN_LOOP + _SINKF, _bits(-1, -2, -3, -4), None),
    "min_loop_beside": (_MIN_LOOP + "  %j = add i32 %gid, 4\n" + _AT, _bits(-1, -2, -3, -4), None),
    # the old value differs: it is written back to the expected value
    "fails": (_ONE.format(exp="5.0") + _NSINK, _bits(1, 2, 3, 4), None),
    "fails_result": (_ONE.format(exp="5.0") + _SINKF, _bits(1, 2, 3, 4), None),
    "succeeds": (_ONE.format(exp="0.0") + _NSINK, _bits(1, 2, 3, 4), None),
    "succeeds_denormal": (_ONE.format(exp="0x36A0000000000000") + _NSINK, _bits(1, 2, 3, 4),
                          _ints(1, 0, 0, 0)),
}


@pytest.mark.parametrize("name", list(_CAS))
def test_lean_finder_takes_a_float_compare_exchange_as_the_interpreter(name):
    """`air.atomic.*.cmpxchg.*.f32`: the old value against the expected one, on failure the old
    value written back to the expected value (`intrinsics._air_atomic`)."""
    body, inp, out = _CAS[name]
    m, d = mod(body, _CAS_DECL), _launch(inp, out)
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert _taken(got), (got.unsupported)
    assert want.findings and want.unsupported is None
    skip = ("count", "taint_fallback") if name == "min_loop" else ("count",)
    assert _view(got, skip) == _view(want, skip)


@pytest.mark.parametrize("exp,old", [("-0.0", 0), ("0.0", np.int32(-2**31)),
                                     ("0x7FF8000000000000", 0x7FC00000),
                                     ("1.0", 0x7FC00000)],
                         ids=["minus-zero-expected", "minus-zero-old", "nan-both", "nan-old"])
def test_lean_finder_does_not_take_a_float_compare_exchange_the_gpu_decides_otherwise(exp, old):
    """The interpreter compares floats (+0 equals -0, a NaN equals nothing); the GPU compares
    bits. Where that can differ, or the old value is a NaN, the finder does not take the
    launch."""
    m = mod(_ONE.format(exp=exp) + _NSINK, _CAS_DECL)
    d = _launch(_bits(1, 2, 3, 4), _ints(old, 0, 0, 0))
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not _taken(got)
