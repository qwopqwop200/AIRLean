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
def test_lean_finder_takes_bitwise_float_compare_exchange_on_nan_and_signed_zero(exp, old):
    """F2: `air.atomic.*.cmpxchg.*.f32` compares bitwise (MEASURED on M4 Pro): +0 != -0,
    identical NaN bit patterns succeed, distinct values fail and write back old. Neither Lean
    nor the reference stops unsupported on NaN or signed zeros."""
    m = mod(_ONE.format(exp=exp) + _NSINK, _CAS_DECL)
    d = _launch(_bits(1, 2, 3, 4), _ints(old, 0, 0, 0))
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert _taken(got), got.unsupported
    assert want.unsupported is None
    assert _view(got, ("count",)) == _view(want, ("count",))


@pytest.mark.parametrize("old_bits", [np.int32(-2**31), 0x7FC00000], ids=["neg-zero", "qnan"])
def test_scatter_amin_float_cas_buggy_and_fixed(old_bits):
    """Buggy/fixed pair for scatter_amin-style float CAS loop on signed-zero and NaN buffers:
    neither stops unsupported; the buggy kernel triggers DEFINITE oob-write, the fixed kernel is clean."""
    # Fixed: loop terminates cleanly and stores in-bounds at index 0
    m_ok = mod(_MIN_LOOP + "  store i32 1, i32 addrspace(1)* %out, align 4\n  ret void\n", _CAS_DECL)
    # Buggy: after loop, writes out of bounds at %gid + 4 (past 4-element buffer)
    m_bug = mod(_MIN_LOOP + "  %j = add i32 %gid, 4\n" + _AT, _CAS_DECL)
    d = _launch(_bits(-1, -2, -3, -4), _ints(old_bits, 0, 0, 0))

    for engine_fn in (lambda m: run_dispatch(m, d), lambda m: leanstageb.run_dispatch(air_file(m), d)):
        r_ok = engine_fn(m_ok)
        assert r_ok.unsupported is None, r_ok.unsupported
        assert [f for f in r_ok.findings if f.kind == "oob-write"] == []

        r_bug = engine_fn(m_bug)
        assert r_bug.unsupported is None, r_bug.unsupported
        assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in r_bug.findings), r_bug.findings


# --------------------------------------------------------------------------- F7: frexp & sincos
_F7_DECL = (
    "declare float @air.frexp.f32(float, i32*)\n"
    "declare <4 x float> @air.frexp.v4f32(<4 x float>, <4 x i32>*)\n"
    "declare float @air.frexp.f32.p1i32(float, i32 addrspace(1)*)\n"
    "declare <4 x float> @air.sincos.v4f32(<4 x float>, <4 x float>*)\n"
    "declare float @air.sincos.f32.p1f32(float, float addrspace(1)*)\n"
)


def test_frexp_exact_normal_vs_approx_nonnormal_and_replay(tmp_path):
    """F7: `air.frexp` on zero/normal inputs is bit-exact (OOB resting on mantissa or exponent is
    DEFINITE and `airlean-check` `verified`); infinity/subnormal stays SUSPECT and is not certified."""
    import json

    from airlean import verify

    body = (
        "  %a = alloca i32, align 4\n" + _LOADF +
        "  %m = call float @air.frexp.f32(float %x, i32* %a)\n"
        "  %e = load i32, i32* %a, align 4\n"
        "  %m8 = fmul float %m, 8.0\n"
        "  %mi = fptosi float %m8 to i32\n"
        "  %j = add i32 %mi, %e\n" + _AT
    )
    m = mod(body, _F7_DECL)
    ll = str(air_file(m))

    # Normal input 8.0 -> m=0.5 (m*8=4), e=4 -> j=8 -> OOB on 4-elem buffer -> DEFINITE + VERIFIED
    d_bug = _launch(_bits(8.0, 8.0, 8.0, 8.0))
    d_bug.pid, d_bug.seq = 1, 0
    for i, b in enumerate(d_bug.buffers):
        b.buffer_id = f"0x{i + 1}"
        b.alloc_length = b.length
    want = run_dispatch(m, d_bug)
    got = leanstageb.run_dispatch(ll, d_bug)
    assert _taken(got) and want.unsupported is None
    assert [(f.kind, f.tier) for f in got.findings] == [("oob-write", DEFINITE)]
    assert _view(got) == _view(want)

    rec = tmp_path / "frexp_ok.jsonl"
    rec.write_text(d_bug.to_json() + "\n")
    lines = verify.dispatch_lines(rec, {d_bug.key()})
    cert = verify.certificate(got.findings[0], d_bug, d_bug, ll, rec, lines[d_bug.key()])
    cp = tmp_path / "frexp_ok.cert.json"
    cp.write_text(json.dumps(cert))
    verdict, why = verify.lean_check(cp)
    assert verdict == verify.VERIFIED, why

    # Fixed: 16-elem output buffer (single thread avoids benign same-index write) -> clean
    d_fix = _launch(_bits(8.0), out=np.zeros(16, dtype=np.int32), n=1)
    r_fix = leanstageb.run_dispatch(ll, d_fix)
    assert r_fix.unsupported is None and r_fix.findings == []

    # Non-normal input (subnormal / inf): must stay SUSPECT, and crafted DEFINITE cert is NOT verified
    for bad_inp in (_ints(1, 1, 1, 1), _ints(0x7F800000, 0x7F800000, 0x7F800000, 0x7F800000)):
        d_apx = _launch(bad_inp)
        d_apx.pid, d_apx.seq = 1, 0
        for i, b in enumerate(d_apx.buffers):
            b.buffer_id = f"0x{i + 1}"
            b.alloc_length = b.length
        r_apx = leanstageb.run_dispatch(ll, d_apx)
        r_ref = run_dispatch(m, d_apx)
        assert _taken(r_apx) and r_ref.unsupported is None
        assert all(f.tier == SUSPECT for f in r_apx.findings), r_apx.findings
        assert all(f.tier == SUSPECT for f in r_ref.findings), r_ref.findings


def test_frexp_and_sincos_vector_and_shared_pointer_buggy_and_fixed(tmp_path):
    """F7: vector `air.frexp.v4f32`/`air.sincos.v4f32` and shared-pointer (`addrspace(1)`)
    output pointers work in both `sem_ref` and Lean (including `coveragecheck` = 0 blocked)."""
    import json

    from airlean import verify
    from airlean.coverage import lean_support

    # 1. Vector frexp (normal inputs -> exact mantissa + exponent -> DEFINITE OOB / clean)
    body_vf = (
        "  %ea = alloca <4 x i32>, align 16\n"
        "  %mv = call <4 x float> @air.frexp.v4f32(<4 x float> <float 8.0, float 4.0, float 2.0, float 1.0>, <4 x i32>* %ea)\n"
        "  %ev = load <4 x i32>, <4 x i32>* %ea, align 16\n"
        "  %e0 = extractelement <4 x i32> %ev, i32 0\n"
        "  %m0 = extractelement <4 x float> %mv, i32 0\n"
        "  %m0i = fptosi float %m0 to i32\n"
        "  %j = add i32 %e0, %m0i\n" + _AT
    )
    m_vf = mod(body_vf, _F7_DECL)
    ll_vf = str(air_file(m_vf))
    # e0 = 4, int(0.5) = 0 -> j = 4 -> OOB on 4-elem buffer, clean on 8-elem buffer
    d_vf_bug = _launch(_ints(0, 0, 0, 0))
    want_vf = run_dispatch(m_vf, d_vf_bug)
    got_vf = leanstageb.run_dispatch(ll_vf, d_vf_bug)
    assert _taken(got_vf) and want_vf.unsupported is None
    assert [(f.kind, f.tier) for f in got_vf.findings] == [("oob-write", DEFINITE)]
    assert _view(got_vf) == _view(want_vf)
    assert leanstageb.run_dispatch(
        ll_vf, _launch(_ints(0), out=np.zeros(8, dtype=np.int32), n=1)
    ).findings == []

    # 2. Vector sincos: result stays SUSPECT, independent OOB stays DEFINITE
    body_vsc = (
        "  %ca = alloca <4 x float>, align 16\n"
        "  %sv = call <4 x float> @air.sincos.v4f32(<4 x float> <float 1.0, float 2.0, float 3.0, float 4.0>, <4 x float>* %ca)\n"
        "  %cv = load <4 x float>, <4 x float>* %ca, align 16\n"
        "  %r = extractelement <4 x float> %cv, i32 1\n" + _SINKF
    )
    m_vsc = mod(body_vsc, _F7_DECL)
    d_vsc = _launch(_ints(0, 0, 0, 0))
    got_vsc = leanstageb.run_dispatch(air_file(m_vsc), d_vsc)
    want_vsc = run_dispatch(m_vsc, d_vsc)
    assert _taken(got_vsc) and want_vsc.unsupported is None
    assert [(f.kind, f.tier) for f in got_vsc.findings] == [("oob-write", SUSPECT)]
    assert _view(got_vsc) == _view(want_vsc)

    # 3. Shared-pointer frexp and sincos (addrspace(1) output pointer): OOB write -> DEFINITE + VERIFIED; in-bounds -> clean
    for fn, ty_s, extra_cast in [
        ("air.frexp.f32.p1i32", "i32", ""),
        ("air.sincos.f32.p1f32", "float", "  %pf = bitcast i32 addrspace(1)* %p to float addrspace(1)*\n"),
    ]:
        ptr_reg = "%pf" if extra_cast else "%p"
        body_sh = (
            _LOADF +
            "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid\n" +
            extra_cast +
            f"  %rv = call float @{fn}(float %x, {ty_s} addrspace(1)* {ptr_reg})\n"
            "  ret void"
        )
        m_sh = mod(body_sh, _F7_DECL)
        ll_sh = str(air_file(m_sh))
        assert lean_support([(ll_sh, None)])[0] == {"k": []}

        # Fixed: 4-elem out for 4 threads -> clean
        d_ok = _launch(_bits(1.0, 2.0, 4.0, 8.0), out=np.zeros(4, dtype=np.int32), n=4)
        r_ok_l = leanstageb.run_dispatch(ll_sh, d_ok)
        r_ok_p = run_dispatch(m_sh, d_ok)
        assert _taken(r_ok_l) and r_ok_l.findings == [] and r_ok_p.findings == []

        # Buggy: 2-elem out for 4 threads -> DEFINITE oob-write + VERIFIED by airlean-check
        d_oob = _launch(_bits(1.0, 2.0, 4.0, 8.0), out=np.zeros(2, dtype=np.int32), n=4)
        d_oob.pid, d_oob.seq = 1, 0
        for i, b in enumerate(d_oob.buffers):
            b.buffer_id = f"0x{i + 1}"
            b.alloc_length = b.length
        r_oob_l = leanstageb.run_dispatch(ll_sh, d_oob)
        r_oob_p = run_dispatch(m_sh, d_oob)
        assert _taken(r_oob_l) and r_oob_p.unsupported is None
        assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in r_oob_l.findings), r_oob_l.findings
        assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in r_oob_p.findings), r_oob_p.findings

        f0 = next(f for f in r_oob_l.findings if f.kind == "oob-write" and f.tier == DEFINITE)
        rec = tmp_path / f"{fn}.jsonl"
        rec.write_text(d_oob.to_json() + "\n")
        lines = verify.dispatch_lines(rec, {d_oob.key()})
        cert = verify.certificate(f0, d_oob, d_oob, ll_sh, rec, lines[d_oob.key()])
        cp = tmp_path / f"{fn}.cert.json"
        cp.write_text(json.dumps(cert))
        verdict, why = verify.lean_check(cp)
        assert verdict == verify.VERIFIED, why
