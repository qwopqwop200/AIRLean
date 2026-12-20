"""Lean stage B finder (`airlean.leanstageb`) on small handwritten AIR snippets
(precise poison and taint semantics)."""
from __future__ import annotations

import numpy as np
import pytest
from air_ref import air_file
from air_ref.parse import parse_module

from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.engine.runopts import SemOptions
from airlean.lean import stageb as leanstageb


def _exec(m, d, **kw):
    return leanstageb.run_dispatch(air_file(m), d, **kw)

DL = ('target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-'
      'f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-'
      'v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"\n'
      'target triple = "air64_v29-apple-macosx27.2.0"\n')

# kernel @k(i32 addrspace(1)* out [[buffer(0)]], i32 addrspace(1)* in [[buffer(1)]],
#           i32 gid [[thread_position_in_grid]])
HDR = "define void @k(i32 addrspace(1)* %out, i32 addrspace(1)* %in, i32 %gid) {\n"
MD = """
!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"in"}
!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
"""
DECLS = """
declare void @llvm.memcpy.p0i8.p0i8.i64(i8*, i8*, i64, i1)
declare void @llvm.lifetime.start.p0i8(i64, i8*)
declare void @llvm.lifetime.end.p0i8(i64, i8*)
declare void @llvm.assume(i1)
declare void @air.wg.barrier(i32, i32, i32)
"""


def mod(body, extra=""):
    return parse_module(DL + HDR + body + "\n}\n" + extra + DECLS + MD, "t.ll")


def run(body, n=4, inp=None, extra="", **kw):
    inp = np.arange(n, dtype=np.int32) if inp is None else inp
    bufs = [BufferBinding(0, 4 * n, data=bytes(4 * n), data_valid=True)]
    if inp is not False:
        bufs.append(BufferBinding(1, inp.nbytes, data=inp.tobytes(), data_valid=True))
    else:
        bufs.append(BufferBinding(1, 4 * n, data=None))
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1),
                 threads_per_threadgroup=(n, 1, 1), buffers=bufs)
    r = _exec(mod(body, extra), d, **kw)
    assert r.unsupported is None, r.unsupported
    return r


def kinds(r, tier=DEFINITE):
    return sorted({f.kind for f in r.findings if f.tier == tier})


def out(r):
    return np.frombuffer(r.buffers_out[0], np.int32)


STORE = """  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %p, align 4
  ret void"""


def test_unused_poison_is_not_reported():
    r = run("  %x = add nsw i32 %gid, 2147483647\n  %v = add i32 %gid, 1\n" + STORE)
    assert r.findings == []
    if r.buffers_out:
        assert list(out(r)) == [1, 2, 3, 4]


def test_gc_gen0_threshold_raised_only_while_running(monkeypatch):
    """Machine.run raises the young-generation GC threshold for the run, then restores it."""
    import gc

    from sem_ref import machine, run_dispatch
    seen = []
    inner = machine.Machine._run

    def spy(self, tg_sample):
        seen.append(gc.get_threshold())
        return inner(self, tg_sample)
    monkeypatch.setattr(machine.Machine, "_run", spy)
    old = gc.get_threshold()
    try:
        gc.set_threshold(700, 10, 10)
        d = Dispatch(kernel="k", dispatch_kind="threads", grid=(4, 1, 1),
                     threads_per_threadgroup=(4, 1, 1),
                     buffers=[BufferBinding(0, 16, data=bytes(16), data_valid=True),
                              BufferBinding(1, 16, data=np.arange(4, dtype=np.int32).tobytes(), data_valid=True)])
        run_dispatch(mod("  %v = add i32 %gid, 1\n" + STORE), d)
        assert seen == [(machine.GC_GEN0, 10, 10)]
        assert gc.get_threshold() == (700, 10, 10)
    finally:
        gc.set_threshold(*old)


def test_poison_stored_is_reported():
    # Overflowing data that is only stored wraps on hardware: reported, but as SUSPECT.
    r = run("  %v = add nsw i32 %gid, 2147483647\n" + STORE)
    assert kinds(r) == [] and kinds(r, "suspect") == ["int-overflow"]
    f = r.findings[0]
    assert f.line == 2 + DL.count("\n") and f.details["count"] == 3


def test_select_does_not_propagate_unchosen_poison():
    r = run("  %x = add nsw i32 %gid, 2147483647\n  %c = icmp eq i32 %gid, 100\n"
            "  %v = select i1 %c, i32 %x, i32 7\n" + STORE)
    assert r.findings == []


def test_freeze_stops_poison():
    r = run("  %x = add nsw i32 %gid, 2147483647\n  %v = freeze i32 %x\n" + STORE)
    assert kinds(r) == []


def test_shift_too_large_used_as_address():
    r = run("  %s = shl i32 1, %gid\n  %t = add i32 %gid, 30\n  %q = shl i32 1, %t\n"
            "  %i = and i32 %q, 3\n  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i\n"
            "  store i32 1, i32 addrspace(1)* %p, align 4\n  ret void")
    assert kinds(r) == ["int-overflow"]


def test_sdiv_int_min():
    r = run("  %c = icmp eq i32 %gid, 3\n  %d = select i1 %c, i32 -1, i32 1\n"
            "  %v = sdiv i32 -2147483648, %d\n" + STORE)
    assert kinds(r) == ["div-by-zero"]


def test_uninit_alloca_padding_copy_is_clean():
    body = """  %a = alloca { i8, i32 }, align 4
  %b = alloca { i8, i32 }, align 4
  %a8 = bitcast { i8, i32 }* %a to i8*
  %b8 = bitcast { i8, i32 }* %b to i8*
  call void @llvm.lifetime.start.p0i8(i64 8, i8* %a8)
  %f0 = getelementptr inbounds { i8, i32 }, { i8, i32 }* %a, i64 0, i32 0
  store i8 1, i8* %f0, align 4
  %f1 = getelementptr inbounds { i8, i32 }, { i8, i32 }* %a, i64 0, i32 1
  store i32 %gid, i32* %f1, align 4
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* %b8, i8* %a8, i64 8, i1 false)
  %g1 = getelementptr inbounds { i8, i32 }, { i8, i32 }* %b, i64 0, i32 1
  %v = load i32, i32* %g1, align 4
""" + STORE
    r = run(body)
    assert r.findings == []
    if r.buffers_out:
        assert list(out(r)) == [0, 1, 2, 3]


def test_uninit_alloca_value_stored():
    body = """  %a = alloca [4 x i32], align 4
  %e = getelementptr inbounds [4 x i32], [4 x i32]* %a, i64 0, i64 1
  store i32 5, i32* %e, align 4
  %idx = and i32 %gid, 1
  %e2 = getelementptr inbounds [4 x i32], [4 x i32]* %a, i64 0, i32 %idx
  %v = load i32, i32* %e2, align 4
""" + STORE
    r = run(body)
    assert kinds(r) == ["uninit-read"]


PART_INIT = """  %a = alloca i64, align 8
  %a8 = bitcast i64* %a to i8*
  call void @llvm.lifetime.start.p0i8(i64 8, i8* %a8)
  %lo = bitcast i64* %a to i32*
  store i32 %gid, i32* %lo, align 8
  %w = load i64, i64* %a, align 8
"""
PART_USE = """  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""


@pytest.mark.parametrize("op", ["%i = trunc i64 %w to i32",
                                "%m = and i64 %w, 3\n  %i = trunc i64 %m to i32",
                                "%i0 = trunc i64 %w to i40\n  %i = trunc i40 %i0 to i32",
                                "%v = bitcast i64 %w to <2 x i32>\n"
                                "  %i = extractelement <2 x i32> %v, i32 0"])
def test_partially_initialised_integer_narrowed_to_its_initialised_bytes(op):
    """Only the low 4 bytes of the i64 were stored: their bits are defined (LLVM merges
    struct fields into such wide loads), so no uninit-read."""
    r = run(PART_INIT + "  " + op + "\n" + PART_USE)
    assert r.findings == []


@pytest.mark.parametrize("op", ["%s = lshr i64 %w, 24\n  %i = trunc i64 %s to i32",
                                "%m = and i64 %w, 4294967296\n  %s = lshr i64 %m, 1\n"
                                "  %i = trunc i64 %s to i32",
                                "%v = bitcast i64 %w to <2 x i32>\n"
                                "  %i = extractelement <2 x i32> %v, i32 1"])
def test_partially_initialised_integer_keeping_an_uninit_byte_reports(op):
    r = run(PART_INIT + "  " + op + "\n" + PART_USE)
    assert kinds(r) == ["uninit-read"]


@pytest.mark.parametrize("shift", ["lshr", "ashr"])
def test_partially_initialised_integer_shifted_to_its_initialised_bytes(shift):
    body = PART_INIT.replace("store i32 %gid, i32* %lo, align 8", """%hi = getelementptr inbounds i32, i32* %lo, i64 1
  store i32 %gid, i32* %hi, align 4""")
    r = run(body + f"  %s = {shift} i64 %w, 32\n  %i = trunc i64 %s to i32\n" + PART_USE)
    assert r.findings == []


def test_partially_initialised_integer_keeps_the_taint_of_its_bytes():
    body = PART_INIT.replace("store i32 %gid", """%ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %ip, align 4
  %x1 = add i32 %x, 100
  store i32 %x1""")
    r = run(body + "  %i = trunc i64 %w to i32\n" + PART_USE, inp=False)
    assert kinds(r) == [] and kinds(r, SUSPECT) == ["oob-write"]


def test_dead_alloca_access():
    body = """  %a = alloca i32, align 4
  %a8 = bitcast i32* %a to i8*
  call void @llvm.lifetime.start.p0i8(i64 4, i8* %a8)
  store i32 1, i32* %a, align 4
  call void @llvm.lifetime.end.p0i8(i64 4, i8* %a8)
  %v = load i32, i32* %a, align 4
""" + STORE
    r = run(body)
    assert kinds(r) == ["oob-read"]


def test_access_through_a_returned_alloca_pointer():
    # the dead slot of @leak's alloca is not handed to the next alloca at once
    body = """  %p = call i32* @leak()
  %b = alloca i32, align 4
  store i32 5, i32* %b, align 4
  %v = load i32, i32* %p, align 4
""" + STORE
    leak = """define i32* @leak() {
  %a = alloca i32, align 4
  store i32 1, i32* %a, align 4
  ret i32* %a
}
"""
    r = run(body, extra=leak)
    assert kinds(r) == ["oob-read"] and r.findings[0].details["dead"]


def test_tainted_branch_makes_findings_suspect():
    # input data is generated (not provided): the OOB store under a data-dependent branch
    # can only be SUSPECT
    body = """  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %ip, align 4
  %c = icmp sgt i32 %x, 3
  br i1 %c, label %then, label %done
then:
  %j = add i32 %gid, 4
  %p = getelementptr i32, i32 addrspace(1)* %out, i32 %j
  store i32 1, i32 addrspace(1)* %p, align 4
  br label %done
done:
  ret void"""
    r = run(body, n=8, inp=False)
    assert kinds(r) == [] and kinds(r, SUSPECT) == ["oob-write"]
    # with real input data the same access is DEFINITE
    r = run(body, n=8, inp=np.full(8, 5, np.int32))
    assert kinds(r) == ["oob-write"]


def test_path_taint_ends_at_postdominator():
    body = """  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %ip, align 4
  %c = icmp sgt i32 %x, 3
  br i1 %c, label %then, label %done
then:
  br label %done
done:
  %j = add i32 %gid, 4
  %p = getelementptr i32, i32 addrspace(1)* %out, i32 %j
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
    r = run(body, n=8, inp=False)
    assert kinds(r) == ["oob-write"]


def test_implicit_flow_through_phi_is_tainted():
    body = """  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %ip, align 4
  %c = icmp sgt i32 %x, 3
  br i1 %c, label %then, label %done
then:
  br label %done
done:
  %k = phi i32 [ 100, %then ], [ 0, %0 ]
  %j = add i32 %gid, %k
  %p = getelementptr i32, i32 addrspace(1)* %out, i32 %j
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
    r = run(body, n=8, inp=np.array([0, 0, 0, 0, 9, 9, 9, 9], np.int32))
    assert kinds(r) == ["oob-write"]
    r = run(body, n=8, inp=False)
    assert kinds(r) == [] and kinds(r, SUSPECT) == ["oob-write"]


def test_deferred_threadgroup_uninit_use_keeps_path_taint():
    """An uninitialised threadgroup read is judged at the end of the threadgroup (it may be a
    race symptom instead); the use's path taint must survive that deferral. The address is
    computed before the tainted branch and used under it, so only the use is tainted."""
    tg = "@tg = internal addrspace(3) global [64 x i32] undef, align 4\n"
    body = """  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %ip, align 4
  %c = icmp ne i32 %x, 12345
  %tp = getelementptr inbounds [64 x i32], [64 x i32] addrspace(3)* @tg, i32 0, i32 %gid
  %v = load i32, i32 addrspace(3)* %tp, align 4
  %i = add i32 %v, %gid
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  br i1 %c, label %t, label %e
t:
  store i32 1, i32 addrspace(1)* %p, align 4
  br label %e
e:
  ret void"""
    r = run(body, inp=False, extra=tg)
    assert kinds(r) == [] and kinds(r, SUSPECT) == ["uninit-read"]


def test_poison_through_threadgroup_memory():
    """Poison stored to threadgroup memory is kept there (byte state 3), not reported; loaded
    back and stored to device memory, it is (`Machine.store_value`, at the line that made it)."""
    tg = "@tg = internal addrspace(3) global [64 x i32] undef, align 4\n"
    body = """  %v0 = add nsw i32 %gid, 2147483647
  %tp = getelementptr inbounds [64 x i32], [64 x i32] addrspace(3)* @tg, i32 0, i32 %gid
  store i32 %v0, i32 addrspace(3)* %tp, align 4
  %v = load i32, i32 addrspace(3)* %tp, align 4
""" + STORE
    r = run(body, extra=tg)
    assert [(f.kind, f.tier) for f in r.findings] == [("int-overflow", SUSPECT)]


def test_nonterminating():
    body = """  br label %loop
loop:
  %i = phi i32 [ 0, %0 ], [ %n, %loop ]
  %n = add i32 %i, 1
  br label %loop"""
    r = run(body, n=1, max_steps_per_thread=10_000)
    assert kinds(r, SUSPECT) == ["nonterminating"] and kinds(r) == []


def test_assume_false():
    r = run("  %c = icmp eq i32 %gid, 2\n  call void @llvm.assume(i1 %c)\n  %v = add i32 %gid, 0\n"
            + STORE)
    assert kinds(r, SUSPECT) == ["undef-use"]


def test_calls_switch_and_frames():
    extra = """
define internal i32 @helper(i32 %x) {
  %a = alloca i32, align 4
  store i32 %x, i32* %a, align 4
  %y = load i32, i32* %a, align 4
  switch i32 %y, label %d [ i32 0, label %z
                            i32 1, label %o ]
z:
  ret i32 10
o:
  ret i32 20
d:
  %m = mul i32 %y, 3
  ret i32 %m
}
"""
    r = run("  %v = call i32 @helper(i32 %gid)\n" + STORE, extra=extra)
    assert r.findings == []
    if r.buffers_out:
        assert list(out(r)) == [10, 20, 6, 9]


def test_return_after_tainted_branch_is_tainted():
    """@pick's branch on a generated value has no junction before its returns, so which constant
    it returns depends on that value: the out-of-bounds store it causes (for every fill of the
    generated bytes, none of which is 12345) is SUSPECT, not DEFINITE (lean Sem/Monitor.lean
    raises a value returned under path taint)."""
    extra = """
define internal i32 @pick(i32 %x) {
  %c = icmp eq i32 %x, 12345
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}
"""
    body = """  %x = load i32, i32 addrspace(1)* %in, align 4
  %r = call i32 @pick(i32 %x)
  %m = mul i32 %r, 3
  %i = add i32 %gid, %m
  %j = sub i32 %i, 3
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %j
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
    r = run(body, inp=False, extra=extra)
    assert kinds(r) == []
    assert kinds(r, SUSPECT) == ["oob-write"]


def test_gep_one_past_end_is_fine_but_beyond_is_poison():
    body = """  %e = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 4
  %b = getelementptr inbounds i32, i32 addrspace(1)* %e, i32 -1
  %q = getelementptr inbounds i32, i32 addrspace(1)* %b, i32 %gid
  %z = icmp ugt i32 %gid, 100
  %s = select i1 %z, i32 addrspace(1)* %e, i32 addrspace(1)* %b
  store i32 7, i32 addrspace(1)* %s, align 4
  ret void"""
    r = run(body)
    # every thread stores 7 to out[3]: only a SUSPECT (lock-step, same simdgroup) race
    assert kinds(r) == [] and kinds(r, SUSPECT) == ["race"]
    if r.buffers_out:
        assert list(out(r)) == [0, 0, 0, 7]


def test_failed_compare_exchange_is_not_a_write():
    """A compare-exchange that fails only reads: a plain read of the same word by another
    thread is no race (the word stays 0, the expected value is 5, so it never succeeds)."""
    body = """  %c = icmp eq i32 %gid, 0
  %w = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 63
  br i1 %c, label %cas, label %rd
cas:
  %r = cmpxchg i32 addrspace(1)* %w, i32 5, i32 7 seq_cst seq_cst
  br label %done
rd:
  %c2 = icmp eq i32 %gid, 32
  br i1 %c2, label %ld, label %done
ld:
  %v = load i32, i32 addrspace(1)* %w, align 4
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %p, align 4
  br label %done
done:
  ret void"""
    r = run(body, n=64)
    assert [f for f in r.findings if f.kind == "race"] == []


def test_compare_exchange_that_succeeds_on_unknown_data_gives_suspect_race():
    """The expected value derives from generated input: with the real data the exchange may
    fail and only read, so its race with a plain read is SUSPECT (DEFINITE with known data)."""
    body = """  %c = icmp eq i32 %gid, 0
  %w = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 63
  br i1 %c, label %cas, label %rd
cas:
  %x = load i32, i32 addrspace(1)* %in, align 4
  %z = and i32 %x, 0
  %r = cmpxchg i32 addrspace(1)* %w, i32 %z, i32 7 seq_cst seq_cst
  br label %done
rd:
  %c2 = icmp eq i32 %gid, 32
  br i1 %c2, label %ld, label %done
ld:
  %v = load i32, i32 addrspace(1)* %w, align 4
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %p, align 4
  br label %done
done:
  ret void"""
    assert kinds(run(body, n=64, inp=False), SUSPECT) == ["race"]
    assert kinds(run(body, n=64, inp=np.zeros(64, np.int32))) == ["race"]


def test_narrow_operands_follow_the_measured_folding():
    """Values that hold a half / bfloat converted to float, directly or through
    fneg, fabs and lane moves (MEASURED folded by the back end); a select is not folded."""
    from types import SimpleNamespace

    from sem_ref.intrinsics import _narrow_values
    from sem_ref.layout import Layout
    body = """  %h = load half, half addrspace(1)* null
  %b = load bfloat, bfloat addrspace(1)* null
  %f = load float, float addrspace(1)* null
  %x = fpext half %h to float
  %y = fpext bfloat %b to float
  %n = fneg float %x
  %a = tail call float @air.fabs.f32(float %n)
  %vh = insertelement <4 x half> undef, half %h, i64 0
  %v = tail call <4 x float> @air.convert.f.v4f32.f.v4f16(<4 x half> %vh)
  %e = extractelement <4 x float> %v, i64 2
  %w = insertelement <4 x float> undef, float %x, i64 1
  %s = shufflevector <4 x float> %w, <4 x float> undef, <4 x i32> <i32 1, i32 0, i32 2, i32 3>
  %u = tail call float @air.convert.f.f32.u.i16(i16 7)
  %c = icmp eq i32 %gid, 0
  %sel = select i1 %c, float %x, float %f
  %m = fmul float %x, %f
  ret void"""
    extra = ("declare float @air.fabs.f32(float)\n"
             "declare <4 x float> @air.convert.f.v4f32.f.v4f16(<4 x half>)\n"
             "declare float @air.convert.f.f32.u.i16(i16)\n")
    m = parse_module(DL + HDR + body + "\n}\n" + extra + DECLS + MD, "t.ll")
    C = SimpleNamespace(fn=m.functions["k"], L=Layout(m))
    assert _narrow_values(C) == {"x", "y", "n", "a", "v", "e", "w", "s"}


def test_codec_masks_odd_integer_widths():
    """An iN load whose N is not a whole number of bytes keeps the low N bits, on every path
    (the fast path did, Codec.decode did not: i17 and vectors of i9 read values >= 2^N; found
    by the Lean differential test, tests/lean/test_lean_mem.py)."""
    from types import SimpleNamespace

    from air_ref.ast import IntType, VecType
    from sem_ref.layout import Codec, Layout
    L = Layout(SimpleNamespace(datalayout="", types={}))
    assert Codec(L, IntType(17)).decode(b"\xff\xff\xff", 0) == 0x1FFFF
    assert Codec(L, VecType(2, IntType(9))).decode(b"\xff\xff\x01\x02", 0) == (0x1FF, 0x001)


# --------------------------------------------------------------------------- taint propagation
# A value computed from generated (unrecorded) input bytes indexes out of bounds at the same
# place for every fill, through one propagation site each. Multi-fill is off, so only the
# taint keeps it SUSPECT (regression guards for float-arith, select,
# vector, phi, call-args, call-return taint propagation).

LOAD_GEN = ("  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid\n"
            "  %x = load i32, i32 addrspace(1)* %ip, align 4\n"
            "  %z = and i32 %x, 0\n")
STORE_AT = ("  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i\n"
            "  store i32 1, i32 addrspace(1)* %p, align 4\n  ret void")


def _oob_through(body, extra=""):
    from sem_ref import SemOptions
    r = run(LOAD_GEN + body + STORE_AT, inp=False, extra=extra, options=SemOptions(fills=()))
    assert kinds(r) == [] and kinds(r, SUSPECT) == ["oob-write"]


def test_taint_through_float_arithmetic():
    _oob_through("  %f = uitofp i32 %z to float\n  %g = fadd float %f, 100.0\n"
                 "  %i = fptosi float %g to i32\n")


def test_taint_through_select_condition():
    _oob_through("  %c = icmp eq i32 %z, 0\n  %i = select i1 %c, i32 100, i32 100\n")


def test_taint_through_vector_lanes():
    _oob_through("  %v = insertelement <2 x i32> <i32 100, i32 100>, i32 %z, i64 0\n"
                 "  %e = extractelement <2 x i32> %v, i64 0\n  %i = add i32 %e, 100\n")


def test_taint_through_phi():
    _oob_through("  br label %b\nb:\n  %ph = phi i32 [ %z, %0 ]\n  %i = add i32 %ph, 100\n")


def test_taint_through_call():
    _oob_through("  %i = call i32 @plus100(i32 %z)\n",
                 extra="define internal i32 @plus100(i32 %a) {\n  %r = add i32 %a, 100\n"
                       "  ret i32 %r\n}\n")


def test_fast_division_index_path():
    """Only a fast quotient that reaches an address, a branch or an integer conversion is
    modelled with the GPU's reciprocal (sem/fastdiv.py); a stored one stays APPROX."""
    from sem_ref.compile import FnCompiler
    from sem_ref.machine import Machine, SemOptions
    m = mod("  %x = sitofp i32 %gid to float\n  %q = fdiv fast float %x, %x\n"
            "  %r = fdiv fast float %x, %x\n  %s = fmul fast float %q, %x\n"
            "  %i = fptosi float %s to i32\n  %v = bitcast float %r to i32\n" + STORE)
    C = FnCompiler(Machine(m, Dispatch(kernel="k"), SemOptions(), 0, 0), m.functions["k"])
    assert C.index_path("q") and not C.index_path("r")


def test_tensor_op_scope_must_match_the_launch():
    """matmul2d built for execution_simdgroups<4> (threads argument 4 * 32) in threadgroups of
    2 SIMD-groups is UB (MetalPerformancePrimitives); with 4 SIMD-groups it is not. The run
    itself is not modelled: both launches stop as unsupported after the check."""
    body = ("  %s = call i32 @air.get_simdgroup_size.i32()\n  %t = shl i32 %s, 2\n"
            "  call void @__tensorops_impl_matmul2d_op_run_cooperative_dv_f32_dv_f32_f32(i8* null, i32 %t)\n"
            "  ret void")
    extra = ("declare i32 @air.get_simdgroup_size.i32()\n"
             "declare void @__tensorops_impl_matmul2d_op_run_cooperative_dv_f32_dv_f32_f32(i8*, i32)\n")
    for tpt, want in ((64, ["launch-limit"]), (128, [])):
        d = Dispatch(kernel="k", dispatch_kind="threadgroups", grid=(1, 1, 1),
                     threads_per_threadgroup=(tpt, 1, 1),
                     buffers=[BufferBinding(i, 4, data=bytes(4), data_valid=True) for i in (0, 1)])
        r = _exec(mod(body, extra), d)
        assert "__tensorops_impl_matmul2d_op_run" in r.unsupported
        assert kinds(r) == want
        if want:
            assert r.findings[0].details["source"] == "tensor-op"


def test_shufflevector_lanes_from_both_operands_and_undef():
    """Lane i of the result is lane mask[i] of the concatenated operands; an undef mask lane is
    undef (a store of it is reported)."""
    vec = ("  %q = bitcast i32 addrspace(1)* %in to <4 x i32> addrspace(1)*\n"
           "  %a = load <4 x i32>, <4 x i32> addrspace(1)* %q, align 4\n"
           "  %b = add <4 x i32> %a, <i32 10, i32 10, i32 10, i32 10>\n"
           "  %s = shufflevector <4 x i32> %a, <4 x i32> %b, <4 x i32> <i32 1, i32 2, i32 7, i32 undef>\n")
    r = run(vec + "  %l = extractelement <4 x i32> %s, i32 %gid\n"
            "  %c = icmp ult i32 %gid, 3\n  %v = select i1 %c, i32 %l, i32 0\n" + STORE)
    assert r.findings == [] and (not r.buffers_out or list(out(r)) == [1, 2, 13, 0])
    r = run(vec + "  %v = extractelement <4 x i32> %s, i32 3\n" + STORE)
    assert {f.kind for f in r.findings} == {"undef-use"}


def _rne(v, p, emin):
    """The exact rational v rounded to nearest-even in a binary format with p significand bits
    and minimum normal exponent emin (no overflow)."""
    import math
    from fractions import Fraction
    if v == 0:
        return 0.0
    e = v.numerator.bit_length() - v.denominator.bit_length()      # 2^e <= |v| < 2^(e+2)
    while abs(v) >= Fraction(2) ** (e + 1):
        e += 1
    while abs(v) < Fraction(2) ** e:
        e -= 1
    q = max(e, emin) - (p - 1)
    return math.ldexp(round(v / Fraction(2) ** q), q)


def test_fma_rounds_once_also_at_midpoints():
    """fma_round (also used by simdgroup_matrix and dot products) equals the exact a*b + c
    rounded once to float32, also where the binary64 sum lands on a float32 rounding midpoint
    (so rounding it again would be wrong): c = B or B + u, a*b = +-(u/2)(1 - 2^-2j)."""
    import math
    import random
    from fractions import Fraction

    from sem_ref import fp
    rng = random.Random(5)
    hazards = 0
    for _ in range(400):
        B = fp.r32(math.ldexp(1 + rng.randrange(1, 1 << 23) / (1 << 23), rng.randint(-20, 20)))
        u = math.ldexp(1.0, math.frexp(B)[1] - 24)
        j = rng.randint(15, 24)
        a, b = 1 + math.ldexp(1.0, -j), (u / 2) * (1 - math.ldexp(1.0, -j))
        for c, sab in ((B, 1), (B + u, -1)):
            for sg in (1, -1):
                x, y, z = sg * sab * a, sg * b, sg * c
                want = _rne(Fraction(x) * Fraction(y) + Fraction(z), 24, -126)
                hazards += fp.r32(x * y + z) != want
                assert fp.fma_round(x, y, z, fp.r32) == want
    assert hazards > 100


def test_fp32_results_flush_on_the_exact_value():
    """An fp32 product, quotient or fma whose exact value is below 2^-126 is a zero of its sign
    on Apple GPUs, also where it rounds to 2^-126 (MEASURED values; docs/apple-gpu.md 4.3)."""
    import struct
    from types import SimpleNamespace as NS

    from sem_ref import fp, tensorops
    from sem_ref.compile import make_float_binop_closure, make_float_scalar_fn

    def f(u):
        return struct.unpack("<f", struct.pack("<I", u))[0]

    def bits(x):
        return struct.unpack("<I", struct.pack("<f", x))[0]
    a, b = f(0x20000800), f(0x1FFFF000)       # a * b = 2^-126 (1 - 2^-24): GPU +0
    for op, x, y in (("fmul", a, b), ("fdiv", f(0x3F7FFFFF), f(0x7E800000))):
        for sg in (1, -1):
            want = 0 if sg == 1 else 0x80000000
            assert bits(make_float_scalar_fn(op, "float", True)(sg * x, y)[0]) == want
            fr = NS(R=[sg * x, y, None], S=[0, 0, 0])
            make_float_binop_closure(op, "float", True, 0, 1, 2)(fr)
            assert bits(fr.R[2]) == want
        assert make_float_scalar_fn(op, "float", False)(x, y)[0] == fp.FLT_MIN
    m, n = f(0x01000000), f(0x80800000)        # 2^-250 - 2^-126: GPU -0
    assert bits(fp.fma_round(m, m, n, fp.rz32)) == 0x80000000
    assert bits(fp.fma_round(m, m, n, fp.r32)) == 0x80800000
    assert bits(tensorops.fma32z(np.array([m]), np.array([m]), np.array([n]))[0]) == 0x80000000
    assert fp.fma_round(2.0 ** -76, -2.0 ** -76, 2.0 ** -126, fp.rbf16) == 0.0   # bfloat via fp32


def test_binary64_edges_found_by_the_lean_differential():
    """Edge cases of the binary64 paths found by tests/lean/test_lean_float.py: rounding the largest
    double to bfloat, sinpi of a value whose product with pi overflows, and an fma whose exact
    result overflows raised (the interpreter stopped); a zero fma result lost the sign of
    -0 * 1 + -0, and a binary64 fma whose product overflows was infinite."""
    import math

    from sem_ref import fp
    big = 1.7976931348623157e308
    assert fp.rbf16(big) == math.inf and fp.rbf16(-big) == -math.inf
    for f in ("sinpi", "cospi", "tanpi"):
        assert math.isnan(fp.MATH1[f](big))
    assert fp.fma_round(big, 1.0, big, fp.r64) == math.inf
    assert fp.fma_round(-big, 1.0, -big, fp.r64) == -math.inf
    z = fp.fma_round(-0.0, 1.0, -0.0, fp.r64)
    assert z == 0.0 and math.copysign(1.0, z) < 0
    z = fp.fma_round(1.0, 1.0, -1.0, fp.r64)
    assert z == 0.0 and math.copysign(1.0, z) > 0
    # the exact product, not its binary64 rounding (inf), meets c
    assert fp.fma_round(-2.0 ** 1023, 2.0, big, fp.r64) == -2.0 ** 971
    assert fp.fma_round(big, 2.0, -math.inf, fp.r64) == -math.inf


def test_mma8_equals_fma_round_steps():
    """tensorops.mma8 (the simdgroup_matrix product) gives, bit for bit, what fma_round step
    by step gives for each element, inputs and every step flushed with ftz, also with
    infinities, NaNs (canonical), overflow, denormals and rounding midpoints."""
    import math
    import random
    import struct

    from sem_ref import fp
    from sem_ref.tensorops import mma8
    rng = random.Random(7)
    special = [0.0, -0.0, fp.INF, -fp.INF, fp.NAN, fp.FLT_MAX, -fp.FLT_MAX, 1e-40, -1e-41,
               65504.0, 6e-8]

    def val(rnd):
        r = rng.random()
        if r < 0.1:
            return rng.choice(special)
        # tiny values too (their products are denormal or zero)
        return rnd(math.ldexp(rng.uniform(-1, 1), rng.randint(-75, -60) if r < 0.3 else
                              rng.randint(-30, 30)))
    for rnd in (fp.r32, fp.r16):
        for ftz in (False, True):
            for _ in range(40):
                A, B, C = ([val(rnd) for _ in range(64)] for _ in range(3))
                r = rng.random()
                if rnd is fp.r32 and r < 0.2:
                    # a denormal first step (flushed with ftz)
                    for i in range(8):
                        C[i * 8:i * 8 + 8] = [0.0] * 8
                        A[i * 8] = rnd(math.ldexp(rng.uniform(-2, 2), -70))
                        B[i] = rnd(math.ldexp(rng.uniform(1, 2), -60))
                elif rnd is fp.r32 and r < 0.6:
                    # c + a*b next to a float32 midpoint in the first step of every element
                    # (as in the test above): every c in one binade
                    e = rng.randint(-20, 20)
                    C = [fp.r32(math.ldexp(1 + rng.randrange(1, 1 << 23) / (1 << 23), e))
                         for _ in range(64)]
                    u = math.ldexp(1.0, math.frexp(C[0])[1] - 24)
                    j = rng.randint(15, 24)
                    for i in range(8):
                        A[i * 8] = 1 + math.ldexp(1.0, -j)
                        B[i] = rng.choice((1, -1)) * (u / 2) * (1 - math.ldexp(1.0, -j))
                z = fp.ftz32 if ftz else (lambda v: v)
                got = mma8(A, B, C, rnd is fp.r16, ftz)
                for i in range(8):
                    for j in range(8):
                        acc = z(C[i * 8 + j])
                        for k in range(8):
                            acc = z(fp.fma_round(z(A[i * 8 + k]), z(B[k * 8 + j]), acc, rnd))
                        g = got[i * 8 + j]
                        assert struct.pack("<d", g) == struct.pack("<d", acc), \
                            (rnd, ftz, i, j, A, B, C)


def test_flushed_simd_op_equals_ftz_of_rounded_op():
    """intrinsics._flushed_op (SIMD float sums and products with FTZ) gives the bits of
    ftz32(rnd(ftz32(a) op ftz32(b))), also for zeros, denormals, infinities and NaNs."""
    import math
    import random
    import struct

    from sem_ref import fp
    from sem_ref.intrinsics import _flushed_op
    rng = random.Random(3)
    special = [0.0, -0.0, fp.INF, -fp.INF, fp.NAN, fp.FLT_MAX, -fp.FLT_MAX, 1e-40, -1e-41,
               fp.FLT_MIN, -fp.FLT_MIN]

    def val():
        if rng.random() < 0.3:
            return rng.choice(special)
        return fp.r32(math.ldexp(rng.uniform(-1, 1), rng.randint(-130, 130)))
    z = fp.ftz32
    for rnd in (fp.r32, fp.rbf16):
        for mul in (False, True):
            g = _flushed_op(rnd, mul)
            for _ in range(5000):
                a, b = val(), val()
                want = z(rnd(z(a) * z(b) if mul else z(a) + z(b)))
                assert struct.pack("<d", g(a, b)) == struct.pack("<d", want), (a, b, mul)


def test_global_allocations_follow_source_order():
    """Allocation uids (addresses) and setup notes of globals follow the source, not the
    order of Module.globals: parse.load_kernel fills that dict in set-iteration order, which
    changes with the hash seed."""
    from sem_ref.machine import Machine, SemOptions
    extra = ("@g1 = internal addrspace(2) constant i32 7, align 4\n"
             "@t1 = internal addrspace(3) global [4 x i32] undef, align 4\n"
             "@g2 = internal addrspace(2) constant i32 8, align 4\n"
             "@t2 = internal addrspace(3) global [8 x i32] undef, align 4\n")
    seen = []
    for rev in (False, True):
        m = mod("  ret void", extra)
        if rev:
            m.globals = dict(reversed(m.globals.items()))
        d = Dispatch(kernel="k", dispatch_kind="threads", grid=(1, 1, 1),
                     threads_per_threadgroup=(1, 1, 1),
                     buffers=[BufferBinding(i, 4, data=bytes(4), data_valid=True) for i in (0, 1)])
        M = Machine(m, d, SemOptions(), 0, 100)
        M.setup()
        seen.append((M.global_uid, M.tg_globals))
    assert seen[0] == seen[1]
    assert list(seen[0][0]) == ["g1", "t1", "g2", "t2"]


def test_aggregate_load_store_above_256_bytes():
    # a 320-byte array loaded and stored whole (the byte-state run tables stopped at 256)
    body = """  %pa = bitcast i32 addrspace(1)* %in to [80 x i32] addrspace(1)*
  %a = load [80 x i32], [80 x i32] addrspace(1)* %pa, align 4
  %po = bitcast i32 addrspace(1)* %out to [80 x i32] addrspace(1)*
  store [80 x i32] %a, [80 x i32] addrspace(1)* %po, align 4
  ret void"""
    data = np.arange(80, dtype=np.int32).tobytes()
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(1, 1, 1),
                 threads_per_threadgroup=(1, 1, 1),
                 buffers=[BufferBinding(0, 320, data=bytes(320), data_valid=True),
                          BufferBinding(1, 320, data=data, data_valid=True)])
    r = _exec(mod(body), d)
    assert r.unsupported is None and r.findings == [] and (not r.buffers_out or r.buffers_out[0] == data)


def test_memcpy_of_uninit_bytes_under_taint_is_suspect():
    """A memcpy under a branch on unknown data, or from an address that depends on it, may copy
    other bytes on the GPU: uninitialised bytes it copies are at most SUSPECT when used later
    (as for a load and store of them). Every fill takes the same path here, so only the taint
    keeps the finding SUSPECT."""
    use = """  %v = load i32, i32* %d, align 4
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %v
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
    pre = """  %s = alloca [2 x i32], align 4
  %d = alloca i32, align 4
  store i32 0, i32* %d, align 4
  %e0 = getelementptr inbounds [2 x i32], [2 x i32]* %s, i64 0, i64 0
  store i32 0, i32* %e0, align 4
  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %ip, align 4
  %c = icmp ne i32 %x, 12345
  %d8 = bitcast i32* %d to i8*
"""
    under_branch = pre + """  %s1 = getelementptr inbounds [2 x i32], [2 x i32]* %s, i64 0, i64 1
  %s8 = bitcast i32* %s1 to i8*
  br i1 %c, label %then, label %done
then:
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* %d8, i8* %s8, i64 4, i1 false)
  br label %done
done:
""" + use
    tainted_source = pre + """  %i = zext i1 %c to i64
  %e = getelementptr inbounds [2 x i32], [2 x i32]* %s, i64 0, i64 %i
  %s8 = bitcast i32* %e to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* %d8, i8* %s8, i64 4, i1 false)
""" + use
    for body in (under_branch, tainted_source):
        r = run(body, n=1, inp=False)
        assert kinds(r) == [] and kinds(r, SUSPECT) == ["uninit-read"]
# Float results the GPU gives (MEASURED on M4 Pro, safe and fast math, against the interpreter in
# tests/sem/test_sem_intrinsics_hw.py): call, operand types and bits, result type, result bits.
DOT2 = ("%u = insertelement <2 x float> undef, float %a0, i32 0\n"
        "  %x = insertelement <2 x float> %u, float %a1, i32 1\n"
        "  %w = insertelement <2 x float> undef, float %a2, i32 0\n"
        "  %y = insertelement <2 x float> %w, float %a3, i32 1\n"
        "  %r = call float @air.dot.v2f32(<2 x float> %x, <2 x float> %y)")
MEASURED_FLOAT = [
    ("@air.round.f32", "f", [0xBE99999A], "f", 0x0),             # round(-0.3) = +0
    ("@air.round.f32", "f", [0xFFA0BEEF], "f", 0xFFA0BEEF),      # a NaN as it is
    ("@air.round.f16", "h", [0x7E01], "h", 0x7E01),
    ("@air.sign.f32", "f", [0x80000000], "f", 0x0),              # sign(-0) = +0
    ("@air.sign.f32", "f", [0x80000003], "f", 0x0),              # flushed denormal
    ("@air.ldexp.f32", "fi", [0x4AFFFFFF, -149], "f", 0x0),      # below FLT_MIN before rounding
    ("@air.ldexp.f32", "fi", [0x3F800000, -127], "f", 0x0),
    ("@air.ldexp.f32", "fi", [0x00000003, 1], "f", 0x0),         # denormal operand
    ("@air.ldexp.f32", "fi", [0x7FC12345, 3], "f", 0x7FC12345),
    ("@air.fmod.f32", "ff", [0x80000003, 0x3F800000], "f", 0x80000003),   # denormal x kept
    ("@air.fmod.f32", "ff", [0x00400000, 0x00000002], "f", 0x7FC00000),   # denormal y: 0
    ("@air.fmod.f16", "hh", [0xC100, 0x0001], "h", 0x0),         # zero result: +0
    ("@air.fmod.f16", "hh", [0x8000, 0x3C00], "h", 0x8000),      # unless x is a zero
    ("@air.fract.f32", "f", [0x80000000], "f", 0x0),             # fract(-0) = +0
    ("@air.fract.f32", "f", [0x80000001], "f", 0x0),             # flushed denormal
    ("@air.fract.f16", "h", [0x8000], "h", 0x0),
    ("@air.fract.f16", "h", [0x8001], "h", 0x3BFF),              # 1 - 2^-24 rounds to 1: clamped
    ("@air.fma.f32", "fff", [0x64918E00, 0x5A612000, 0xBF800000], "f", 0x7F7FFFFF),  # not inf
    ("@llvm.fmuladd.bf16", "bbb", [0x4548, 0x47F0, 0xBEF8], "b", 0x4DBC),  # fp32 fma, then bf16
    (DOT2, "ffff", [0x1C800000, 0x20000000, 0x21800000, 0x20000000], "f", 0x800000),
]
_T = {"f": "float", "h": "half", "b": "bfloat", "i": "i32"}
_SUF = {"f": "f32", "h": "f16", "b": "bf16"}


@pytest.mark.parametrize("call,tys,bits,rty,want", MEASURED_FLOAT)
def test_float_results_as_measured_on_the_gpu(call, tys, bits, rty, want):
    from sem_ref import SemOptions
    body = ""
    for i, t in enumerate(tys):
        body += (f"  %p{i} = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 {i}\n"
                 f"  %i{i} = load i32, i32 addrspace(1)* %p{i}, align 4\n")
        body += {"i": f"  %a{i} = add i32 %i{i}, 0\n",
                 "f": f"  %a{i} = bitcast i32 %i{i} to float\n"}.get(
            t, f"  %t{i} = trunc i32 %i{i} to i16\n  %a{i} = bitcast i16 %t{i} to {_T[t]}\n")
    if call.startswith("@"):
        args = ", ".join(f"{_T[t]} %a{i}" for i, t in enumerate(tys))
        extra = f"declare {_T[rty]} {call}({', '.join(_T[t] for t in tys)})\n"
        body += f"  %r = call {_T[rty]} {call}({args})\n"
    else:
        extra = "declare float @air.dot.v2f32(<2 x float>, <2 x float>)\n"
        body += f"  {call}\n"
    body += ("  %v = bitcast float %r to i32\n" if rty == "f" else
             f"  %s = bitcast {_T[rty]} %r to i16\n  %v = zext i16 %s to i32\n")
    r = run(body + STORE, n=1, inp=np.array(bits, np.int64).astype(np.uint32).view(np.int32),
            extra=extra, options=SemOptions(ftz=True))
    if r.buffers_out:
        assert hex(int(out(r)[0]) & 0xFFFFFFFF) == hex(want)


# device float atomic add/sub: the fp32 add with FTZ, denormal operands and results flushed
# (sign kept), whatever the math mode (MEASURED: 21,764 single atomic adds and subs bit-equal
# to `fadd`/`fsub` with FTZ, fast and safe math; docs/apple-gpu.md section 5)
FLOAT_ATOMIC = [
    ("air", "add", 0x00000000, 0x00000001, 0x0),           # denormal addend: flushed
    ("air", "add", 0x00C00000, 0x80800000, 0x0),           # denormal result: flushed
    ("air", "sub", 0x00800000, 0x00C00000, 0x80000000),    # to -0
    ("air", "add", 0x3F800000, 0x3F800000, 0x40000000),
    ("llvm", "fadd", 0x00000000, 0x80000003, 0x0),             # +0 + -0
    ("llvm", "fsub", 0x00C00000, 0x00800000, 0x0),
]


@pytest.mark.parametrize("ftz", [True, False])
@pytest.mark.parametrize("form,op,old,v,want", FLOAT_ATOMIC)
def test_float_atomic_add_flushes_denormals(form, op, old, v, want, ftz):
    from sem_ref import SemOptions
    body = ("  %vp = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 0\n"
            "  %vi = load i32, i32 addrspace(1)* %vp, align 4\n"
            "  %vf = bitcast i32 %vi to float\n"
            "  %fp = bitcast i32 addrspace(1)* %out to float addrspace(1)*\n")
    if form == "air":
        extra = (f"declare float @air.atomic.global.{op}.f32(float addrspace(1)*, float, i32,"
                 " i32, i1)\n")
        body += (f"  %r = call float @air.atomic.global.{op}.f32(float addrspace(1)* %fp, float"
                 " %vf, i32 0, i32 2, i1 true)\n")
    else:
        extra = ""
        body += f"  %r = atomicrmw {op} float addrspace(1)* %fp, float %vf monotonic\n"
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(1, 1, 1),
                 threads_per_threadgroup=(1, 1, 1),
                 buffers=[BufferBinding(0, 4, data=np.array([old], np.uint32).tobytes(),
                                        data_valid=True),
                          BufferBinding(1, 4, data=np.array([v], np.uint32).tobytes(),
                                        data_valid=True)])
    r = _exec(mod(body + "  ret void", extra), d, options=SemOptions(ftz=ftz))
    assert r.unsupported is None, r.unsupported
    if r.buffers_out:
        assert hex(int(np.frombuffer(r.buffers_out[0], np.uint32)[0])) == hex(want)


@pytest.mark.parametrize("prod,add,tier", [
    ("fmul fast float %y, %y", "fadd fast float %m, 100.0", SUSPECT),      # fused on the GPU
    ("fmul fast float %y, %y", "fsub fast float 100.0, %n", SUSPECT),      # through fneg
    ("fmul fast float %h, %h", "fadd fast float %m, 100.0", DEFINITE),     # exact product
    ("fmul float %y, %y", "fadd fast float %m, 100.0", DEFINITE),          # no fast flags
    ("fmul fast float %y, %y", "fadd float %m, 100.0", DEFINITE),
    ("fdiv fast float %y, %h", "fadd fast float %m, 100.0", SUSPECT),
])
def test_fast_mul_add_is_approximate(prod, add, tier, monkeypatch):
    """The back end fuses an `fmul fast` into the `fadd fast` / `fsub fast` that uses it (fma,
    one rounding) and an `fdiv fast` into x * rcp(y) + z (MEASURED): such a sum is APPROX when
    the product is inexact, so an address from it gives SUSPECT findings."""
    from sem_ref import fastdiv
    monkeypatch.setattr(fastdiv, "fast_div", lambda: lambda x, y: x / y)   # model the quotient
    r = run("  %f = sitofp i32 %gid to float\n  %y = fadd float %f, 0x3FB99999A0000000\n"
            "  %h = fadd float %f, 0.5\n"
            f"  %m = {prod}\n  %n = fneg fast float %m\n  %s = {add}\n"
            "  %i = fptosi float %s to i32\n" + STORE_AT)
    assert kinds(r, tier) == ["oob-write"] and len({f.tier for f in r.findings}) == 1


# kernel @k(i32 addrspace(1)* out [[buffer(0)]], i32 addrspace(2)* cin [[buffer(1)]],
#           i32 addrspace(1)* gen [[buffer(2)]], i32 gid): out and cin bind one MTLBuffer
HDR_ALIAS = ("define void @k(i32 addrspace(1)* %out, i32 addrspace(2)* %cin, "
             "i32 addrspace(1)* %gen, i32 %gid) {\n")
MD_ALIAS = """
!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(2)*, i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5, !6}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"cin"}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"gen"}
!6 = !{i32 3, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
"""


def _run_alias(body, logical):
    n = 4
    m = parse_module(DL + HDR_ALIAS + body + "\n}\n" + DECLS + MD_ALIAS, "t.ll")
    ll = 4 * n if logical else None
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1),
                 threads_per_threadgroup=(n, 1, 1),
                 buffers=[BufferBinding(i, 4 * n, data=bytes(4 * n), data_valid=True,
                                        buffer_id="b", alloc_length=4 * n, logical_length=ll)
                          for i in (0, 1)]
                 + [BufferBinding(2, 4 * n, data=None, buffer_id="g", alloc_length=4 * n)])
    r = _exec(m, d, options=SemOptions(fills=()))
    assert r.unsupported is None, r.unsupported
    return r


@pytest.mark.parametrize("logical", [False, True])
def test_taint_written_through_one_view_is_seen_through_an_alias(logical):
    """One MTLBuffer bound as `device` (buffer 0) and as `constant` (buffer 1): two Alloc
    views over the same bytes (one per address space; with logical lengths, one per binding).
    A tainted value stored through the device view must be tainted when the constant view
    reads it back: its `clean` fast-path flag used to stay set, the taint was lost and the
    index computed from it gave a DEFINITE oob-write."""
    r = _run_alias("""  %gp = getelementptr inbounds i32, i32 addrspace(1)* %gen, i32 %gid
  %g = load i32, i32 addrspace(1)* %gp, align 4
  %z = and i32 %g, 0
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %z, i32 addrspace(1)* %op, align 4
  %cp = getelementptr inbounds i32, i32 addrspace(2)* %cin, i32 %gid
  %v = load i32, i32 addrspace(2)* %cp, align 4
  %i = add i32 %v, 100
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void""", logical)
    assert kinds(r) == [] and kinds(r, SUSPECT) == ["oob-write"]


@pytest.mark.parametrize("logical", [False, True])
def test_nan_stored_through_one_view_is_seen_through_an_alias(logical):
    """A float NaN stored through the device view and read back as an integer through the
    constant view: its bits are APPROX (the GPU's NaN bits are not modelled), as through the
    view that stored it. The constant view's `nan` / `ifast` flags used to stay unset, so its
    fast load path took the bits as exact: a DEFINITE oob-write."""
    r = _run_alias("""  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  %fp = bitcast i32 addrspace(1)* %op to float addrspace(1)*
  store float 0x7FF8000000000000, float addrspace(1)* %fp, align 4
  %cp = getelementptr inbounds i32, i32 addrspace(2)* %cin, i32 %gid
  %v = load i32, i32 addrspace(2)* %cp, align 4
  %i = lshr i32 %v, 20
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void""", logical)
    assert kinds(r) == [] and kinds(r, SUSPECT) == ["oob-write"]
# ---------------------------------------------------------------- synchronisation under taint
# in[gid] is generated (no snapshot), so a condition on it is tainted. 12345 is neither a
# generated value nor a multi-fill value: every run takes the same arm.
_GEN = ("  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid\n"
        "  %x = load i32, i32 addrspace(1)* %ip, align 4\n  %c = icmp eq i32 %x, 12345\n")
_TG = "@tg = internal addrspace(3) global [64 x i32] undef, align 4\n"
_SKIP = "  br i1 %c, label %b, label %e\nb:\n{sync}  br label %e\ne:\n"
_LOOP = ("  %lim = zext i1 %c to i32\n  br label %h\nh:\n"
         "  %i = phi i32 [ 0, %0 ], [ %i1, %b ]\n  %more = icmp slt i32 %i, %lim\n"
         "  br i1 %more, label %b, label %e\nb:\n{sync}  %i1 = add i32 %i, 1\n  br label %h\n"
         "e:\n")
_BAR = "  call void @air.wg.barrier(i32 2, i32 1, i32 1)\n"
_FENCE = "  call void @air.atomic.fence(i32 1, i32 5, i32 2)\n"
_TG_RACE = """  %j = xor i32 %gid, 32
  %tp = getelementptr inbounds [64 x i32], [64 x i32] addrspace(3)* @tg, i32 0, i32 %gid
  store i32 %gid, i32 addrspace(3)* %tp, align 4
  %tq = getelementptr inbounds [64 x i32], [64 x i32] addrspace(3)* @tg, i32 0, i32 %j
  %v = load i32, i32 addrspace(3)* %tq, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %op, align 4
"""


def _race_tiers(body, tpt=64, extra=""):
    m = parse_module(DL + _TG + HDR + _GEN + body + "  ret void\n}\n" + extra + DECLS + MD,
                     "t.ll")
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(64, 1, 1),
                 threads_per_threadgroup=(tpt, 1, 1),
                 buffers=[BufferBinding(0, 256, data=bytes(256), data_valid=True),
                          BufferBinding(1, 256, data=None)])
    r = _exec(m, d)
    assert r.unsupported is None, r.unsupported
    return {f.tier for f in r.findings if f.kind == "race"}


_ALOAD = "  %al = call i32 @air.atomic.global.load.i32(i32 addrspace(1)* %out, i32 2, i32 2)\n"


@pytest.mark.parametrize("ctl,sync", [(_SKIP, _BAR), (_LOOP, _BAR), (_LOOP, _ALOAD)],
                         ids=["if", "loop", "loop-atomic-load"])
def test_barrier_skipped_on_tainted_branch_gives_suspect_race(ctl, sync):
    """A barrier the run skipped because a condition on unknown data was false (an `if` or a
    loop trip count) would, with other data, separate the store from the other thread's load:
    the race is SUSPECT although neither access is tainted. Likewise an acquire load in a
    loop that is not a spin-wait on it. Split into store; branch; load."""
    st, ld = _TG_RACE.split("  %tq")
    assert _race_tiers(st + ctl.format(sync=sync) + "  %tq" + ld,
                       extra="declare i32 @air.atomic.global.load.i32(i32 addrspace(1)*, i32, i32)\n"
                       ) == {SUSPECT}


def test_race_after_an_unconditional_barrier_stays_definite():
    """Once every thread passed a barrier, a barrier skipped before it cannot order later
    accesses: the race in the next barrier interval is DEFINITE."""
    assert _race_tiers(_SKIP.format(sync=_BAR) + _BAR + _TG_RACE) == {DEFINITE}


@pytest.mark.parametrize("ctl,tier", [("", DEFINITE), (_SKIP.format(sync=_FENCE), SUSPECT)],
                         ids=["no-fence", "fence"])
def test_device_fence_skipped_on_tainted_branch_gives_suspect_race(ctl, tier):
    """Two threadgroups write out[lid]: a device-scope fence the run skipped on a tainted
    branch could take part in ordering them with other data."""
    body = ctl + ("  %l = and i32 %gid, 31\n"
                  "  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %l\n"
                  "  store i32 %gid, i32 addrspace(1)* %op, align 4\n")
    assert _race_tiers(body, tpt=32, extra="declare void @air.atomic.fence(i32, i32, i32)\n") \
        == {tier}
@pytest.mark.parametrize("conv,x,bits,tier", [
    ("call half @air.convert.f.f16.s.i64(i64 %y)", 65519, 0x7C00, SUSPECT),
    ("call half @air.convert.f.f16.s.i64(i64 %y)", -65505, 0xFC00, SUSPECT),
    ("call half @air.convert.f.f16.s.i64(i64 %y)", 65520, 0x7C00, DEFINITE),
    ("call half @air.convert.f.f16.s.i64(i64 %y)", 65504, 0x7BFF, DEFINITE),
    ("call half @air.convert.f.f16.u.i64(i64 %y)", 65519, 0x7BFF, DEFINITE),
    ("sitofp i64 %y to half", 65519, 0x7C00, SUSPECT),
])
def test_i64_to_half_overflow_threshold(conv, x, bits, tier):
    """i64 -> half gives +-inf for 65504 < |x| < 65520 on the GPU, where RNE gives +-65504
    (MEASURED, docs/apple-gpu.md 4.7): the GPU's value, APPROX, so an address from it gives
    SUSPECT findings. u64 -> half is RNE."""
    body = (f"  %x = sext i32 %gid to i64\n  %y = add i64 %x, {x}\n  %h = {conv}\n"
            "  %b = bitcast half %h to i16\n  %v = zext i16 %b to i32\n"
            "  store i32 %v, i32 addrspace(1)* %out, align 4\n"
            "  %i = add i32 %v, 100\n" + STORE_AT)
    r = run(body, n=1, inp=False, extra="declare half @air.convert.f.f16.s.i64(i64)\n"
                                         "declare half @air.convert.f.f16.u.i64(i64)\n")
    if r.buffers_out:
        assert int(out(r)[0]) == bits
    assert [(f.kind, f.tier) for f in r.findings] == [("oob-write", tier)]


def test_simdgroup_matrix_extent_is_ignored():
    """The GPU ignores the extent operand of simdgroup_matrix load / store (MEASURED,
    docs/apple-gpu.md 4.17): an undefined extent is no finding and does not clip."""
    body = ("  %a = bitcast i32 addrspace(1)* %in to float addrspace(1)*\n"
            "  %m = call <64 x float> @air.simdgroup_matrix_8x8_load.v64f32.p1f32(float addrspace(1)* %a,"
            " <2 x i64> undef, <2 x i64> <i64 1, i64 8>, <2 x i64> zeroinitializer)\n"
            "  %x = extractelement <64 x float> %m, i64 1\n  %v = bitcast float %x to i32\n" + STORE)
    inp = np.arange(64, dtype=np.int32)
    r = run(body, n=32, inp=inp, extra="declare <64 x float> @air.simdgroup_matrix_8x8_load."
                                       "v64f32.p1f32(float addrspace(1)*, <2 x i64>, <2 x i64>, <2 x i64>)\n")
    assert r.findings == []
    if r.buffers_out:
        assert out(r)[1] == 3        # lane 1 holds (row 0, col 2) and (row 0, col 3)


def test_simdgroup_matrix_transposed_nonzero_origin_buggy_and_fixed():
    """F9: `simdgroup_matrix` transposed access with non-zero origin `(ox, oy)` indexes memory at
    `(ox + r) + (oy + c) * epr` (MEASURED on M4 Pro): short buffer is DEFINITE `oob-read`, full
    buffer is clean and loads the exact transposed elements."""
    body = (
        "  %a = bitcast i32 addrspace(1)* %in to float addrspace(1)*\n"
        "  %m = call <64 x float> @air.simdgroup_matrix_8x8_load.v64f32.p1f32("
        "float addrspace(1)* %a, i64 16, <2 x i64> <i64 3, i64 2>, i1 true)\n"
        "  %x = extractelement <64 x float> %m, i64 1\n"
        "  %v = bitcast float %x to i32\n" + STORE
    )
    extra = (
        "declare <64 x float> @air.simdgroup_matrix_8x8_load.v64f32.p1f32("
        "float addrspace(1)*, i64, <2 x i64>, i1)\n"
    )
    # Full 16x16 buffer: origin (3, 2) reaches row 2..9, col 3..10 (max index 9*16 + 10 = 154)
    inp_ok = np.arange(256, dtype=np.int32)
    r_ok = run(body, n=32, inp=inp_ok, extra=extra)
    assert r_ok.unsupported is None and r_ok.findings == []
    if r_ok.buffers_out:
        # Lane 0 holds (r=0, c=0) and (r=0, c=1) -> transposed (ox=3, oy=2) reads (y=2, x=3)=35 and (y=3, x=3)=51
        assert out(r_ok)[0] == 3 * 16 + 3

    # Short buffer (128 ints -> rows 0..7): rows 8..9 read OOB
    r_bug = run(body, n=32, inp=inp_ok[:128], extra=extra)
    assert r_bug.unsupported is None and kinds(r_bug) == ["oob-read"]


def test_simdgroup_matrix_private_alloca_buggy_and_fixed():
    """F9: `simdgroup_matrix` load/store on thread-private `alloca` memory checks bounds instead
    of aborting as unsupported: small alloca is DEFINITE `oob-write`/`oob-read`, full 64-float
    alloca is clean."""
    extra = (
        "declare <64 x float> @air.simdgroup_matrix_8x8_init_filled.v64f32(float)\n"
        "declare void @air.simdgroup_matrix_8x8_store.v64f32.p0f32(<64 x float>, float*, <2 x i64>, <2 x i64>, <2 x i64>)\n"
        "declare <64 x float> @air.simdgroup_matrix_8x8_load.v64f32.p0f32(float*, <2 x i64>, <2 x i64>, <2 x i64>)\n"
    )

    def make_body(sz: int) -> str:
        return (
            f"  %buf = alloca [{sz} x float], align 4\n"
            f"  %p = getelementptr [{sz} x float], [{sz} x float]* %buf, i64 0, i64 0\n"
            "  %m0 = call <64 x float> @air.simdgroup_matrix_8x8_init_filled.v64f32(float 2.0)\n"
            "  call void @air.simdgroup_matrix_8x8_store.v64f32.p0f32("
            "<64 x float> %m0, float* %p, <2 x i64> <i64 8, i64 8>, <2 x i64> <i64 1, i64 8>, <2 x i64> zeroinitializer)\n"
            "  %m1 = call <64 x float> @air.simdgroup_matrix_8x8_load.v64f32.p0f32("
            "float* %p, <2 x i64> <i64 8, i64 8>, <2 x i64> <i64 1, i64 8>, <2 x i64> zeroinitializer)\n"
            "  %x = extractelement <64 x float> %m1, i64 0\n"
            "  %v = fptosi float %x to i32\n" + STORE
        )

    r_ok = run(make_body(64), n=32, extra=extra)
    assert r_ok.unsupported is None and r_ok.findings == []
    if r_ok.buffers_out:
        assert out(r_ok)[0] == 2

    r_bug = run(make_body(32), n=32, extra=extra)
    assert r_bug.unsupported is None
    assert "oob-write" in kinds(r_bug) and "oob-read" in kinds(r_bug)
OOB_ARM = """  br i1 %c, label %t, label %e
t:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 100
  store i32 1, i32 addrspace(1)* %p, align 4
  br label %e
e:
  ret void"""


@pytest.mark.parametrize("cond", [
    # ptrtoint exposes the interpreter's address layout ((uid << 40) + 2^39 + offset, so every
    # buffer looks 2^39-aligned): bits above an MTLBuffer's 16-byte base alignment are unknown
    "  %pi = ptrtoint i32 addrspace(1)* %out to i64\n  %lb = and i64 %pi, 1048575\n"
    "  %c = icmp eq i64 %lb, 0\n",
    # the order of two allocations is the interpreter's, not the GPU's
    "  %c = icmp ult i32 addrspace(1)* %out, %in\n",
    "  %a = ptrtoint i32 addrspace(1)* %out to i64\n  %b = ptrtoint i32 addrspace(1)* %in to i64\n"
    "  %d = sub i64 %a, %b\n  %c = icmp slt i64 %d, 0\n",
    # a constant expression
    "  %lb = and i64 ptrtoint (i32 addrspace(2)* @g to i64), 1048575\n  %c = icmp eq i64 %lb, 0\n",
])
def test_branch_on_interpreter_address_bits_is_not_definite(cond):
    r = run(cond + OOB_ARM, extra="@g = internal addrspace(2) constant i32 0, align 4\n")
    assert kinds(r) == [] and kinds(r, SUSPECT) == ["oob-write"]


@pytest.mark.parametrize("cond", [
    # the low bits below the 16-byte base alignment (buffer(0) is bound at offset 0)
    "  %pi = ptrtoint i32 addrspace(1)* %out to i64\n  %lb = and i64 %pi, 15\n"
    "  %c = icmp eq i64 %lb, 0\n",
    # the distance of two pointers into one allocation
    "  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 3\n"
    "  %a = ptrtoint i32 addrspace(1)* %q to i64\n  %b = ptrtoint i32 addrspace(1)* %out to i64\n"
    "  %d = sub i64 %a, %b\n  %c = icmp eq i64 %d, 12\n",
    "  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 3\n"
    "  %c = icmp ult i32 addrspace(1)* %out, %q\n",
    # pointers strictly inside two different MTLBuffers are never equal; null is never one
    "  %c = icmp ne i32 addrspace(1)* %out, %in\n",
    "  %pi = ptrtoint i32 addrspace(1)* %out to i64\n  %c = icmp ne i64 %pi, 0\n",
])
def test_address_bits_the_gpu_shares_stay_definite(cond):
    r = run(cond + OOB_ARM)
    assert kinds(r) == ["oob-write"]


def test_gep_far_outside_its_allocation_is_not_inside_another():
    """Interpreter addresses give each allocation a 2^40-byte window: an offset of 2^40 bytes
    from one buffer must not land inside the next one (the GPU address is somewhere else)."""
    body = """  %a = getelementptr i32, i32 addrspace(1)* %out, i64 274877906944
  %b = getelementptr i32, i32 addrspace(1)* %in, i64 -274877906944
  %x = load i32, i32 addrspace(1)* %a, align 4
  %y = load i32, i32 addrspace(1)* %b, align 4
  %v = add i32 %x, %y
""" + STORE
    r = run(body)
    lines = {f.line for f in r.findings if f.kind == "oob-read"}
    assert len(lines) == 2 and kinds(r) == []


def test_gep_wraps_at_64_bits():
    """GPU address arithmetic wraps at 64 bits: 2^62 elements of 4 bytes is the same address."""
    body = """  %a = getelementptr i32, i32 addrspace(1)* %out, i64 4611686018427387904
  %b = getelementptr i32, i32 addrspace(1)* %a, i32 %gid
  %v = load i32, i32 addrspace(1)* %b, align 4
""" + STORE
    r = run(body)
    assert r.findings == []
def test_vector_load_shadow_fast_paths_match_the_element_rule():
    """Machine.state_shadow decides vectors of exact/tainted bytes and of exact/Bad bytes
    (simdgroup_matrix fragments, memoised per state pattern) without the per-element loop: the
    result must be what each element's own _leaf_shadow gives, Bad objects included."""
    import random
    from types import SimpleNamespace

    from sem_ref.machine import Machine
    from sem_ref.state import Bad
    rng = random.Random(1)
    th = SimpleNamespace(pt=False, wit=(0, 0, 0))
    fr = SimpleNamespace(th=th)
    ln, k = 4, 8
    codec = SimpleNamespace(kind="vec", nleaves=k, leaves=[(i * ln, "float", ln) for i in range(k)],
                            states={})
    for case in range(400):
        states = rng.choice([(1, 2), (1, 3), (1, 3), (0, 1, 2, 3)])
        per_elem = rng.random() < 0.7       # whole elements of one state, or mixed bytes
        st = bytearray()
        for _ in range(k):
            st += bytes([rng.choice(states)]) * ln if per_elem else \
                bytes(rng.choice(states) for _ in range(ln))
        if case < 3:                        # every byte exact, tainted or Bad
            st = bytearray([case + 1]) * (k * ln)
        bads = [Bad("undef", 3, False), Bad("uninit", 4, False)]
        a = SimpleNamespace(bad={o: rng.choice(bads) for o in range(len(st))
                                 if st[o] == 3 and rng.random() < 0.95},
                            sbase=0, ext_in=None, name="buf", describe=lambda o, n: "")
        m = Machine.__new__(Machine)
        m.read_tainted = False
        want = [0 if st[i * ln:(i + 1) * ln] == b"\1" * ln else
                m._leaf_shadow(a, i * ln, ln, st[i * ln:(i + 1) * ln], 7, fr) for i in range(k)]
        want = tuple(want) if any(want) else 0
        want_rt = m.read_tainted
        for _ in range(2):                  # the second call is served by the memo
            m.read_tainted = False
            got = m.state_shadow(a, 0, len(st), st, codec, 7, fr)
            assert m.read_tainted == want_rt, (case, bytes(st))
            assert (got == 0) == (want == 0), (case, bytes(st))
            if want != 0:
                for g, w in zip(got, want, strict=True):
                    assert g is w if w.__class__ is Bad and w in bads else \
                        (g == w if not isinstance(w, Bad) else (g.kind, g.line) == (w.kind, w.line))


def test_fragment_shuffles_match_the_lane_rule():
    """compile._fragment_shuffle (the simdgroup_matrix fragment shuffles) gives each lane the
    value and shadow its mask names, undef lanes the undef Bad, and shadow 0 when no lane has
    one and no lane is undef (the rule of the general shufflevector closure)."""
    import random
    from types import SimpleNamespace

    from sem_ref.compile import _fragment_shuffle, _shuffle_runs
    from sem_ref.state import Bad
    rng = random.Random(3)
    und, bad = Bad("undef", 1, False), Bad("uninit", 2, False)
    masks = [(2, 2, [0, 1] + [-1] * 62), (64, 64, [0, 1] + list(range(66, 128))),
             (64, 64, [0, 1]), (64, 64, [64, 65, 2, 3]), (4, 4, [5, 6, -1, -1]),
             (64, 64, list(range(64, 66)) + list(range(2, 64)))]

    def shadow(n):
        return rng.choice([0, 0, 1, bad, tuple(rng.choice([0, 0, 1, bad]) for _ in range(n)),
                           (0,) * n])
    for n1, n2, mask in masks:
        idx = [m if m >= 0 else n1 + n2 for m in mask]
        f = _fragment_shuffle(_shuffle_runs(idx, n1, n2), 0, 1, 2, (0.0,), (und,))
        assert f is not None
        for _ in range(200):
            va, vb = tuple(rng.random() for _ in range(n1)), tuple(rng.random() for _ in range(n2))
            sa, sb = shadow(n1), shadow(n2)
            fr = SimpleNamespace(R=[va, vb, None], S=[sa, sb, None])
            f(fr)
            lanes = (sa if isinstance(sa, tuple) else (sa,) * n1) + \
                    (sb if isinstance(sb, tuple) else (sb,) * n2) + (und,)
            want = tuple(lanes[i] for i in idx)
            assert fr.R[2] == tuple((va + vb + (0.0,))[i] for i in idx)
            assert fr.S[2] == (want if -1 in mask or any(want) else 0)


# a branch into an endless loop: no block of the loop reaches the exit (the `ret` in %done)
ENDLESS = """  %c = icmp ult i32 %gid, 2
  br i1 %c, label %head, label %done
head:
  br i1 %c, label %wr, label %skip
wr:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 1, i32 addrspace(1)* %p, align 4
  br label %join
skip:
  br label %join
join:
  br i1 %c, label %head, label %back
back:
  br label %head
done:
  ret void"""

_IPDOMS = """
import sys
sys.path[:0] = [{tests!r}, {here!r}]
from test_sem_ir import ENDLESS, mod
from airlean.dispatch import Dispatch
from sem_ref.compile import FnCompiler
from sem_ref.machine import Machine, SemOptions
m = mod(ENDLESS)
cf = FnCompiler(Machine(m, Dispatch(kernel="k"), SemOptions(), 0, 0), m.functions["k"]).compile()
for b in cf.blocks:
    print(b.label, b.ipdom.label if b.ipdom else "-", b.ctl_dev_store, b.ctl_sync)
"""


def test_ipdom_without_a_path_to_the_exit_is_deterministic():
    """A block that cannot reach a `ret` has no junction (Lean IR/CFG.lean `ipdoms`): its
    region runs to the end, whatever the string hash seed. It used to be the first candidate
    in set order, so region extents changed with PYTHONHASHSEED."""
    import os
    import subprocess
    import sys
    from pathlib import Path
    code = _IPDOMS.format(tests=str(Path(__file__).parents[1]), here=str(Path(__file__).parent))
    outs = []
    for seed in ("1", "2", "3", "4"):
        env = dict(os.environ, PYTHONHASHSEED=seed)
        outs.append(subprocess.run([sys.executable, "-c", code], env=env, check=True,
                                   capture_output=True, text=True, timeout=120).stdout)
    assert len(set(outs)) == 1, outs
    ip = {line.split()[0]: line.split()[1] for line in outs[0].splitlines()}
    assert ip["0"] == "done"
    assert all(ip[b] == "-" for b in ("head", "wr", "skip", "join", "back")), ip


# a value stored to a thread-memory slot whose low 4 bytes are then overwritten with generated
# bits (%z of LOAD_GEN plus 200), and loaded back: its bytes mix a stored Bad and generated data
MIXED_SLOT = """  %slot = alloca {ty}, align 8
  store {ty} {val}, {ty}* %slot, align 8
  %lo = bitcast {ty}* %slot to i32*
  %v = add i32 %z, 200
  store i32 %v, i32* %lo, align 8
  %r = load {ty}, {ty}* %slot, align 8
"""


def test_oob_through_a_pointer_with_generated_bytes_is_suspect():
    """A pointer that left its buffer (gep-oob), half overwritten with generated bytes: the
    offset it reaches comes from the generated bits, so the oob-write is SUSPECT (Lean
    Sem/Rules.lean oobTier decides by the level of the address bits). It was DEFINITE: the load
    returned the stored Bad with its own taint."""
    from sem_ref import SemOptions
    ptr = "i32 addrspace(1)*"
    body = (LOAD_GEN + f"  %q = getelementptr inbounds i32, {ptr} %out, i64 100\n"
            + MIXED_SLOT.format(ty=ptr, val="%q")
            + f"  store i32 1, {ptr} %r, align 4\n  ret void")
    r = run(body, inp=False, options=SemOptions(fills=()))
    assert kinds(r) == [] and kinds(r, SUSPECT) == ["oob-write"]


def test_poison_with_generated_bytes_used_as_an_address_stays_definite():
    """Poison bytes mixed with generated ones are poison in every run: their use as an address
    is DEFINITE (Lean badUseTier), the oob access through it SUSPECT."""
    from sem_ref import SemOptions
    body = (LOAD_GEN + "  %g = zext i32 %gid to i64\n"
            "  %ov = add nsw i64 %g, 9223372036854775807\n"
            + MIXED_SLOT.format(ty="i64", val="%ov")
            + "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 %r\n"
            "  store i32 1, i32 addrspace(1)* %p, align 4\n  ret void")
    r = run(body, inp=False, options=SemOptions(fills=()))
    assert kinds(r) == ["int-overflow"]
    assert "memory address" in next(f.message for f in r.findings if f.tier == DEFINITE)
    assert "oob-write" in kinds(r, SUSPECT)


UNINIT_WORD = """  %a = alloca [4 x i32], align 4
  %e = getelementptr inbounds [4 x i32], [4 x i32]* %a, i64 0, i64 1
  store i32 5, i32* %e, align 4
  %e0 = getelementptr inbounds [4 x i32], [4 x i32]* %a, i64 0, i64 0
  %g = load i32, i32* %e0, align 4
"""
GEP_OOB_BY_UNINIT = UNINIT_WORD + """  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 100
  %p = getelementptr inbounds i32, i32 addrspace(1)* %p0, i32 %g
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
SDIV_UNINIT = UNINIT_WORD + "  %x = or i32 %g, -2147483648\n  %v = sdiv i32 %x, -1\n" + STORE
APPROX_UNINIT = UNINIT_WORD + """  %f = sitofp i32 %g to float
  %h = fdiv fast float %f, 3.0
  %i = fptosi float %h to i32
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""


def test_oob_through_a_pointer_moved_by_uninitialised_bits_is_suspect():
    """A pointer that left its buffer (gep-oob) moved by an uninitialised index: the GPU's
    uninitialised word decides where the store lands (an index of -100 keeps it inside), so the
    oob-write is SUSPECT. It was DEFINITE: `comb` kept the gep-oob value and dropped the garbage
    (Lean Sem/MonitorSound.lean, `join_bitsExact`)."""
    r = run(GEP_OOB_BY_UNINIT)
    assert kinds(r) == [] and kinds(r, SUSPECT) == ["oob-write"]


def test_sdiv_overflow_of_an_uninitialised_dividend_is_suspect():
    """INT_MIN / -1 where the dividend is an uninitialised word with the sign bit set: the GPU's
    word decides whether it is INT_MIN, so the overflow is SUSPECT (Lean `divOverflowTier`)."""
    r = run(SDIV_UNINIT)
    assert kinds(r) == [] and kinds(r, SUSPECT) == ["div-by-zero"]


def test_approximate_result_of_garbage_is_suspect():
    """What the GPU returns for an approximate operation on garbage need not be garbage, so its
    use as an address is SUSPECT (`approx_shadow` taints the Bad; Lean `Sh.approx` too)."""
    r = run(APPROX_UNINIT)
    assert kinds(r) == [] and "uninit-read" in kinds(r, SUSPECT)


def test_vector_extract_bits_buggy_and_fixed():
    """Vector air.extract_bits (F11): buggy extracts an OOB index (DEFINITE oob-write),
    fixed masks it in bounds (clean)."""
    decl = "declare <2 x i32> @air.extract_bits.u.v2i32(<2 x i32>, <2 x i32>, <2 x i32>)\n"
    buggy = """  %v0 = insertelement <2 x i32> undef, i32 %gid, i32 0
  %v1 = insertelement <2 x i32> %v0, i32 80, i32 1
  %ex = call <2 x i32> @air.extract_bits.u.v2i32(<2 x i32> %v1, <2 x i32> <i32 0, i32 4>, <2 x i32> <i32 2, i32 4>)
  %idx = extractelement <2 x i32> %ex, i32 1
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
    fixed = buggy.replace("i32 80, i32 1", "i32 48, i32 1")  # 48 >> 4 = 3 (in bounds of 4-int out)
    assert kinds(run(buggy, extra=decl)) == ["oob-write"]
    assert kinds(run(fixed, extra=decl)) == []


def test_vector_insert_bits_buggy_and_fixed():
    """Vector air.insert_bits (F11): buggy inserts bits creating OOB index 5 (DEFINITE oob-write),
    fixed creates in-bounds index 3 (clean)."""
    decl = "declare <2 x i32> @air.insert_bits.v2i32(<2 x i32>, <2 x i32>, <2 x i32>, <2 x i32>)\n"
    buggy = """  %ins = call <2 x i32> @air.insert_bits.v2i32(<2 x i32> <i32 0, i32 1>, <2 x i32> <i32 1, i32 1>, <2 x i32> <i32 0, i32 2>, <2 x i32> <i32 1, i32 2>)
  %idx = extractelement <2 x i32> %ins, i32 1
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
    fixed = buggy.replace("<i32 0, i32 2>, <2 x i32> <i32 1, i32 2>",
                          "<i32 0, i32 1>, <2 x i32> <i32 1, i32 1>")  # 1 | (1 << 1) = 3
    assert kinds(run(buggy, extra=decl)) == ["oob-write"]
    assert kinds(run(fixed, extra=decl)) == []


def test_vector_with_overflow_buggy_and_fixed():
    """Vector llvm.uadd.with.overflow.v2i32 (F11): lane 1 overflows; buggy ignores the overflow
    bit and writes OOB via zext(ovf)+3=4, fixed guards on the overflow bit (clean)."""
    decl = "declare { <2 x i32>, <2 x i1> } @llvm.uadd.with.overflow.v2i32(<2 x i32>, <2 x i32>)\n"
    buggy = """  %r = call { <2 x i32>, <2 x i1> } @llvm.uadd.with.overflow.v2i32(<2 x i32> <i32 1, i32 -1>, <2 x i32> <i32 2, i32 2>)
  %ovfs = extractvalue { <2 x i32>, <2 x i1> } %r, 1
  %ov1 = extractelement <2 x i1> %ovfs, i32 1
  %o = zext i1 %ov1 to i32
  %idx = add i32 %o, 3
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
    fixed = """  %r = call { <2 x i32>, <2 x i1> } @llvm.uadd.with.overflow.v2i32(<2 x i32> <i32 1, i32 -1>, <2 x i32> <i32 2, i32 2>)
  %ovfs = extractvalue { <2 x i32>, <2 x i1> } %r, 1
  %ov1 = extractelement <2 x i1> %ovfs, i32 1
  br i1 %ov1, label %done, label %wr
wr:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 10
  store i32 1, i32 addrspace(1)* %p, align 4
  br label %done
done:
  ret void"""
    assert kinds(run(buggy, extra=decl)) == ["oob-write"]
    assert kinds(run(fixed, extra=decl)) == []


def test_vector_gep_buggy_and_fixed():
    """Vector GEP index (F11): scalar base + <2 x i32> index produces <2 x ptr>; buggy extracts
    lane 1 (index 4 -> DEFINITE oob-write), fixed extracts lane 1 (index 3 -> clean)."""
    buggy = """  %v0 = insertelement <2 x i32> undef, i32 %gid, i32 0
  %v1 = insertelement <2 x i32> %v0, i32 4, i32 1
  %ptrs = getelementptr inbounds i32, i32 addrspace(1)* %out, <2 x i32> %v1
  %p = extractelement <2 x i32 addrspace(1)*> %ptrs, i32 1
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
    fixed = buggy.replace("i32 4, i32 1", "i32 3, i32 1")
    assert kinds(run(buggy)) == ["oob-write"]
    assert kinds(run(fixed)) == []


def test_geom_and_packing_approx_intrinsics():
    """Geometry & packing AIR intrinsics (F7): kernels do not stop with unsupported; an
    independent exact OOB stays DEFINITE (and fixed is clean), while an OOB whose address
    depends on the APPROX result stays SUSPECT (never a false DEFINITE)."""
    decls = (
        "declare float @air.length.v3f32(<3 x float>)\n"
        "declare <3 x float> @air.normalize.v3f32(<3 x float>)\n"
        "declare <3 x float> @air.cross.v3f32(<3 x float>, <3 x float>)\n"
        "declare i32 @air.pack.unorm4x8.v4f32(<4 x float>)\n"
        "declare <4 x float> @air.unpack.unorm4x8.v4f32(i32)\n"
    )
    prefix = """  %l = call float @air.length.v3f32(<3 x float> <float 1.0, float 2.0, float 2.0>)
  %n = call <3 x float> @air.normalize.v3f32(<3 x float> <float 1.0, float 2.0, float 2.0>)
  %c = call <3 x float> @air.cross.v3f32(<3 x float> %n, <3 x float> <float 0.0, float 1.0, float 0.0>)
  %pk = call i32 @air.pack.unorm4x8.v4f32(<4 x float> <float 0.5, float 0.25, float 0.75, float 1.0>)
  %up = call <4 x float> @air.unpack.unorm4x8.v4f32(i32 %pk)
"""
    # 1. Exact OOB index after geom/pack calls -> DEFINITE; in-bounds -> clean.
    buggy_exact = prefix + """  %i = add i32 %gid, 4
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 %pk, i32 addrspace(1)* %p, align 4
  ret void"""
    fixed_exact = prefix + """  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %pk, i32 addrspace(1)* %p, align 4
  ret void"""
    assert kinds(run(buggy_exact, extra=decls)) == ["oob-write"]
    assert kinds(run(fixed_exact, extra=decls)) == []

    # 2. Address depending on APPROX pack/length result -> SUSPECT only (no false DEFINITE).
    approx_addr = prefix + """  %i = add i32 %pk, 10
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
    r_apx = run(approx_addr, extra=decls)
    assert kinds(r_apx) == [] and kinds(r_apx, SUSPECT) == ["oob-write"]


def test_packed_float_fp8_exact_unpack_and_pack():
    """OCP packed float intrinsics (`air.unpack.f.pn*`/`air.pack.f.pn*`) evaluate bit-exactly
    and never fall into the APPROX `air.pack.*` stub: an OOB driven by an unpacked FP8 E4M3
    value (0x48 = 4.0) is DEFINITE, while an in-bounds value (0x38 = 1.0) is clean."""
    decls = (
        "declare <4 x float> @air.unpack.f.pn4e4m3.f.v4f32(<4 x i8>)\n"
        "declare <4 x i8> @air.pack.f.pn4e4m3.f.v4f32(<4 x float>, i8, i8)\n"
    )
    prefix = """  %uf = call <4 x float> @air.unpack.f.pn4e4m3.f.v4f32(<4 x i8> <i8 72, i8 56, i8 56, i8 56>)
  %pk = call <4 x i8> @air.pack.f.pn4e4m3.f.v4f32(<4 x float> %uf, i8 0, i8 1)
  %uf2 = call <4 x float> @air.unpack.f.pn4e4m3.f.v4f32(<4 x i8> %pk)
"""
    buggy = prefix + """  %f0 = extractelement <4 x float> %uf2, i32 0
  %idx = fptosi float %f0 to i32
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
    fixed = prefix + """  %f1 = extractelement <4 x float> %uf2, i32 1
  %idx = fptosi float %f1 to i32
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
    assert kinds(run(buggy, extra=decls)) == ["oob-write"]
    assert kinds(run(fixed, extra=decls)) == []


def test_bf16_atomic_width_is_two_bytes():
    """Regression for A8: `air.atomic.global.*.bf16` width must be 16 bits (2 bytes), not 0."""
    decls = "declare bfloat @air.atomic.global.add.bf16(bfloat addrspace(1)*, bfloat, i32, i32, i1)\n"
    # Buffer %out has 4 bytes (n=1 i32); byte offset 3 leaves 1 byte -> 2-byte bf16 atomic is OOB;
    # byte offset 2 leaves 2 bytes (2-byte aligned) -> clean.
    buggy = """  %raw = bitcast i32 addrspace(1)* %out to i8 addrspace(1)*
  %p8 = getelementptr inbounds i8, i8 addrspace(1)* %raw, i32 3
  %pbf = bitcast i8 addrspace(1)* %p8 to bfloat addrspace(1)*
  %r = call bfloat @air.atomic.global.add.bf16(bfloat addrspace(1)* %pbf, bfloat 0xR3F80, i32 0, i32 2, i1 true)
  ret void"""
    fixed = """  %raw = bitcast i32 addrspace(1)* %out to i8 addrspace(1)*
  %p8 = getelementptr inbounds i8, i8 addrspace(1)* %raw, i32 2
  %pbf = bitcast i8 addrspace(1)* %p8 to bfloat addrspace(1)*
  %r = call bfloat @air.atomic.global.add.bf16(bfloat addrspace(1)* %pbf, bfloat 0xR3F80, i32 0, i32 2, i1 true)
  ret void"""
    r_bug = run(buggy, n=1, extra=decls)
    assert any(f.kind == "oob-write" and f.details.get("bytes") == 2 for f in r_bug.findings), r_bug.findings
    assert run(fixed, n=1, extra=decls).findings == []


def test_system_coherent_and_device_coherent_load_store():
    """F1: MSL 3.2 coherent load/store (`air.load.{system,device}_coherent.*` and
    `air.store.{system,device}_coherent.*`) model reads and writes bit-exactly with OOB checks."""
    decls = (
        "declare i32 @air.load.system_coherent.volatile.i32.p1i32(i32 addrspace(1)*)\n"
        "declare void @air.store.system_coherent.volatile.i32.p1i32(i32, i32 addrspace(1)*)\n"
        "declare i32 @air.load.device_coherent.i32.p1i32(i32 addrspace(1)*)\n"
        "declare void @air.store.device_coherent.i32.p1i32(i32, i32 addrspace(1)*)\n"
    )
    buggy_sys = """  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %v = call i32 @air.load.system_coherent.volatile.i32.p1i32(i32 addrspace(1)* %p0)
  %o = add i32 %v, 1
  %i = add i32 %gid, 4
  %p1 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  call void @air.store.system_coherent.volatile.i32.p1i32(i32 %o, i32 addrspace(1)* %p1)
  ret void"""
    fixed_sys = """  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %v = call i32 @air.load.system_coherent.volatile.i32.p1i32(i32 addrspace(1)* %p0)
  %o = add i32 %v, 1
  %p1 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  call void @air.store.system_coherent.volatile.i32.p1i32(i32 %o, i32 addrspace(1)* %p1)
  ret void"""
    r_bug = run(buggy_sys, extra=decls)
    assert r_bug.unsupported is None and kinds(r_bug) == ["oob-write"], r_bug.findings
    r_fix = run(fixed_sys, extra=decls)
    assert r_fix.unsupported is None and r_fix.findings == [], r_fix.findings

    buggy_dev = """  %i = add i32 %gid, 4
  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %i
  %v = call i32 @air.load.device_coherent.i32.p1i32(i32 addrspace(1)* %p0)
  %p1 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  call void @air.store.device_coherent.i32.p1i32(i32 %v, i32 addrspace(1)* %p1)
  ret void"""
    fixed_dev = """  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %v = call i32 @air.load.device_coherent.i32.p1i32(i32 addrspace(1)* %p0)
  %p1 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  call void @air.store.device_coherent.i32.p1i32(i32 %v, i32 addrspace(1)* %p1)
  ret void"""
    r_dbug = run(buggy_dev, extra=decls)
    assert r_dbug.unsupported is None and kinds(r_dbug) == ["oob-read"], r_dbug.findings
    r_dfix = run(fixed_dev, extra=decls)
    assert r_dfix.unsupported is None and r_dfix.findings == [], r_dfix.findings


@pytest.mark.parametrize(
    "op,vec,want",
    [
        ("add", "<i32 1, i32 2, i32 3, i32 4>", 10),
        ("mul", "<i32 1, i32 2, i32 3, i32 2>", 12),
        ("and", "<i32 15, i32 14, i32 13, i32 12>", 12),
        ("or", "<i32 1, i32 2, i32 4, i32 0>", 7),
        ("xor", "<i32 15, i32 3, i32 4, i32 0>", 8),
        ("smin", "<i32 10, i32 -1, i32 5, i32 8>", -1),
        ("smax", "<i32 -5, i32 6, i32 2, i32 -1>", 6),
        ("umin", "<i32 10, i32 5, i32 8, i32 9>", 5),
        ("umax", "<i32 1, i32 7, i32 3, i32 2>", 7),
    ],
)
def test_llvm_vector_reduce_int_buggy_and_fixed(op, vec, want):
    """F6: integer `llvm.vector.reduce.*` is bit-exact: OOB indexed by reduction result is DEFINITE,
    in-bounds is clean, and `sem_ref` / Lean match."""
    decl = f"declare i32 @llvm.vector.reduce.{op}.v4i32(<4 x i32>)\n"
    body_bug = (
        f"  %r = call i32 @llvm.vector.reduce.{op}.v4i32(<4 x i32> {vec})\n"
        "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %r\n"
        "  store i32 %r, i32 addrspace(1)* %p, align 4\n"
        "  ret void"
    )
    body_fix = (
        f"  %r = call i32 @llvm.vector.reduce.{op}.v4i32(<4 x i32> {vec})\n"
        "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid\n"
        "  store i32 %r, i32 addrspace(1)* %p, align 4\n"
        "  ret void"
    )
    r_bug = run(body_bug, n=1, extra=decl)
    assert r_bug.unsupported is None and kinds(r_bug) == ["oob-write"], (op, r_bug.findings)
    r_fix = run(body_fix, n=1, extra=decl)
    assert r_fix.unsupported is None and r_fix.findings == [], (op, r_fix.findings)
    if r_fix.buffers_out:
        assert int(out(r_fix)[0]) == want


@pytest.mark.parametrize(
    "op,sig,call_args",
    [
        ("fadd", "(float, <4 x float>)", "float 1.0, <4 x float> <float 1.0, float 2.0, float 3.0, float 4.0>"),
        ("fmul", "(float, <4 x float>)", "float 1.0, <4 x float> <float 2.0, float 2.0, float 2.0, float 1.0>"),
        ("fmin", "(<4 x float>)", "<4 x float> <float 8.0, float 5.0, float 6.0, float 7.0>"),
        ("fmax", "(<4 x float>)", "<4 x float> <float 1.0, float 5.0, float 3.0, float 2.0>"),
        ("fminimum", "(<4 x float>)", "<4 x float> <float 8.0, float 5.0, float 6.0, float 7.0>"),
        ("fmaximum", "(<4 x float>)", "<4 x float> <float 1.0, float 5.0, float 3.0, float 2.0>"),
    ],
)
def test_llvm_vector_reduce_float_buggy_and_fixed(op, sig, call_args):
    """F6: float `llvm.vector.reduce.*` is supported and conservatively approximate (SUSPECT OOB,
    clean in-bounds, 0 unsupported stops)."""
    decl = f"declare float @llvm.vector.reduce.{op}.v4f32{sig}\n"
    body_oob = (
        f"  %r = call float @llvm.vector.reduce.{op}.v4f32({call_args})\n"
        "  %i = fptosi float %r to i32\n"
        "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i\n"
        "  store i32 %i, i32 addrspace(1)* %p, align 4\n"
        "  ret void"
    )
    body_fix = (
        f"  %r = call float @llvm.vector.reduce.{op}.v4f32({call_args})\n"
        "  %i = fptosi float %r to i32\n"
        "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid\n"
        "  store i32 %i, i32 addrspace(1)* %p, align 4\n"
        "  ret void"
    )
    r_oob = run(body_oob, n=1, extra=decl)
    assert r_oob.unsupported is None and kinds(r_oob) == [] and kinds(r_oob, SUSPECT) == ["oob-write"]
    r_fix = run(body_fix, n=1, extra=decl)
    assert r_fix.unsupported is None and r_fix.findings == []


def test_llvm_minimum_maximum_nearbyint_roundeven_powi_buggy_and_fixed(tmp_path):
    """F6: `llvm.nearbyint`/`roundeven` (exact round-to-even + `airlean-check` verified),
    `llvm.minimum`/`maximum` (IEEE 754-2019 NaN-propagating, approximate), and `llvm.powi`."""
    import json

    from air_ref import air_file

    from airlean.engine import verify
    from airlean.lean import stageb as leanstageb

    decls = (
        "declare float @llvm.nearbyint.f32(float)\n"
        "declare float @llvm.roundeven.f32(float)\n"
        "declare float @llvm.minimum.f32(float, float)\n"
        "declare float @llvm.maximum.f32(float, float)\n"
        "declare float @llvm.powi.f32.i32(float, i32)\n"
    )
    # 1. nearbyint(2.5)=2.0 + roundeven(3.5)=4.0 -> 6 -> DEFINITE OOB on 4-elem buffer, VERIFIED!
    body_rnd_bug = (
        "  %a = call float @llvm.nearbyint.f32(float 2.5)\n"
        "  %b = call float @llvm.roundeven.f32(float 3.5)\n"
        "  %s = fadd float %a, %b\n"
        "  %i = fptosi float %s to i32\n"
        "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i\n"
        "  store i32 %i, i32 addrspace(1)* %p, align 4\n"
        "  ret void"
    )
    body_rnd_fix = (
        "  %a = call float @llvm.nearbyint.f32(float 2.5)\n"
        "  %b = call float @llvm.roundeven.f32(float 3.5)\n"
        "  %s = fadd float %a, %b\n"
        "  %i = fptosi float %s to i32\n"
        "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid\n"
        "  store i32 %i, i32 addrspace(1)* %p, align 4\n"
        "  ret void"
    )
    r_rb = run(body_rnd_bug, n=1, extra=decls)
    assert r_rb.unsupported is None and kinds(r_rb) == ["oob-write"], r_rb.findings
    r_rf = run(body_rnd_fix, n=1, extra=decls)
    assert r_rf.unsupported is None and r_rf.findings == []
    if r_rf.buffers_out:
        assert int(out(r_rf)[0]) == 6

    m_rb = mod(body_rnd_bug, decls)
    ll_rb = str(air_file(m_rb))
    d_rb = Dispatch(
        kernel="k", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
        pid=1, seq=0,
        buffers=[
            BufferBinding(0, 16, buffer_id="0x1", alloc_length=16, data=bytes(16), data_valid=True),
            BufferBinding(1, 16, buffer_id="0x2", alloc_length=16, data=bytes(16), data_valid=True),
        ],
    )
    rl = leanstageb.run_dispatch(ll_rb, d_rb)
    (f0,) = [f for f in rl.findings if f.kind == "oob-write" and f.tier == DEFINITE]
    rec = tmp_path / "rnd.jsonl"
    rec.write_text(d_rb.to_json() + "\n")
    lines = verify.dispatch_lines(rec, {d_rb.key()})
    cert = verify.certificate(f0, d_rb, d_rb, ll_rb, rec, lines[d_rb.key()])
    cp = tmp_path / "rnd.cert.json"
    cp.write_text(json.dumps(cert))
    assert verify.lean_check(cp)[0] == verify.VERIFIED

    # 2. minimum / maximum: NaN propagation & approximate OOB (SUSPECT), clean in-bounds
    body_mm = (
        "  %m0 = call float @llvm.minimum.f32(float 1.0, float 0x7FF8000000000000)\n"
        "  %m1 = call float @llvm.maximum.f32(float 5.0, float 7.0)\n"
        "  %i = fptosi float %m1 to i32\n"
        "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i\n"
        "  %n = fcmp uno float %m0, %m0\n"
        "  %nz = zext i1 %n to i32\n"
        "  store i32 %nz, i32 addrspace(1)* %p, align 4\n"
        "  ret void"
    )
    r_mm = run(body_mm, n=1, extra=decls)
    assert r_mm.unsupported is None and kinds(r_mm) == [] and kinds(r_mm, SUSPECT) == ["oob-write"]

    # 3. powi(2.0, 3) = 8.0 -> approximate OOB (SUSPECT), clean in-bounds
    body_pi_oob = (
        "  %v = call float @llvm.powi.f32.i32(float 2.0, i32 3)\n"
        "  %i = fptosi float %v to i32\n"
        "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i\n"
        "  store i32 %i, i32 addrspace(1)* %p, align 4\n"
        "  ret void"
    )
    body_pi_fix = (
        "  %v = call float @llvm.powi.f32.i32(float -2.0, i32 3)\n"
        "  %i = fptosi float %v to i32\n"
        "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid\n"
        "  store i32 %i, i32 addrspace(1)* %p, align 4\n"
        "  ret void"
    )
    r_pb = run(body_pi_oob, n=1, extra=decls)
    assert r_pb.unsupported is None and kinds(r_pb) == [] and kinds(r_pb, SUSPECT) == ["oob-write"]
    r_pf = run(body_pi_fix, n=1, extra=decls)
    assert r_pf.unsupported is None and r_pf.findings == []
    if r_pf.buffers_out:
        assert int(out(r_pf)[0]) == -8


def test_f3_constant_write_and_generic_addrspacecast(tmp_path):
    """F3: cross-space/generic `addrspacecast` (`addrspace(0)`/`addrspace(4)`) preserves buffer
    provenance across device, threadgroup, constant, and private memory, and writes to read-only
    `constant` (`addrspace(2)`) memory are enforced as DEFINITE `constant-write` + `airlean-check`
    `verified` (even after casting `addrspace(2)` -> `addrspace(1)` or generic)."""
    import json

    from airlean.engine import verify
    from airlean.lean import stageb as leanstageb

    def _cert_run(body, extra="", n=4):
        m = mod(body, extra)
        ll = str(air_file(m))
        d = Dispatch(
            kernel="k", dispatch_kind="threads", grid=(n, 1, 1), threads_per_threadgroup=(n, 1, 1),
            pid=1, seq=0,
            buffers=[
                BufferBinding(0, n * 4, buffer_id="0x1", alloc_length=n * 4, data=bytes(n * 4), data_valid=True),
                BufferBinding(1, n * 4, buffer_id="0x2", alloc_length=n * 4, data=bytes(n * 4), data_valid=True),
            ],
        )
        return m, ll, d

    def _verify(tag, f, d, ll):
        rec = tmp_path / f"{tag}.jsonl"
        rec.write_text(d.to_json() + "\n")
        lines = verify.dispatch_lines(rec, {d.key()})
        cert = verify.certificate(f, d, d, ll, rec, lines[d.key()])
        cp = tmp_path / f"{tag}.cert.json"
        cp.write_text(json.dumps(cert))
        verdict, why = verify.lean_check(cp)
        assert verdict == verify.VERIFIED, why

    c_glob = "@cg = internal addrspace(2) constant [4 x i32] [i32 10, i32 20, i32 30, i32 40], align 4\n"

    # 1. Direct write to constant (addrspace(2)) -> DEFINITE constant-write + VERIFIED; read -> clean
    body_cw_direct = (
        "  %p = getelementptr inbounds [4 x i32], [4 x i32] addrspace(2)* @cg, i32 0, i32 %gid\n"
        "  store i32 99, i32 addrspace(2)* %p, align 4\n"
        "  ret void"
    )
    body_cw_read = (
        "  %p = getelementptr inbounds [4 x i32], [4 x i32] addrspace(2)* @cg, i32 0, i32 %gid\n"
        "  %v = load i32, i32 addrspace(2)* %p, align 4\n"
        "  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid\n"
        "  store i32 %v, i32 addrspace(1)* %q, align 4\n"
        "  ret void"
    )
    r_cw_bug = run(body_cw_direct, extra=c_glob)
    assert r_cw_bug.unsupported is None
    assert any(f.kind == "oob-write" and f.tier == DEFINITE and f.details.get("rule") == "constant-write"
               for f in r_cw_bug.findings), r_cw_bug.findings
    r_cw_ok = run(body_cw_read, extra=c_glob)
    assert r_cw_ok.unsupported is None and r_cw_ok.findings == []

    m_cw, ll_cw, d_cw = _cert_run(body_cw_direct, c_glob, n=1)
    rl_cw = leanstageb.run_dispatch(ll_cw, d_cw)
    f_cw = next(f for f in rl_cw.findings if f.details.get("rule") == "constant-write" and f.tier == DEFINITE)
    _verify("f3_cw_direct", f_cw, d_cw, ll_cw)

    # 2. Cross-space addrspacecast from constant (2) -> device (1) and generic (4) still enforces constant-write
    for dst_as in (1, 4):
        body_cast_cw = (
            "  %p = getelementptr inbounds [4 x i32], [4 x i32] addrspace(2)* @cg, i32 0, i32 %gid\n"
            f"  %q = addrspacecast i32 addrspace(2)* %p to i32 addrspace({dst_as})*\n"
            f"  store i32 7, i32 addrspace({dst_as})* %q, align 4\n"
            "  ret void"
        )
        r_ccw = run(body_cast_cw, extra=c_glob, n=1)
        assert r_ccw.unsupported is None
        assert any(f.kind == "oob-write" and f.tier == DEFINITE and f.details.get("rule") == "constant-write"
                   for f in r_ccw.findings), r_ccw.findings
        _, ll_ccw, d_ccw = _cert_run(body_cast_cw, c_glob, n=1)
        rl_ccw = leanstageb.run_dispatch(ll_ccw, d_ccw)
        f_ccw = next(f for f in rl_ccw.findings if f.details.get("rule") == "constant-write" and f.tier == DEFINITE)
        _verify(f"f3_cw_as{dst_as}", f_ccw, d_ccw, ll_ccw)

    # 3. Generic addrspacecast from device (1) -> generic (0) and (4): preserves bounds + VERIFIED
    for gen_ty in ("i32*", "i32 addrspace(4)*"):
        body_gen_oob = (
            f"  %gp = addrspacecast i32 addrspace(1)* %out to {gen_ty}\n"
            "  %i = add i32 %gid, 4\n"
            f"  %q = getelementptr inbounds i32, {gen_ty} %gp, i32 %i\n"
            f"  store i32 1, {gen_ty} %q, align 4\n"
            "  ret void"
        )
        body_gen_ok = (
            f"  %gp = addrspacecast i32 addrspace(1)* %out to {gen_ty}\n"
            f"  %q = getelementptr inbounds i32, {gen_ty} %gp, i32 %gid\n"
            f"  store i32 5, {gen_ty} %q, align 4\n"
            "  ret void"
        )
        r_gb = run(body_gen_oob)
        assert r_gb.unsupported is None and kinds(r_gb) == ["oob-write"], r_gb.findings
        r_gf = run(body_gen_ok)
        assert r_gf.unsupported is None and r_gf.findings == [], r_gf.findings
        _, ll_gb, d_gb = _cert_run(body_gen_oob)
        rl_gb = leanstageb.run_dispatch(ll_gb, d_gb)
        f_gb = next(f for f in rl_gb.findings if f.kind == "oob-write" and f.tier == DEFINITE)
        _verify(f"f3_dev_gen_{'4' if '4' in gen_ty else '0'}", f_gb, d_gb, ll_gb)

    # 4. Generic addrspacecast from threadgroup (3) -> addrspace(4) & private alloca (0) -> addrspace(4)
    tg_decl = "@tg4 = internal addrspace(3) global [4 x i32] undef, align 4\n"
    body_tg_oob = (
        "  %p0 = getelementptr inbounds [4 x i32], [4 x i32] addrspace(3)* @tg4, i32 0, i32 0\n"
        "  %gp = addrspacecast i32 addrspace(3)* %p0 to i32 addrspace(4)*\n"
        "  %i = add i32 %gid, 4\n"
        "  %q = getelementptr inbounds i32, i32 addrspace(4)* %gp, i32 %i\n"
        "  store i32 3, i32 addrspace(4)* %q, align 4\n"
        "  ret void"
    )
    body_tg_ok = (
        "  %p0 = getelementptr inbounds [4 x i32], [4 x i32] addrspace(3)* @tg4, i32 0, i32 0\n"
        "  %gp = addrspacecast i32 addrspace(3)* %p0 to i32 addrspace(4)*\n"
        "  %q = getelementptr inbounds i32, i32 addrspace(4)* %gp, i32 %gid\n"
        "  store i32 3, i32 addrspace(4)* %q, align 4\n"
        "  ret void"
    )
    assert kinds(run(body_tg_oob, extra=tg_decl)) == ["oob-write"]
    assert run(body_tg_ok, extra=tg_decl).findings == []

    body_priv_ok = (
        "  %a = alloca [2 x i32], align 4\n"
        "  %p0 = getelementptr inbounds [2 x i32], [2 x i32]* %a, i32 0, i32 0\n"
        "  %gp = addrspacecast i32* %p0 to i32 addrspace(4)*\n"
        "  store i32 11, i32 addrspace(4)* %gp, align 4\n"
        "  %v = load i32, i32 addrspace(4)* %gp, align 4\n"
        "  %o = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid\n"
        "  store i32 %v, i32 addrspace(1)* %o, align 4\n"
        "  ret void"
    )
    body_priv_oob = (
        "  %a = alloca [2 x i32], align 4\n"
        "  %p0 = getelementptr inbounds [2 x i32], [2 x i32]* %a, i32 0, i32 0\n"
        "  %gp = addrspacecast i32* %p0 to i32 addrspace(4)*\n"
        "  %q = getelementptr inbounds i32, i32 addrspace(4)* %gp, i32 5\n"
        "  store i32 11, i32 addrspace(4)* %q, align 4\n"
        "  ret void"
    )
    r_po = run(body_priv_ok, n=1)
    assert r_po.unsupported is None and r_po.findings == []
    if r_po.buffers_out:
        assert int(out(r_po)[0]) == 11
    r_pb = run(body_priv_oob, n=1)
    assert r_pb.unsupported is None and kinds(r_pb) == ["oob-write"]

    # 5. Storing a device pointer into private memory and reloading it as generic i32 addrspace(4)*
    body_reload_oob = (
        "  %slot = alloca i32 addrspace(4)*, align 8\n"
        "  %gp = addrspacecast i32 addrspace(1)* %out to i32 addrspace(4)*\n"
        "  store i32 addrspace(4)* %gp, i32 addrspace(4)** %slot, align 8\n"
        "  %lp = load i32 addrspace(4)*, i32 addrspace(4)** %slot, align 8\n"
        "  %q = getelementptr inbounds i32, i32 addrspace(4)* %lp, i32 4\n"
        "  store i32 1, i32 addrspace(4)* %q, align 4\n"
        "  ret void"
    )
    r_rl = run(body_reload_oob, n=1)
    assert r_rl.unsupported is None and kinds(r_rl) == ["oob-write"], r_rl.findings
    _, ll_rl, d_rl = _cert_run(body_reload_oob, n=1)
    rl_rl = leanstageb.run_dispatch(ll_rl, d_rl)
    f_rl = next(f for f in rl_rl.findings if f.kind == "oob-write" and f.tier == DEFINITE)
    _verify("f3_reload_gen4", f_rl, d_rl, ll_rl)
