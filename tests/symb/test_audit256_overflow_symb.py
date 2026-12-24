"""Audit-256 / Wave 6-C regression tests for Overflow, Nan/ShadowRun, and Stage C Symb soundness:

1. P0-4 (`Overflow/DemandedGuard.lean`): 2-phi cycle propagation of `cyc` in `shrunkInPhi`/`zextInPhi`.
2. T1-bug1 (`Overflow/Lower.lean`): `computeRoots` non-convergence fail-closed to `mixed`/unknown,
   and `resolveRoot` never collapsing `mixed` (`some none`) into `unvisited` (`none`) at casts.
3. T1-bug2 (`Overflow/AccumBounds.lean`): `detectIntAccums` skips non-constant `initVal` instead of
   defaulting to 0, and respects subtraction polarity (`sub` vs `add`) on signed 32-bit bounds.
4. T1-bug5 (`Nan/ShadowRun.lean`): `recordLane` / `lane` detect `-inf - (-inf)` / `+inf + (-inf)`
   infinity cancellation and FTZ subnormal-flush `0/0` NaN precursors.
5. P0-14 / T1-bug6 / T1-bug7 (`Symb/Engine.lean`, `Symb/Exec.lean`, `Symb/Encode.lean`):
   - `amemGet` merges poison across overlapping cells on width mismatch / interior offset and marks
     `"poison-overlap-imprecise"`.
   - `fromValM` marks `"concretized-poison-undef"` on `.poison` / `.undef`.
   - `amemLoad` checks alignment for symbolic offsets (`al > 1`), falling back to step-1 or marking
     `"symbolic-unaligned-offset"`.
   - `POISON_CAP` marks `"poison-cap-truncated"`.
   - `Symb/Encode.lean` `checkProgFlavor` / `Prog.encodeChecked` fail-closed post-lowering gate.
"""
from __future__ import annotations

import struct
import subprocess

import numpy as np
import pytest
from air_ref import air_file
from air_ref.parse import parse_module
from test_sem_ir import DECLS, DL, HDR, MD
from test_symb import IR_DECLS

from airlean.checks import overflow
from airlean.dispatch import BufferBinding, Dispatch
from airlean.lean import nan as nanlean
from airlean.paths import REPO
from airlean.symb import check_all_threads

pytestmark = [pytest.mark.lean]

LEAN_DIR = REPO / "lean"


def _kmeta_buf_tid(kname: str, elem_ty: str = "float", elem_sz: int = 4) -> str:
    return f"""
!air.kernel = !{{!0}}
!0 = !{{void ({elem_ty} addrspace(1)*, i32)* @{kname}, !1, !2}}
!1 = !{{}}
!2 = !{{!3, !4}}
!3 = !{{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 {elem_sz}, !"air.arg_type_align_size", i32 {elem_sz}, !"air.arg_type_name", !"{elem_ty}*", !"air.arg_name", !"out"}}
!4 = !{{i32 1, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"tid"}}
"""


def _kmeta_two_bufs(kname: str) -> str:
    return f"""
!air.kernel = !{{!0}}
!0 = !{{void (i32 addrspace(1)*, i32 addrspace(1)*, i32)* @{kname}, !1, !2}}
!1 = !{{}}
!2 = !{{!3, !4, !5}}
!3 = !{{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int*", !"air.arg_name", !"a"}}
!4 = !{{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int*", !"air.arg_name", !"b"}}
!5 = !{{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"tid"}}
"""


def _kmeta_accum(kname: str, extra_param: bool = False) -> str:
    if extra_param:
        return f"""
!air.kernel = !{{!0}}
!0 = !{{void (i8 addrspace(1)*, i8 addrspace(1)*, i32 addrspace(1)*, i32, i32)* @{kname}, !1, !2}}
!1 = !{{}}
!2 = !{{!3, !4, !5, !6, !7}}
!3 = !{{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 1, !"air.arg_type_align_size", i32 1, !"air.arg_type_name", !"char*", !"air.arg_name", !"a"}}
!4 = !{{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 1, !"air.arg_type_align_size", i32 1, !"air.arg_type_name", !"char*", !"air.arg_name", !"b"}}
!5 = !{{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int*", !"air.arg_name", !"out"}}
!6 = !{{i32 3, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"tid"}}
!7 = !{{i32 4, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"init"}}
"""
    return f"""
!air.kernel = !{{!0}}
!0 = !{{void (i8 addrspace(1)*, i8 addrspace(1)*, i32 addrspace(1)*, i32)* @{kname}, !1, !2}}
!1 = !{{}}
!2 = !{{!3, !4, !5, !6}}
!3 = !{{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 1, !"air.arg_type_align_size", i32 1, !"air.arg_type_name", !"char*", !"air.arg_name", !"a"}}
!4 = !{{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 1, !"air.arg_type_align_size", i32 1, !"air.arg_type_name", !"char*", !"air.arg_name", !"b"}}
!5 = !{{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int*", !"air.arg_name", !"out"}}
!6 = !{{i32 3, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"tid"}}
"""


def _symb_case(body: str, n: int = 4):
    src = DL + HDR + body + "\n}\n" + IR_DECLS + DECLS + MD
    mod = parse_module(src, "audit256.ll")
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(n, 1, 1),
        threads_per_threadgroup=(n, 1, 1),
        buffers=[
            BufferBinding(0, n * 4, data=np.zeros(n, np.int32).tobytes(), data_valid=True),
            BufferBinding(1, n * 4, data=np.arange(n, dtype=np.int32).tobytes(), data_valid=True),
        ],
    )
    return mod, d


def _nan_launch(body: str, in_vals: tuple[float, ...], ftz: bool = True):
    n = len(in_vals)
    src = (
        DL
        + "define void @k(float addrspace(1)* %out, float addrspace(1)* %in, i32 %gid) {\nentry:\n"
        + body
        + "\n  ret void\n}\n"
        + """
!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, float addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float*", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float*", !"air.arg_name", !"in"}
!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
!air.compile_options = !{!6}
!6 = !{!"air.compile.denorms_disable"}
"""
    )
    if not ftz:
        src = src.replace('!6 = !{!"air.compile.denorms_disable"}', '!6 = !{!"air.compile.fast_math_disable"}')
    mod = parse_module(src, "audit256_nan.ll")
    in_bytes = b"".join(struct.pack("<f", v) for v in in_vals)
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(n, 1, 1),
        threads_per_threadgroup=(n, 1, 1),
        buffers=[
            BufferBinding(0, n * 4, data=b"\x00" * (n * 4), data_valid=True),
            BufferBinding(1, n * 4, data=in_bytes, data_valid=True),
        ],
    )
    return mod, d


# ---------------------------------------------------------------------------
# 1. P0-4: 2-phi cycle propagation in DemandedGuard.lean
# ---------------------------------------------------------------------------


def test_p0_4_two_phi_cycle_downgrades_shrunk_shift_conservatively():
    """P0-4: a 2-phi cycle adding a shrunk constant (`2^29`) on every iteration feeds `shl i32 %p1, 2`.
    Because `shrunkInPhi` threads `cyc` across `%p2 -> %p1`, `shrunkIn` returns `none` (instead of
    `some 1`), so a 2-iteration wrap (`2 * 2^29 = 2^30`, shifted by 2 -> wraps `i32`) is downgraded
    conservatively with `"demanded-bits shrunk constant"` rather than falsely reported DEFINITE."""
    ir = (
        DL
        + """
define void @k_twophi_shrunk(float addrspace(1)* %out, i32 %tid) {
entry:
  br label %header
header:
  %i = phi i32 [ 0, %entry ], [ %i.next, %latch ]
  %p1 = phi i32 [ 0, %entry ], [ %step, %latch ]
  br label %mid
mid:
  %p2 = phi i32 [ %p1, %header ]
  br label %latch
latch:
  %step = add i32 %p2, 536870912
  %i.next = add i32 %i, 1
  %cmp = icmp ult i32 %i.next, 2
  br i1 %cmp, label %header, label %exit
exit:
  %sh = shl i32 %step, 2
  %idx = add i32 %sh, %tid
  %idx64 = zext i32 %idx to i64
  %ptr = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx64
  store float 1.0, float addrspace(1)* %ptr, align 4
  ret void
}
"""
        + _kmeta_buf_tid("k_twophi_shrunk")
    )
    (ans,) = overflow.lean_run([
        {
            "kernel": "k_twophi_shrunk",
            "text": ir,
            "recorded": True,
            "tptg": [4, 1, 1],
            "tgpg": [1, 1, 1],
            "tpg": [4, 1, 1],
        }
    ])
    assert ans.get("error") is None and ans["checked"], ans
    (store,) = ans["accesses"]
    assert store["definite"] is False, store
    assert "demanded-bits shrunk constant" in store["undecided_reasons"], store


# ---------------------------------------------------------------------------
# 2. T1-bug1: computeRoots convergence & mixed-vs-unvisited at casts
# ---------------------------------------------------------------------------


def test_t1_bug1_compute_roots_mixed_cast_and_nonconvergence():
    """T1-bug1: (a) a cast of a mixed pointer (`select` of two buffers) never resurrects a single
    buffer root via `.join |>.orElse`, and (b) a >65-step reverse-ordered pointer chain that does
    not converge within 64 iterations fails closed to `mixed`/unknown."""
    # (a) mixed select -> bitcast: must have 0 single-buffer accesses
    ir_mixed = (
        DL
        + """
define void @k_mixed_cast(i32 addrspace(1)* %a, i32 addrspace(1)* %b, i32 %tid) {
entry:
  %c = icmp eq i32 %tid, 0
  %sel = select i1 %c, i32 addrspace(1)* %a, i32 addrspace(1)* %b
  %bc = bitcast i32 addrspace(1)* %sel to i32 addrspace(1)*
  %idx64 = zext i32 %tid to i64
  %p = getelementptr inbounds i32, i32 addrspace(1)* %bc, i64 %idx64
  store i32 %tid, i32 addrspace(1)* %p, align 4
  ret void
}
"""
        + _kmeta_two_bufs("k_mixed_cast")
    )
    (ans_mixed,) = overflow.lean_run([{"kernel": "k_mixed_cast", "text": ir_mixed}])
    assert ans_mixed.get("error") is None and ans_mixed["checked"], ans_mixed
    assert ans_mixed["accesses"] == [], ans_mixed

    # (b) 70-step chain of bitcasts emitted in reverse block order so each forward pass of
    # `computeRoots` advances only 1 hop (> 64 iterations -> fails closed to mixed/none)
    n_hops = 70
    blocks = ["entry:\n  br label %b0\n"]
    # Emit blocks in reverse order b69..b0 after entry so one forward pass propagates at most 1 hop.
    for k in range(n_hops - 1, -1, -1):
        src = "%a" if k == 0 else f"%p{k - 1}"
        nxt = f"%b{k + 1}" if k + 1 < n_hops else "%exit"
        blocks.append(
            f"b{k}:\n"
            f"  %p{k} = bitcast i32 addrspace(1)* {src} to i32 addrspace(1)*\n"
            f"  br label {nxt}\n"
        )
    blocks.append(
        f"exit:\n"
        f"  %idx64 = zext i32 %tid to i64\n"
        f"  %q = getelementptr inbounds i32, i32 addrspace(1)* %p{n_hops - 1}, i64 %idx64\n"
        f"  store i32 %tid, i32 addrspace(1)* %q, align 4\n"
        f"  ret void\n"
    )
    ir_chain = (
        DL
        + "define void @k_deep_chain(i32 addrspace(1)* %a, i32 addrspace(1)* %b, i32 %tid) {\n"
        + "".join(blocks)
        + "}\n"
        + _kmeta_two_bufs("k_deep_chain")
    )
    (ans_chain,) = overflow.lean_run([{"kernel": "k_deep_chain", "text": ir_chain}])
    assert ans_chain.get("error") is None and ans_chain["checked"], ans_chain
    # Non-convergence fails closed: instruction-defined pointer roots become `none` (mixed),
    # so the store through `%p69` is not misattributed to a single buffer.
    assert ans_chain["accesses"] == [], ans_chain


# ---------------------------------------------------------------------------
# 3. T1-bug2: AccumBounds non-constant initVal & subtraction polarity
# ---------------------------------------------------------------------------


def _accum_kernel(
    kname: str,
    trip_count: int,
    *,
    op: str = "add",
    ext: str = "sext",
    init_expr: str = "0",
    extra_init_param: bool = False,
) -> str:
    params = (
        "i8 addrspace(1)* %a, i8 addrspace(1)* %b, i32 addrspace(1)* %out, i32 %tid, i32 %init"
        if extra_init_param
        else "i8 addrspace(1)* %a, i8 addrspace(1)* %b, i32 addrspace(1)* %out, i32 %tid"
    )
    return (
        DL
        + f"""
define void @{kname}({params}) {{
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i.next, %loop ]
  %acc = phi i32 [ {init_expr}, %entry ], [ %acc.next, %loop ]
  %i64 = zext i32 %i to i64
  %pa = getelementptr inbounds i8, i8 addrspace(1)* %a, i64 %i64
  %pb = getelementptr inbounds i8, i8 addrspace(1)* %b, i64 %i64
  %va = load i8, i8 addrspace(1)* %pa, align 1
  %vb = load i8, i8 addrspace(1)* %pb, align 1
  %va32 = {ext} i8 %va to i32
  %vb32 = {ext} i8 %vb to i32
  %prod = mul i32 %va32, %vb32
  %acc.next = {op} i32 %acc, %prod
  %i.next = add i32 %i, 1
  %cmp = icmp slt i32 %i.next, {trip_count}
  br i1 %cmp, label %loop, label %exit
exit:
  %tid64 = zext i32 %tid to i64
  %po = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 %tid64
  store i32 %acc.next, i32 addrspace(1)* %po, align 4
  ret void
}}
"""
        + _kmeta_accum(kname, extra_param=extra_init_param)
    )


def test_t1_bug2_nonconst_init_skipped_and_sub_polarity_respected():
    """T1-bug2:
    (a) Non-constant `initVal` (`%init` param) is skipped rather than defaulted to 0 (no false SAFE).
    (b) `i8 * i8 -> i32` with `init = 0, K = 131072`: `add` overflows (`+2^31 > i32Max` -> SUSPECT),
        while `sub` stays in `[-2^31, 2130706432]` (`exceeds = False`, NOT SUSPECT), and `sub` at
        `K = 131073` underflows (`-2147500032 < i32Min` -> SUSPECT with `witness_step = -16384`).
    (c) `u8 * u8 -> i32` with `init = -100000, K = 33025`: `add` does not exceed, while `sub`
        underflows `i32Min` -> SUSPECT with `witness_step = -65025`."""
    reqs = [
        {
            "kernel": "k_nonconst_init",
            "text": _accum_kernel("k_nonconst_init", 10, init_expr="%init", extra_init_param=True),
        },
        {
            "kernel": "k_i8_add_131072",
            "text": _accum_kernel("k_i8_add_131072", 131072, op="add", ext="sext", init_expr="0"),
        },
        {
            "kernel": "k_i8_sub_131072",
            "text": _accum_kernel("k_i8_sub_131072", 131072, op="sub", ext="sext", init_expr="0"),
        },
        {
            "kernel": "k_i8_sub_131073",
            "text": _accum_kernel("k_i8_sub_131073", 131073, op="sub", ext="sext", init_expr="0"),
        },
        {
            "kernel": "k_u8_add_neg",
            "text": _accum_kernel("k_u8_add_neg", 33025, op="add", ext="zext", init_expr="-100000"),
        },
        {
            "kernel": "k_u8_sub_neg",
            "text": _accum_kernel("k_u8_sub_neg", 33025, op="sub", ext="zext", init_expr="-100000"),
        },
    ]
    r_nc, r_i8_add, r_i8_sub_ok, r_i8_sub_ovf, r_u8_add, r_u8_sub = overflow.lean_run(reqs)

    # (a) Non-constant initVal skipped (never falsely claimed SAFE with init=0)
    assert r_nc["accum_checks"] == [], r_nc

    # (b) i8*i8 add vs sub at K=131072 and K=131073
    (c_add,) = r_i8_add["accum_checks"]
    assert c_add["exceeds"] is True and c_add["verdict"] == "suspect", c_add
    assert c_add["witness_step"] == 16384 and c_add["witness_end"] == 1 << 31, c_add

    (c_sub_ok,) = r_i8_sub_ok["accum_checks"]
    assert c_sub_ok["step_lo"] == -16384 and c_sub_ok["step_hi"] == 16256, c_sub_ok
    assert c_sub_ok["exceeds"] is False and c_sub_ok["verdict"] != "suspect", c_sub_ok

    (c_sub_ovf,) = r_i8_sub_ovf["accum_checks"]
    assert c_sub_ovf["exceeds"] is True and c_sub_ovf["verdict"] == "suspect", c_sub_ovf
    assert c_sub_ovf["witness_step"] == -16384 and c_sub_ovf["witness_end"] == -131073 * 16384, c_sub_ovf

    # (c) u8*u8 with negative initVal=-100000: add stays in bounds, sub underflows i32Min
    (c_u8_add,) = r_u8_add["accum_checks"]
    assert c_u8_add["exceeds"] is False and c_u8_add["verdict"] != "suspect", c_u8_add

    (c_u8_sub,) = r_u8_sub["accum_checks"]
    assert c_u8_sub["step_lo"] == -65025 and c_u8_sub["step_hi"] == 0, c_u8_sub
    assert c_u8_sub["exceeds"] is True and c_u8_sub["verdict"] == "suspect", c_u8_sub
    assert c_u8_sub["witness_step"] == -65025 and c_u8_sub["witness_end"] == -100000 - 33025 * 65025, c_u8_sub


# ---------------------------------------------------------------------------
# 4. T1-bug5: Nan/ShadowRun infinity cancellation & FTZ 0/0 precursors
# ---------------------------------------------------------------------------


def test_t1_bug5_shadowrun_inf_cancel_and_ftz_subnormal_precursors():
    """T1-bug5: `Nan/ShadowRun` emits `"nan-precursor"` for:
    (a) `-inf - (-inf)` cancellation (`fsub` of same-sign infinities),
    (b) `+inf + (-inf)` cancellation (`fadd` of opposite-sign infinities),
    (c) `fdiv` of FTZ-flushed subnormals producing `0/0 = NaN`,
    and does NOT emit `"nan-precursor"` on clean twins (`-inf - (+inf)` or `0.0 / 0.0`)."""
    load_x = (
        "  %g64 = zext i32 %gid to i64\n"
        "  %pi = getelementptr inbounds float, float addrspace(1)* %in, i64 %g64\n"
        "  %x = load float, float addrspace(1)* %pi, align 4\n"
    )
    store_v = (
        "  %po = getelementptr inbounds float, float addrspace(1)* %out, i64 %g64\n"
        "  store float %v, float addrspace(1)* %po, align 4\n"
    )

    # (a) -inf - (-inf) -> NaN (via finite-shadow overflow to -inf in half)
    body_fsub_ninf = (
        load_x
        + "  %h = fptrunc float %x to half\n"
        + "  %neg = fmul half %h, -300.0\n"
        + "  %d = fsub half %neg, %neg\n"
        + "  %v = fpext half %d to float\n"
        + store_v
    )
    m_a, d_a = _nan_launch(body_fsub_ninf, (300.0,))
    r_a = nanlean.observe(air_file(m_a), d_a, "precision")
    assert r_a["stopped"] is None, r_a
    nans_a = [p for p in r_a["precursors"] if p["tag"] == "nan-precursor"]
    assert len(nans_a) == 1 and nans_a[0]["op"] == "fsub" and nans_a[0]["detail"] == "inf-cancel", r_a["precursors"]

    # (b) +inf + (-inf) -> NaN
    body_fadd_opp = (
        load_x
        + "  %h = fptrunc float %x to half\n"
        + "  %pos = fmul half %h, 300.0\n"
        + "  %neg = fmul half %h, -300.0\n"
        + "  %d = fadd half %pos, %neg\n"
        + "  %v = fpext half %d to float\n"
        + store_v
    )
    m_b, d_b = _nan_launch(body_fadd_opp, (300.0,))
    r_b = nanlean.observe(air_file(m_b), d_b, "precision")
    assert r_b["stopped"] is None, r_b
    nans_b = [p for p in r_b["precursors"] if p["tag"] == "nan-precursor"]
    assert len(nans_b) == 1 and nans_b[0]["op"] == "fadd" and nans_b[0]["detail"] == "inf-cancel", r_b["precursors"]

    # Clean twin: -inf - (+inf) = -inf (not NaN, not inf-cancel)
    body_no_cancel = (
        load_x
        + "  %h = fptrunc float %x to half\n"
        + "  %pos = fmul half %h, 300.0\n"
        + "  %neg = fmul half %h, -300.0\n"
        + "  %d = fsub half %neg, %pos\n"
        + "  %v = fpext half %d to float\n"
        + store_v
    )
    m_c, d_c = _nan_launch(body_no_cancel, (300.0,))
    r_c = nanlean.observe(air_file(m_c), d_c, "precision")
    assert not [p for p in r_c["precursors"] if p["tag"] == "nan-precursor"], r_c["precursors"]

    # (c) FTZ subnormal-flush 0/0 NaN precursor: subnormal / subnormal under FTZ
    subnormal = struct.unpack("<f", struct.pack("<I", 0x00000001))[0]
    body_ftz_div = load_x + "  %v = fdiv float %x, %x\n" + store_v
    m_d, d_d = _nan_launch(body_ftz_div, (subnormal,), ftz=True)
    r_d = nanlean.observe(air_file(m_d), d_d, "precision")
    assert r_d["stopped"] is None, r_d
    nans_d = [p for p in r_d["precursors"] if p["tag"] == "nan-precursor"]
    assert (
        len(nans_d) == 1 and nans_d[0]["op"] == "fdiv" and nans_d[0]["detail"] == "ftz-subnormal-zero-div-zero"
    ), r_d["precursors"]

    # Clean twin: plain 0.0 / 0.0 is NOT an FTZ subnormal flush
    m_z, d_z = _nan_launch(body_ftz_div, (0.0,), ftz=True)
    r_z = nanlean.observe(air_file(m_z), d_z, "precision")
    assert not [p for p in r_z["precursors"] if p["tag"] == "nan-precursor"], r_z["precursors"]


# ---------------------------------------------------------------------------
# 5. P0-14 / T1-bug6 / T1-bug7: Stage C Engine/Exec/Encode soundness
# ---------------------------------------------------------------------------


def test_p0_14_amem_get_overlapping_width_and_interior_offset_poison():
    """Stage C `amemGet` never silently drops poison when loading a narrower type (`cl.n != n`)
    or from an interior byte offset (`m.cells.get? o = none`)."""
    # Store poisoned i32 at offset 0 of alloca, load i8 at offset 1 (interior offset) -> branch
    body_interior = """entry:
  %a = alloca i32, align 4
  %ovf = add nsw i32 2147483647, %gid
  store i32 %ovf, i32* %a, align 4
  %a8 = bitcast i32* %a to i8*
  %p1 = getelementptr inbounds i8, i8* %a8, i64 1
  %b = load i8, i8* %p1, align 1
  %cond = icmp ne i8 %b, 0
  br i1 %cond, label %t, label %f
t:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void
f:
  ret void"""
    mod, d = _symb_case(body_interior)
    r = check_all_threads(air_file(mod), d, use_cache=False)
    assert r.verdict != "safe-for-this-launch", (r.verdict, r.stats, r.findings)
    reasons = r.stats.get("incomplete_reasons") or {}
    assert "poison-overlap-imprecise" in reasons or any(
        f.details.get("rule") == "int-overflow" for f in r.findings
    ), (r.verdict, reasons, r.findings)


def test_p0_14_from_val_marks_concretized_poison_undef():
    """Stage C `fromValM` marks `"concretized-poison-undef"` when concretizing `.undef`/`.poison`
    constants rather than silently substituting `zeroOf` and certifying `safe-for-this-launch`."""
    body_undef = """entry:
  %x = add i32 %gid, undef
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %x, i32 addrspace(1)* %p, align 4
  ret void"""
    mod, d = _symb_case(body_undef)
    r = check_all_threads(air_file(mod), d, use_cache=False)
    assert r.verdict == "incomplete", (r.verdict, r.stats)
    assert "concretized-poison-undef" in (r.stats.get("incomplete_reasons") or {}), r.stats


def test_t1_bug6_amem_load_unaligned_symbolic_offset():
    """Stage C `amemLoad` never silently skips unaligned offsets when `al > 1`:
    (a) small range (< 64) falls back to step-1 and catches poisoned cell at odd offset 1;
    (b) large range (>= 64) marks `"symbolic-unaligned-offset"` and refuses `safe-for-this-launch`."""
    # (a) Small range: store poisoned i8 at offset 1, load i32 align 4 at symbolic byte offset %gid
    body_small = """entry:
  %arr = alloca [16 x i8], align 4
  %base = getelementptr inbounds [16 x i8], [16 x i8]* %arr, i64 0, i64 0
  %ovf = add nsw i8 127, 1
  %p1 = getelementptr inbounds i8, i8* %base, i64 1
  store i8 %ovf, i8* %p1, align 1
  %off = zext i32 %gid to i64
  %ps = getelementptr inbounds i8, i8* %base, i64 %off
  %p32 = bitcast i8* %ps to i32*
  %v = load i32, i32* %p32, align 4
  %cond = icmp ne i32 %v, 0
  br i1 %cond, label %t, label %f
t:
  ret void
f:
  ret void"""
    mod_s, d_s = _symb_case(body_small, n=4)
    r_s = check_all_threads(air_file(mod_s), d_s, use_cache=False)
    assert r_s.verdict != "safe-for-this-launch", (r_s.verdict, r_s.stats, r_s.findings)

    # (b) Large range (>= 64 bytes): symbolic offset in [0, 79] with align 4 -> symbolic-unaligned-offset
    body_large = """entry:
  %arr = alloca [96 x i8], align 4
  %base = getelementptr inbounds [96 x i8], [96 x i8]* %arr, i64 0, i64 0
  %off = zext i32 %gid to i64
  %ps = getelementptr inbounds i8, i8* %base, i64 %off
  %p32 = bitcast i8* %ps to i32*
  %v = load i32, i32* %p32, align 4
  %po = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %po, align 4
  ret void"""
    mod_l, d_l = _symb_case(body_large, n=80)
    r_l = check_all_threads(air_file(mod_l), d_l, use_cache=False)
    assert r_l.verdict == "incomplete", (r_l.verdict, r_l.stats)
    assert "symbolic-unaligned-offset" in (r_l.stats.get("incomplete_reasons") or {}), r_l.stats


def test_t1_bug6_poison_cap_marks_truncated():
    """Stage C `pmerge` marks `"poison-cap-truncated"` whenever `POISON_CAP` (24) truncates poison."""
    lines = ["entry:", "  %pin = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid", "  %x = load i32, i32 addrspace(1)* %pin, align 4"]
    prev = "%x"
    for idx in range(26):
        cur = f"%p{idx}"
        # Distinct source lines, each potentially overflowing `add nsw` -> 26 distinct poison entries
        lines.append(f"  {cur} = add nsw i32 {prev}, %gid")
        prev = cur
    lines.append("  %po = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid")
    lines.append(f"  store i32 {prev}, i32 addrspace(1)* %po, align 4")
    lines.append("  ret void")
    mod, d = _symb_case("\n".join(lines), n=4)
    r = check_all_threads(air_file(mod), d, use_cache=False)
    assert r.verdict == "incomplete", (r.verdict, r.stats)
    assert "poison-cap-truncated" in (r.stats.get("incomplete_reasons") or {}), r.stats


def test_t1_bug7_encode_check_prog_flavor_gate_and_theorems():
    """T1-bug7: `Symb/Encode.lean` `checkProgFlavor` / `Prog.encodeChecked` accepts well-typed DAGs
    and rejects zero-width nodes, out-of-bounds extracts, width mismatches, non-1-bit ITE conditions,
    non-1-bit goals, and forward references fail-closed."""
    lean_script = r"""
import AIRLean.Symb.Encode
import AIRLean.Overflow.DemandedGuard
import AIRLean.Overflow.Lower
import AIRLean.Overflow.AccumBounds
import AIRLean.Nan.ShadowRun

open AIRLean.Symb

-- Valid program: var x : i8, eq(x, x) : i1, goal = node 1
def goodProg : Prog :=
  { nodes := #[
      { op := .var, w := 8 },
      { op := .eq, w := 1, aw := 8, a := .node 0, b := .node 0 }
    ],
    goal := .node 1 }

-- Malformed 1: zero-width node
def badZeroWidth : Prog :=
  { nodes := #[{ op := .var, w := 0 }], goal := .imm 1 }

-- Malformed 2: out-of-range extract (lo + w = 6 + 4 = 10 > aw = 8)
def badExtract : Prog :=
  { nodes := #[
      { op := .var, w := 8 },
      { op := .extract 6, w := 4, aw := 8, a := .node 0 }
    ],
    goal := .imm 1 }

-- Malformed 3: operand width mismatch (add w=16 reading i8 node 0)
def badWidthMismatch : Prog :=
  { nodes := #[
      { op := .var, w := 8 },
      { op := .add, w := 16, a := .node 0, b := .imm 1 }
    ],
    goal := .imm 1 }

-- Malformed 4: non-1-bit ITE condition
def badIteCond : Prog :=
  { nodes := #[
      { op := .var, w := 8 },
      { op := .ite, w := 8, c := .node 0, a := .imm 1, b := .imm 2 }
    ],
    goal := .imm 1 }

-- Malformed 5: non-1-bit goal node
def badGoalWidth : Prog :=
  { nodes := #[{ op := .var, w := 8 }], goal := .node 0 }

-- Malformed 6: forward reference (node 0 references node 1)
def badForwardRef : Prog :=
  { nodes := #[
      { op := .neg, w := 8, a := .node 1 },
      { op := .var, w := 8 }
    ],
    goal := .imm 1 }

example : checkProgFlavor goodProg = true := by decide
example : goodProg.encodeChecked.isSome = true := by decide
example : checkProgFlavor badZeroWidth = false := by decide
example : badZeroWidth.encodeChecked.isNone = true := by decide
example : checkProgFlavor badExtract = false := by decide
example : checkProgFlavor badWidthMismatch = false := by decide
example : checkProgFlavor badIteCond = false := by decide
example : checkProgFlavor badGoalWidth = false := by decide
example : checkProgFlavor badForwardRef = false := by decide

-- Spot-check headline theorem types exist in the compiled library
#check @AIRLean.Symb.checkProgFlavor_sound
#check @AIRLean.Symb.holds_of_check_flavor
#check @AIRLean.Symb.encodeChecked_some_holds
#check @AIRLean.Overflow.shrunkIn_two_phi_cycle_none
#check @AIRLean.Overflow.zextIn_two_phi_cycle_none
#check @AIRLean.Overflow.resolveRoot_mixed_stays_none
#check @AIRLean.Overflow.IntAccumSpec.negateStep_wf
#check @AIRLean.Overflow.accumExceedsSigned32B_negateStep_witness
#check @AIRLean.Nan.ShadowRun.unstableBranchLane_exact_false
#check @AIRLean.Nan.ShadowRun.nearOvf_iff
#check @AIRLean.Nan.ShadowRun.isInfCancel_fsub_neg_inf
#check @AIRLean.Nan.ShadowRun.isFtzZeroDivZero_subnormal_true
"""
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=lean_script,
        text=True,
        capture_output=True,
        cwd=LEAN_DIR,
        check=False,
    )
    assert proc.returncode == 0, f"Lean check failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
