"""Audit-256 semantic regression pairs from Alive2, Lachesis, VerCors/TorchLean, and LKV.

Runs compact handwritten AIR modules through the production Lean stage B finder
(``airlean.lean.stageb.run_dispatch``) — needs neither a GPU nor the Metal toolchain:

  1. Alive2 ``BugList.md``:
     - ``select`` with one poison arm (non-selected clean vs selected poison arm).
     - ``shufflevector`` with an ``undef`` mask lane over a partially poisoned vector
       (clean lanes vs ``undef`` mask lane vs poisoned source lane).
  2. Lachesis early-exit barrier pattern:
     - Buggy: ``if (tid == 0) { smem[0] = 1; return; } threadgroup_barrier(); r = smem[0];``
       triggers ``barrier-divergence`` (SUSPECT on Apple GPUs, never silently clean).
     - Fixed: all threads reach ``threadgroup_barrier()`` before reading ``smem[0]``.
  3. VerCors / TorchLean ``-0.0f`` ReLU:
     - Buggy naive ReLU (``y < 0.0f ? 0.0f : y`` via ``fcmp olt``) preserves ``-0.0f``
       (sign bit 1), exposing an OOB write in a sign-bit consumer assuming non-negative sign bits.
     - Fixed ``air.fmax.f32(y, 0.0f)`` (and ``y <= 0.0f ? 0.0f : y`` control) canonicalizes
       ``-0.0f`` to ``+0.0f`` (sign bit 0) and stays clean.
  4. LKV sentinel ``-1`` indirect atomic & scatter bounds check:
     - Buggy unguarded indirect scatter store and ``air.atomic.global.add.i32`` with sentinel
       index ``-1`` trigger DEFINITE ``oob-write`` at byte offset ``-4``.
     - Fixed ``if (idx >= 0 && idx < N)`` guard skips sentinel ``-1`` and stays clean.
"""
from __future__ import annotations

from pathlib import Path

import numpy as np
import pytest

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.lean import stageb as leanstageb

DL = (
    'target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-'
    'f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-'
    'v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"\n'
    'target triple = "air64_v29-apple-macosx27.2.0"\n'
)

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
declare void @air.wg.barrier(i32, i32, i32)
declare float @air.fmax.f32(float, float)
declare i32 @air.atomic.global.add.i32(i32 addrspace(1)*, i32, i32, i32, i32, i1)
"""


def _write_ll(tmp_path: Path, name: str, body: str, *, extra: str = "") -> str:
    ll = tmp_path / f"{name}.ll"
    ll.write_text(DL + extra + HDR + body + "\n}\n" + DECLS + MD, encoding="utf-8")
    return str(ll)


def _run_air(
    tmp_path: Path,
    name: str,
    body: str,
    *,
    n: int = 4,
    inp: np.ndarray | None = None,
    out_arr: np.ndarray | None = None,
    extra: str = "",
    tptg: int | None = None,
):
    inp_arr = np.arange(n, dtype=np.int32) if inp is None else np.ascontiguousarray(inp)
    out_buf = np.zeros(n, dtype=np.int32) if out_arr is None else np.ascontiguousarray(out_arr)
    bufs = [
        BufferBinding(0, out_buf.nbytes, data=out_buf.tobytes(), data_valid=True, buffer_id="out"),
        BufferBinding(1, inp_arr.nbytes, data=inp_arr.tobytes(), data_valid=True, buffer_id="in"),
    ]
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(n, 1, 1),
        threads_per_threadgroup=(n if tptg is None else tptg, 1, 1),
        buffers=bufs,
    )
    r = leanstageb.run_dispatch(_write_ll(tmp_path, name, body, extra=extra), d)
    assert r.unsupported is None, r.unsupported
    return r


def _kinds(r, tier: str = DEFINITE) -> list[str]:
    return sorted({f.kind for f in r.findings if f.tier == tier})


def _strong(r) -> list[str]:
    return sorted({f.kind for f in r.findings if f.tier in (CONFIRMED, DEFINITE)})


# --------------------------------------------------------------------------- 1. Alive2 BugList.md


def test_alive2_select_non_selected_poison_arm_vs_selected_poison_arm(tmp_path: Path):
    """Alive2 ``BugList.md``: ``select`` MUST NOT propagate poison from the non-selected arm,
    and MUST propagate poison when the poisoned arm IS selected."""
    # Fixed/clean: %x overflows nsw for gid >= 1, but %c is false for gid >= 1 so %x is never chosen.
    clean_body = """entry:
  %x = add nsw i32 %gid, 2147483647
  %c = icmp eq i32 %gid, 0
  %v = select i1 %c, i32 %x, i32 7
  %i = and i32 %v, 3
  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %i
  %ld = load i32, i32 addrspace(1)* %ip, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %ld, i32 addrspace(1)* %op, align 4
  ret void"""
    r_clean = _run_air(tmp_path, "alive2_select_clean", clean_body, n=4)
    assert r_clean.findings == [], [(f.kind, f.tier, f.message) for f in r_clean.findings]

    # Buggy: %c selects the poisoned arm %x for gid >= 1 and uses it to index memory.
    buggy_body = """entry:
  %x = add nsw i32 %gid, 2147483647
  %c = icmp ne i32 %gid, 0
  %v = select i1 %c, i32 %x, i32 7
  %i = and i32 %v, 3
  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %i
  %ld = load i32, i32 addrspace(1)* %ip, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %ld, i32 addrspace(1)* %op, align 4
  ret void"""
    r_buggy = _run_air(tmp_path, "alive2_select_buggy", buggy_body, n=4)
    assert _kinds(r_buggy, DEFINITE) == ["int-overflow"], [
        (f.kind, f.tier, f.message) for f in r_buggy.findings
    ]


def test_alive2_shufflevector_undef_mask_over_partially_poisoned_vector(tmp_path: Path):
    """Alive2 ``BugList.md``: ``shufflevector`` with an ``undef`` mask lane over a partially
    poisoned vector keeps clean lanes clean, marks the ``undef`` mask lane ``undef``, and
    propagates poison only when the poisoned source lane is actually selected."""
    # Vector %v3 has lanes: [10 (clean), poison (add nsw INT_MAX + 1), 20 (clean), 30 (clean)]
    build_vec = """entry:
  %pois = add nsw i32 2147483647, 1
  %v0 = insertelement <4 x i32> <i32 10, i32 0, i32 20, i32 30>, i32 %pois, i32 1
"""
    # Fixed/clean: shuffle takes clean lanes [0, 2, 3, undef]; kernel only reads lanes 0..2.
    clean_body = (
        build_vec
        + """  %s = shufflevector <4 x i32> %v0, <4 x i32> undef, <4 x i32> <i32 0, i32 2, i32 3, i32 undef>
  %in_range = icmp ult i32 %gid, 3
  %lane = select i1 %in_range, i32 %gid, i32 0
  %val = extractelement <4 x i32> %s, i32 %lane
  %i = and i32 %val, 3
  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %i
  %ld = load i32, i32 addrspace(1)* %ip, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %ld, i32 addrspace(1)* %op, align 4
  ret void"""
    )
    r_clean = _run_air(tmp_path, "alive2_shuf_clean", clean_body, n=4)
    assert r_clean.findings == [], [(f.kind, f.tier, f.message) for f in r_clean.findings]

    # Buggy A: extracting the undef mask lane (lane 3) and using it as an address -> DEFINITE undef-use.
    buggy_undef_body = (
        build_vec
        + """  %s = shufflevector <4 x i32> %v0, <4 x i32> undef, <4 x i32> <i32 0, i32 2, i32 3, i32 undef>
  %u = extractelement <4 x i32> %s, i32 3
  %i = and i32 %u, 3
  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %i
  %ld = load i32, i32 addrspace(1)* %ip, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %ld, i32 addrspace(1)* %op, align 4
  ret void"""
    )
    r_undef = _run_air(tmp_path, "alive2_shuf_undef_bug", buggy_undef_body, n=4)
    assert _kinds(r_undef, DEFINITE) == ["undef-use"], [
        (f.kind, f.tier, f.message) for f in r_undef.findings
    ]

    # Buggy B: shuffle selects poisoned source lane 1 into lane 1; extracting it as address -> DEFINITE int-overflow.
    buggy_pois_body = (
        build_vec
        + """  %s = shufflevector <4 x i32> %v0, <4 x i32> undef, <4 x i32> <i32 0, i32 1, i32 2, i32 undef>
  %x = extractelement <4 x i32> %s, i32 1
  %i = and i32 %x, 3
  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %i
  %ld = load i32, i32 addrspace(1)* %ip, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %ld, i32 addrspace(1)* %op, align 4
  ret void"""
    )
    r_pois = _run_air(tmp_path, "alive2_shuf_pois_bug", buggy_pois_body, n=4)
    assert _kinds(r_pois, DEFINITE) == ["int-overflow"], [
        (f.kind, f.tier, f.message) for f in r_pois.findings
    ]


# --------------------------------------------------------------------------- 2. Lachesis early-exit barrier


def test_lachesis_early_exit_barrier_buggy_vs_fixed(tmp_path: Path):
    """Lachesis early-exit barrier pattern:
    ``if (tid == 0) { smem[0] = 1; return; } threadgroup_barrier(); r = smem[0];``

    Thread 0 exits before the barrier while sibling threads wait at it (SUSPECT
    ``barrier-divergence`` on Apple GPUs, never silently clean). Moving the ``return`` past the
    barrier makes the kernel clean with zero findings.
    """
    smem_decl = "@smem = internal addrspace(3) global [4 x i32] undef, align 4\n"

    buggy_body = """entry:
  %is0 = icmp eq i32 %gid, 0
  br i1 %is0, label %early, label %wait
early:
  %sp0 = getelementptr inbounds [4 x i32], [4 x i32] addrspace(3)* @smem, i32 0, i32 0
  store i32 1, i32 addrspace(3)* %sp0, align 4
  ret void
wait:
  call void @air.wg.barrier(i32 2, i32 1, i32 1)
  %sp1 = getelementptr inbounds [4 x i32], [4 x i32] addrspace(3)* @smem, i32 0, i32 0
  %r = load i32, i32 addrspace(3)* %sp1, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %r, i32 addrspace(1)* %op, align 4
  ret void"""
    r_buggy = _run_air(tmp_path, "lachesis_early_exit_bug", buggy_body, n=64, tptg=64, extra=smem_decl)
    assert "barrier-divergence" in {f.kind for f in r_buggy.findings}, [
        (f.kind, f.tier, f.message) for f in r_buggy.findings
    ]
    assert "barrier-divergence" in _kinds(r_buggy, SUSPECT)

    fixed_body = """entry:
  %is0 = icmp eq i32 %gid, 0
  br i1 %is0, label %write0, label %sync
write0:
  %sp0 = getelementptr inbounds [4 x i32], [4 x i32] addrspace(3)* @smem, i32 0, i32 0
  store i32 1, i32 addrspace(3)* %sp0, align 4
  br label %sync
sync:
  call void @air.wg.barrier(i32 2, i32 1, i32 1)
  br i1 %is0, label %done, label %read
read:
  %sp1 = getelementptr inbounds [4 x i32], [4 x i32] addrspace(3)* @smem, i32 0, i32 0
  %r = load i32, i32 addrspace(3)* %sp1, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %r, i32 addrspace(1)* %op, align 4
  br label %done
done:
  ret void"""
    r_fixed = _run_air(tmp_path, "lachesis_early_exit_ok", fixed_body, n=64, tptg=64, extra=smem_decl)
    assert r_fixed.findings == [], [(f.kind, f.tier, f.message) for f in r_fixed.findings]


# --------------------------------------------------------------------------- 3. VerCors / TorchLean -0.0f ReLU


def test_vercors_torchlean_neg_zero_relu_select_vs_fmax(tmp_path: Path):
    """VerCors/TorchLean ``-0.0f`` ReLU regression:
    ``y < 0.0f ? 0.0f : y`` (``fcmp olt``) preserves ``-0.0f`` (sign bit ``0x80000000``), whereas
    ``air.fmax.f32(y, 0.0f)`` (and ``y <= 0.0f ? 0.0f : y``) produces ``+0.0f`` (sign bit ``0``).
    A downstream sign-bit consumer assuming ReLU clears bit 31 goes OOB on ``-0.0f`` under naive
    ReLU (DEFINITE ``oob-write``) and stays clean under ``air.fmax.f32``.
    """
    # Inputs: [-0.0f, +0.0f, -1.5f, +2.5f]
    inp = np.array([-0.0, 0.0, -1.5, 2.5], dtype=np.float32)

    prefix = """entry:
  %fin = bitcast i32 addrspace(1)* %in to float addrspace(1)*
  %ip = getelementptr inbounds float, float addrspace(1)* %fin, i32 %gid
  %y = load float, float addrspace(1)* %ip, align 4
"""
    # Downstream sign-bit consumer: if ReLU leaked sign bit 1 (-0.0f), idx = gid + 4 (OOB for n=4).
    sink = """  %bits = bitcast float %r to i32
  %sign = lshr i32 %bits, 31
  %off = shl i32 %sign, 2
  %idx = add i32 %gid, %off
  %op = getelementptr i32, i32 addrspace(1)* %out, i32 %idx
  store i32 %bits, i32 addrspace(1)* %op, align 4
  ret void"""

    # Buggy: y < 0.0f ? 0.0f : y preserves -0.0f -> sign=1 -> idx=4 -> DEFINITE oob-write
    buggy_body = (
        prefix
        + """  %lt = fcmp olt float %y, 0.000000e+00
  %r = select i1 %lt, float 0.000000e+00, float %y
"""
        + sink
    )
    r_buggy = _run_air(tmp_path, "relu_neg_zero_bug", buggy_body, n=4, inp=inp)
    assert _kinds(r_buggy, DEFINITE) == ["oob-write"], [
        (f.kind, f.tier, f.message) for f in r_buggy.findings
    ]
    assert r_buggy.findings[0].details["offset"] == 16

    # Fixed: air.fmax.f32(y, +0.0f) returns +0.0f on -0.0f -> sign=0 -> clean
    fixed_fmax_body = prefix + "  %r = call float @air.fmax.f32(float %y, float 0.000000e+00)\n" + sink
    r_fmax = _run_air(tmp_path, "relu_neg_zero_fmax_ok", fixed_fmax_body, n=4, inp=inp)
    assert r_fmax.findings == [], [(f.kind, f.tier, f.message) for f in r_fmax.findings]

    # Control: y <= 0.0f ? 0.0f : y (fcmp ole) also canonicalizes -0.0f to +0.0f -> clean
    fixed_ole_body = (
        prefix
        + """  %le = fcmp ole float %y, 0.000000e+00
  %r = select i1 %le, float 0.000000e+00, float %y
"""
        + sink
    )
    r_ole = _run_air(tmp_path, "relu_neg_zero_ole_ok", fixed_ole_body, n=4, inp=inp)
    assert r_ole.findings == [], [(f.kind, f.tier, f.message) for f in r_ole.findings]


# --------------------------------------------------------------------------- 4. LKV sentinel -1 atomic/scatter


@pytest.mark.parametrize("mode", ["scatter", "atomic"])
def test_lkv_sentinel_neg1_indirect_scatter_and_atomic_bounds(tmp_path: Path, mode: str):
    """LKV sentinel ``-1`` indirect scatter/atomic bounds check:
    Buggy unguarded indirect write/atomic with index ``-1`` triggers DEFINITE ``oob-write`` at
    byte offset ``-4``; fixed ``if (idx >= 0 && idx < 4)`` guard skips sentinel ``-1`` cleanly.
    """
    indices = np.array([0, 1, -1, 2], dtype=np.int32)
    write_op = (
        "  store i32 1, i32 addrspace(1)* %op, align 4\n"
        if mode == "scatter"
        else "  %old = call i32 @air.atomic.global.add.i32(i32 addrspace(1)* %op, i32 1, i32 0, i32 2, i32 1, i1 false)\n"
    )

    buggy_body = (
        """entry:
  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %idx = load i32, i32 addrspace(1)* %ip, align 4
  %op = getelementptr i32, i32 addrspace(1)* %out, i32 %idx
"""
        + write_op
        + "  ret void"
    )
    r_buggy = _run_air(tmp_path, f"lkv_sentinel_{mode}_bug", buggy_body, n=4, inp=indices)
    assert _strong(r_buggy) == ["oob-write"], [
        (f.kind, f.tier, f.message) for f in r_buggy.findings
    ]
    oob = [f for f in r_buggy.findings if f.kind == "oob-write" and f.tier == DEFINITE]
    assert oob and oob[0].details["offset"] == -4

    fixed_body = (
        """entry:
  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %idx = load i32, i32 addrspace(1)* %ip, align 4
  %ge0 = icmp sge i32 %idx, 0
  %lt4 = icmp slt i32 %idx, 4
  %ok = and i1 %ge0, %lt4
  br i1 %ok, label %do_write, label %skip
do_write:
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
"""
        + write_op
        + """  br label %skip
skip:
  ret void"""
    )
    r_fixed = _run_air(tmp_path, f"lkv_sentinel_{mode}_ok", fixed_body, n=4, inp=indices)
    assert r_fixed.findings == [], [(f.kind, f.tier, f.message) for f in r_fixed.findings]
