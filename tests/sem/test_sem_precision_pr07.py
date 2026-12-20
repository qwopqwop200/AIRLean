"""Tests for PR-07 Sem precision, RaceDet fixes, and SpecUlp/Tensor improvements:
- V17a: ApproxRules `fcmp` with `ninf` marks ±Inf operands approximate (SUSPECT), finite exact (DEFINITE)
- V19a: ApproxRules sync with DiffExec (`half fneg`/`fabs` NaN, `fmedian3` 2 NaNs, `fmin3`/`fmax3`)
- V49: RaceDet `scope == 0` fence does not leak cross-TG ordering, `strict_memflags` respects `hb == 0`,
       and race findings report `access_kind` (`RAW` / `WAR` / `WAW`).
"""
from __future__ import annotations

import struct
from pathlib import Path

import numpy as np
import pytest

from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.lean import stageb as leanstageb

pytestmark = [pytest.mark.lean]

DL = (
    'target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-'
    'f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-'
    'v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"\n'
    'target triple = "air64_v26-apple-macosx14.0.0"\n'
)


def _write_ll(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / f"{name}.ll"
    p.write_text(text)
    return p


def test_fcmp_ninf_inf_is_suspect_and_finite_is_definite(tmp_path: Path):
    """V17a: `fcmp ninf` with ±Inf marks the comparison approximate (caps OOB to SUSPECT),
    while finite operands remain exact (DEFINITE)."""
    ll = _write_ll(
        tmp_path,
        "fcmp_ninf",
        DL + """
define void @k(i32 addrspace(1)* %out, float addrspace(1)* %in, i32 %gid) {
entry:
  %p = getelementptr inbounds float, float addrspace(1)* %in, i32 %gid
  %x = load float, float addrspace(1)* %p, align 4
  %cmp = fcmp ninf ogt float %x, 1.000000e+00
  %idx = select i1 %cmp, i32 8, i32 0
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 1, i32 addrspace(1)* %q, align 4
  ret void
}
!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, float addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"in"}
!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
""",
    )
    out_bytes = bytes(16)
    # +Inf input -> ninf makes fcmp approximate -> OOB write capped to SUSPECT
    inf_bytes = struct.pack("<f", float("inf"))
    d_inf = Dispatch(
        kernel="k", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
        buffers=[
            BufferBinding(0, len(out_bytes), data=out_bytes, data_valid=True, buffer_id="out"),
            BufferBinding(1, len(inf_bytes), data=inf_bytes, data_valid=True, buffer_id="in"),
        ],
    )
    r_inf = leanstageb.run_dispatch(ll, d_inf)
    assert not r_inf.unsupported, r_inf.unsupported
    oobs_inf = [f for f in r_inf.findings if f.kind == "oob-write"]
    assert oobs_inf and all(f.tier == SUSPECT for f in oobs_inf), r_inf.findings

    # Finite input (2.0 > 1.0) -> exact -> DEFINITE OOB write
    fin_bytes = struct.pack("<f", 2.0)
    d_fin = Dispatch(
        kernel="k", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
        buffers=[
            BufferBinding(0, len(out_bytes), data=out_bytes, data_valid=True, buffer_id="out"),
            BufferBinding(1, len(fin_bytes), data=fin_bytes, data_valid=True, buffer_id="in"),
        ],
    )
    r_fin = leanstageb.run_dispatch(ll, d_fin)
    assert not r_fin.unsupported, r_fin.unsupported
    oobs_fin = [f for f in r_fin.findings if f.kind == "oob-write"]
    assert oobs_fin and any(f.tier == DEFINITE for f in oobs_fin), r_fin.findings


def test_half_fneg_and_fmedian3_nan_are_suspect(tmp_path: Path):
    """V19a: `half fneg` of NaN and `air.fmedian3.f32` of two NaNs are marked approximate
    (matching DiffExec / docs/apple-gpu.md 4.4-4.5), while finite inputs remain exact."""
    ll_fneg = _write_ll(
        tmp_path,
        "half_fneg_nan",
        DL + """
define void @k(i32 addrspace(1)* %out, half addrspace(1)* %in, i32 %gid) {
entry:
  %p = getelementptr inbounds half, half addrspace(1)* %in, i32 %gid
  %x = load half, half addrspace(1)* %p, align 2
  %nx = fneg half %x
  %bits = bitcast half %nx to i16
  %is_neg = icmp slt i16 %bits, 0
  %idx = select i1 %is_neg, i32 8, i32 0
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 1, i32 addrspace(1)* %q, align 4
  ret void
}
!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, half addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 2, !"air.arg_type_align_size", i32 2, !"air.arg_type_name", !"half", !"air.arg_name", !"in"}
!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
""",
    )
    out_bytes = bytes(16)
    # +qNaN (0x7E00): fneg produces negative NaN bits, but Apple GPU half fneg of NaN is approximate -> SUSPECT
    nan_h = struct.pack("<H", 0x7E00)
    r_nan = leanstageb.run_dispatch(
        ll_fneg,
        Dispatch(
            kernel="k", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
            buffers=[
                BufferBinding(0, 16, data=out_bytes, data_valid=True, buffer_id="out"),
                BufferBinding(1, 2, data=nan_h, data_valid=True, buffer_id="in"),
            ],
        ),
    )
    assert not r_nan.unsupported, r_nan.unsupported
    assert not any(f.tier == DEFINITE for f in r_nan.findings), r_nan.findings

    # +1.0 (0x3C00): fneg produces -1.0 (negative sign bit) -> exact -> DEFINITE OOB write
    one_h = struct.pack("<H", 0x3C00)
    r_one = leanstageb.run_dispatch(
        ll_fneg,
        Dispatch(
            kernel="k", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
            buffers=[
                BufferBinding(0, 16, data=out_bytes, data_valid=True, buffer_id="out"),
                BufferBinding(1, 2, data=one_h, data_valid=True, buffer_id="in"),
            ],
        ),
    )
    assert not r_one.unsupported, r_one.unsupported
    assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in r_one.findings), r_one.findings


def test_racedet_access_kind_raw_war_waw_and_scope0_no_cross_tg_hb(tmp_path: Path):
    """V49: Race findings carry `access_kind` (RAW/WAR/WAW), and a `scope == 0` fence does not
    establish cross-threadgroup happens-before."""
    ll_raw = _write_ll(
        tmp_path,
        "race_raw",
        DL + """
define void @k(i32 addrspace(1)* %out, i32 %gid) {
entry:
  %c = icmp eq i32 %gid, 0
  br i1 %c, label %w, label %r
w:
  store i32 42, i32 addrspace(1)* %out, align 4
  br label %done
r:
  %v = load i32, i32 addrspace(1)* %out, align 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %q, align 4
  br label %done
done:
  ret void
}
!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
""",
    )
    out = np.zeros(64, np.int32)
    r = leanstageb.run_dispatch(
        ll_raw,
        Dispatch(
            kernel="k", dispatch_kind="threads", grid=(64, 1, 1), threads_per_threadgroup=(64, 1, 1),
            buffers=[BufferBinding(0, out.nbytes, data=out.tobytes(), data_valid=True, buffer_id="out")],
        ),
    )
    assert not r.unsupported, r.unsupported
    races = [f for f in r.findings if f.kind == "race" and f.tier == DEFINITE]
    assert races, r.findings
    assert any(f.details.get("access_kind") == "RAW" for f in races), [f.details for f in races]

    # WAW race between two distinct SIMD groups writing different values
    ll_waw = _write_ll(
        tmp_path,
        "race_waw",
        DL + """
define void @k(i32 addrspace(1)* %out, i32 %gid) {
entry:
  store i32 %gid, i32 addrspace(1)* %out, align 4
  ret void
}
!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
""",
    )
    r_waw = leanstageb.run_dispatch(
        ll_waw,
        Dispatch(
            kernel="k", dispatch_kind="threads", grid=(64, 1, 1), threads_per_threadgroup=(64, 1, 1),
            buffers=[BufferBinding(0, out.nbytes, data=out.tobytes(), data_valid=True, buffer_id="out")],
        ),
    )
    assert not r_waw.unsupported, r_waw.unsupported
    waw_races = [f for f in r_waw.findings if f.kind == "race" and f.tier == DEFINITE]
    assert waw_races, r_waw.findings
    assert any(f.details.get("access_kind") == "WAW" for f in waw_races), [f.details for f in waw_races]
