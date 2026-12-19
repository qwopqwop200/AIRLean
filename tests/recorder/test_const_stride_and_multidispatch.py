"""Tests for - Dynamic constant-buffer stride/shape loads (`shape[dim]`/`strides[dim]`) in Overflow/Lower & Search
- Multi-dispatch `analyze_recording` detecting DEFINITE overflows on 2nd+ dispatches
- Removal of dead `AIRLEAN_OVF_SHARE` environment variable from docs.
"""
from __future__ import annotations

import json
import struct
import subprocess
from pathlib import Path

from airlean.checks import overflow
from airlean.dispatch import BufferBinding, BytesBinding, Dispatch
from airlean.lean.exe import require as require_lean_exe

OVERFLOWCHECK = require_lean_exe("overflowcheck", "I8 overflow tests")


def _ask(req: dict) -> dict:
    p = subprocess.run(
        [str(OVERFLOWCHECK)],
        input=json.dumps(req) + "\n",
        capture_output=True,
        text=True,
        check=True,
        timeout=60,
    )
    return json.loads(p.stdout.strip().splitlines()[-1])


def _dyn_const_meta(kname: str) -> str:
    return f"""
!air.kernel = !{{!0}}
!0 = !{{void (float addrspace(1)*, i32 addrspace(2)*, i32 addrspace(2)*, i32)* @{kname}, !1, !2}}
!1 = !{{}}
!2 = !{{!3, !4, !5, !6}}
!3 = !{{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}}
!4 = !{{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"strides"}}
!5 = !{{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"dim_buf"}}
!6 = !{{i32 3, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"tid"}}
"""


def test_dynamic_const_buffer_stride_load_buggy_and_clean_pair(tmp_path: Path):
    """Dynamic `strides[dim]` load from addrspace(2) must not become a false-clean .havoc
    and must produce a named const-leaf trigger in Search.lean."""
    buggy_ir = """
define void @k_dyn_stride(float addrspace(1)* %out, i32 addrspace(2)* %strides, i32 addrspace(2)* %dim_buf, i32 %tid) {
entry:
  %dim = load i32, i32 addrspace(2)* %dim_buf, align 4
  %dim64 = sext i32 %dim to i64
  %sp = getelementptr inbounds i32, i32 addrspace(2)* %strides, i64 %dim64
  %st = load i32, i32 addrspace(2)* %sp, align 4
  %mul = mul i32 %tid, %st
  %idx64 = sext i32 %mul to i64
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx64
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}
""" + _dyn_const_meta("k_dyn_stride")

    clean_ir = """
define void @k_dyn_stride(float addrspace(1)* %out, i32 addrspace(2)* %strides, i32 addrspace(2)* %dim_buf, i32 %tid) {
entry:
  %dim = load i32, i32 addrspace(2)* %dim_buf, align 4
  %dim64 = sext i32 %dim to i64
  %sp = getelementptr inbounds i32, i32 addrspace(2)* %strides, i64 %dim64
  %st = load i32, i32 addrspace(2)* %sp, align 4
  %t64 = zext i32 %tid to i64
  %s64 = sext i32 %st to i64
  %mul = mul i64 %t64, %s64
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %mul
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}
""" + _dyn_const_meta("k_dyn_stride")

    p_bug = tmp_path / "dyn_bug.ll"
    p_ok = tmp_path / "dyn_ok.ll"
    p_bug.write_text(buggy_ir)
    p_ok.write_text(clean_ir)

    a_bug = _ask({"air": str(p_bug), "kernel": "k_dyn_stride"})
    store_bug = [x for x in a_bug["accesses"] if x["kind"] == "store"]
    assert len(store_bug) == 1 and store_bug[0]["verdict"] == "maywrap", a_bug

    res_bug = overflow.analyze_ll(p_bug)
    assert len(res_bug) == 1 and res_bug[0].reports, res_bug
    trig = res_bug[0].reports[0]["trigger"]
    assert "strides[dim]" in trig, trig
    assert trig["strides[dim]"]["value"] >= 0, trig

    a_ok = _ask({"air": str(p_ok), "kernel": "k_dyn_stride"})
    store_ok = [x for x in a_ok["accesses"] if x["kind"] == "store"]
    assert len(store_ok) == 1 and store_ok[0]["verdict"] == "clean", a_ok
    res_ok = overflow.analyze_ll(p_ok)
    assert len(res_ok) == 1 and not res_ok[0].reports, res_ok


def test_analyze_recording_checks_second_and_later_dispatches(tmp_path: Path):
    """When dispatch #0 of a kernel has safe sizes and dispatch #1 overflows 32 bits,
    analyze_recording must detect the DEFINITE overflow on dispatch #1."""
    src = """
    #include <metal_stdlib>
    using namespace metal;
    kernel void k_multi(device float* out [[buffer(0)]],
                        constant const uint& stride [[buffer(1)]],
                        uint tid [[thread_position_in_grid]]) {
        uint idx = tid * stride;
        out[idx] = 1.0f;
    }
    """
    d0 = Dispatch(
        seq=0, kernel="k_multi", library_kind="source", source=src, origin="rec:pid=1",
        dispatch_kind="threads", grid=(16, 1, 1), threads_per_threadgroup=(16, 1, 1),
        buffers=[BufferBinding(0, 64, offset=0, buffer_id="0x1", alloc_length=64,
                               data=bytes(64), data_valid=True)],
        bytes_args=[BytesBinding(1, struct.pack("<I", 4))],
    )
    d1 = Dispatch(
        seq=1, kernel="k_multi", library_kind="source", source=src, origin="rec:pid=1",
        dispatch_kind="threads", grid=(65537, 1, 1), threads_per_threadgroup=(1, 1, 1),
        buffers=[BufferBinding(0, 64, offset=0, buffer_id="0x2", alloc_length=64,
                               data=bytes(64), data_valid=True)],
        bytes_args=[BytesBinding(1, struct.pack("<I", 65536))],
    )
    rec = tmp_path / "multi.jsonl"
    rec.write_text(d0.to_json() + "\n" + d1.to_json() + "\n")

    results = overflow.analyze_recording(rec)
    assert len(results) == 1, results
    kr = results[0]
    assert kr.lean_definite, kr
    assert any(item.get("dispatch_seq") == 1 for item in kr.lean_definite), kr.lean_definite
    assert any(item.get("recorded_grid") == [65537, 1, 1] for item in kr.lean_definite), kr.lean_definite


def test_dead_airlean_ovf_share_removed_from_docs():
    docs_text = (Path(__file__).resolve().parents[2] / "docs" / "usage.md").read_text()
    assert "AIRLEAN_OVF_SHARE" not in docs_text
