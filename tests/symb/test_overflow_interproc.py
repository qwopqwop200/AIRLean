"""Inter-procedural 32-bit index overflow audit tests.

Exercises Lean's `AIRLean.Overflow.Inline.inlineCalls` pass in `overflowcheck` on
buggy/fixed pairs across non-inlined helper boundaries (`__attribute__((noinline))`),
nested helper chains, recorded-launch DEFINITE detection, and recursive helper safety.
"""
from __future__ import annotations

import pytest

from airlean.air.compile import compile_metal
from airlean.checks import overflow
from airlean.lean import airinfo

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]

_INTERPROC_MSL = r"""
#include <metal_stdlib>
using namespace metal;

__attribute__((noinline))
static uint flat_idx_bug(uint row, uint stride, uint col) {
    return row * stride + col;
}

__attribute__((noinline))
static ulong flat_idx_fix(uint row, uint stride, uint col) {
    return ulong(row) * ulong(stride) + ulong(col);
}

kernel void k_ret_bug(device float* dst [[buffer(0)]],
                      constant uint& stride [[buffer(1)]],
                      uint2 tid [[thread_position_in_grid]]) {
    uint idx = flat_idx_bug(tid.y, stride, tid.x);
    dst[idx] = 1.0f;
}

kernel void k_ret_fix(device float* dst [[buffer(0)]],
                      constant uint& stride [[buffer(1)]],
                      uint2 tid [[thread_position_in_grid]]) {
    ulong idx = flat_idx_fix(tid.y, stride, tid.x);
    dst[idx] = 1.0f;
}

__attribute__((noinline))
static void write_at_bug(device float* dst, uint row, uint stride, uint col) {
    uint idx = row * stride + col;
    dst[idx] = 2.0f;
}

__attribute__((noinline))
static void write_at_fix(device float* dst, uint row, uint stride, uint col) {
    ulong idx = ulong(row) * ulong(stride) + ulong(col);
    dst[idx] = 2.0f;
}

kernel void k_store_bug(device float* dst [[buffer(0)]],
                        constant uint& stride [[buffer(1)]],
                        uint2 tid [[thread_position_in_grid]]) {
    write_at_bug(dst, tid.y, stride, tid.x);
}

kernel void k_store_fix(device float* dst [[buffer(0)]],
                        constant uint& stride [[buffer(1)]],
                        uint2 tid [[thread_position_in_grid]]) {
    write_at_fix(dst, tid.y, stride, tid.x);
}

__attribute__((noinline))
static uint mul_u32(uint a, uint b) {
    return a * b;
}

__attribute__((noinline))
static uint outer_idx_bug(uint row, uint stride, uint col) {
    return mul_u32(row, stride) + col;
}

__attribute__((noinline))
static ulong mul_u64(uint a, uint b) {
    return ulong(a) * ulong(b);
}

__attribute__((noinline))
static ulong outer_idx_fix(uint row, uint stride, uint col) {
    return mul_u64(row, stride) + ulong(col);
}

kernel void k_nested_bug(device float* dst [[buffer(0)]],
                         constant uint& stride [[buffer(1)]],
                         uint2 tid [[thread_position_in_grid]]) {
    uint idx = outer_idx_bug(tid.y, stride, tid.x);
    dst[idx] = 3.0f;
}

kernel void k_nested_fix(device float* dst [[buffer(0)]],
                         constant uint& stride [[buffer(1)]],
                         uint2 tid [[thread_position_in_grid]]) {
    ulong idx = outer_idx_fix(tid.y, stride, tid.x);
    dst[idx] = 3.0f;
}
"""

_RECURSIVE_LL = """
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32"
target triple = "air64-apple-macosx14.0.0"

define internal i32 @rec_helper(i32 %x) {
entry:
  %c = icmp eq i32 %x, 0
  br i1 %c, label %base, label %step
base:
  ret i32 0
step:
  %n = sub i32 %x, 1
  %r = call i32 @rec_helper(i32 %n)
  ret i32 %r
}

define void @k_rec(float addrspace(1)* %dst, i32 %tid) {
entry:
  %idx = call i32 @rec_helper(i32 %tid)
  %ext = zext i32 %idx to i64
  %p = getelementptr inbounds float, float addrspace(1)* %dst, i64 %ext
  store float 1.000000e+00, float addrspace(1)* %p, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, i32)* @k_rec, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"dst"}
!4 = !{i32 1, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"tid"}
"""


@pytest.fixture(scope="module")
def interproc_ll(tmp_path_factory) -> str:
    d = tmp_path_factory.mktemp("ovf_interproc")
    ll = compile_metal(text=_INTERPROC_MSL, out_dir=d)
    # Confirm Metal actually kept the noinline helper calls in the emitted AIR.
    txt = ll.read_text()
    assert "flat_idx_bug" in txt and "write_at_bug" in txt and "call " in txt
    return str(ll)


@pytest.mark.parametrize("bug_k,fix_k", [
    ("k_ret_bug", "k_ret_fix"),
    ("k_store_bug", "k_store_fix"),
    ("k_nested_bug", "k_nested_fix"),
])
def test_interproc_buggy_fixed_pairs_search_and_lean(interproc_ll, bug_k, fix_k):
    (r_bug, r_fix) = overflow.analyze_ll(interproc_ll, [bug_k, fix_k], budget_s=120.0)
    assert r_bug.error is None and r_bug.reports, f"expected overflow report for {bug_k}: {r_bug}"
    assert r_fix.error is None and not r_fix.reports, f"expected clean fix for {fix_k}: {r_fix}"
    # Verify the reported model actually wraps in Lean's thread runner.
    req = overflow.lean_request(interproc_ll, bug_k, airinfo.kernel(interproc_ll, bug_k),
                                witness=[x["model"] for x in r_bug.reports])
    (ans,) = overflow.lean_run([req])
    assert ans.get("error") is None and ans["checked"]
    assert any(run["found"] for run in ans["runs"])


def test_interproc_recorded_launch_is_definite_for_store_in_helper(interproc_ll):
    # stride = 1_048_576 (2^20), grid.y = 4097 => row 4096 * stride = 2^32 wraps in u32!
    # Buffer large enough so exact byte offset 4 * 2^32 = 16 GiB fits inside cap=64 GiB.
    launch = {
        "rec": {(1, 0, 32): 1 << 20},
        "tptg": (1, 1, 1),
        "tgpg": (1, 4097, 1),
        "tpg": (1, 4097, 1),
    }
    req_bug = overflow.lean_request(
        interproc_ll, "k_store_bug", airinfo.kernel(interproc_ll, "k_store_bug"),
        launch=launch, cap=1 << 36,
    )
    (ans_bug,) = overflow.lean_run([req_bug])
    assert ans_bug.get("error") is None and ans_bug["checked"]
    stores_bug = [a for a in ans_bug["accesses"] if a["kind"] == "store"]
    assert stores_bug and any(a["definite"] for a in stores_bug)

    # Fixed twin with the same huge launch must be clean (0 definite, 0 wrap).
    req_fix = overflow.lean_request(
        interproc_ll, "k_store_fix", airinfo.kernel(interproc_ll, "k_store_fix"),
        launch=launch, cap=1 << 36,
    )
    (ans_fix,) = overflow.lean_run([req_fix])
    assert ans_fix.get("error") is None and ans_fix["checked"]
    stores_fix = [a for a in ans_fix["accesses"] if a["kind"] == "store"]
    assert stores_fix and all(a["verdict"] == "clean" and not a["definite"] for a in stores_fix)


def test_recursive_helper_terminates_conservatively(tmp_path):
    ll = tmp_path / "rec.ll"
    ll.write_text(_RECURSIVE_LL)
    req = overflow.lean_request(str(ll), "k_rec", airinfo.kernel(str(ll), "k_rec"))
    (ans,) = overflow.lean_run([req])
    assert ans.get("error") is None and ans["checked"]
    # Recursive call is left opaque, so store stays conservative (never false DEFINITE).
    stores = [a for a in ans["accesses"] if a["kind"] == "store"]
    assert stores and not any(a["definite"] for a in stores)
