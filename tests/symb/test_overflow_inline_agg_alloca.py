"""Regression tests for - Overflow/Inline.lean block budget counts only added helper blocks (kernels >= 256 blocks still inline)
- OverflowCheck.lean searchKernel does not double-inline
- insertvalue/extractvalue aggregates, stack allocas, and uninlined helpers do not silently
 collapse to clean.havoc (false-clean), while clean 64-bit twins stay clean with zero FP.
"""
from __future__ import annotations

import json
import subprocess
from pathlib import Path

from airlean.checks import overflow
from airlean.lean.exe import require as require_lean_exe

OVERFLOWCHECK = require_lean_exe("overflowcheck", "I7 overflow tests")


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


def _kernel_meta(kname: str) -> str:
    return f"""
!air.kernel = !{{!0}}
!0 = !{{void (float addrspace(1)*, i32 addrspace(2)*, i32)* @{kname}, !1, !2}}
!1 = !{{}}
!2 = !{{!3, !4, !5}}
!3 = !{{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}}
!4 = !{{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"stride"}}
!5 = !{{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"tid"}}
"""


def test_large_kernel_over_256_blocks_still_inlines_helper(tmp_path: Path):
    """A kernel with >256 blocks must still inline a module helper (budget counts added blocks)."""
    blocks = ["entry:\n  br label %bb0\n"]
    for i in range(260):
        blocks.append(f"bb{i}:\n  br label %bb{i + 1}\n")

    def _module(buggy: bool) -> str:
        if buggy:
            helper = """
define internal i64 @idx_helper(i32 %tid, i32 %s) {
h_entry:
  %mul = mul i32 %tid, %s
  %ext = sext i32 %mul to i64
  ret i64 %ext
}
"""
        else:
            helper = """
define internal i64 @idx_helper(i32 %tid, i32 %s) {
h_entry:
  %t64 = zext i32 %tid to i64
  %s64 = sext i32 %s to i64
  %mul = mul i64 %t64, %s64
  ret i64 %mul
}
"""
        body = "".join(blocks) + """bb260:
  %s = load i32, i32 addrspace(2)* %stride, align 4
  %idx = call i64 @idx_helper(i32 %tid, i32 %s)
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
"""
        return (
            helper
            + f"\ndefine void @k_big(float addrspace(1)* %out, i32 addrspace(2)* %stride, i32 %tid) {{\n{body}}}\n"
            + _kernel_meta("k_big")
        )

    buggy_ll = tmp_path / "big_buggy.ll"
    clean_ll = tmp_path / "big_clean.ll"
    buggy_ll.write_text(_module(True))
    clean_ll.write_text(_module(False))

    a_bug = _ask({"air": str(buggy_ll), "kernel": "k_big"})
    assert a_bug["checked"] is True, a_bug
    store_acc = [x for x in a_bug["accesses"] if x["kind"] == "store"]
    assert len(store_acc) == 1 and store_acc[0]["verdict"] == "maywrap", a_bug

    a_ok = _ask({"air": str(clean_ll), "kernel": "k_big"})
    assert a_ok["checked"] is True, a_ok
    store_ok = [x for x in a_ok["accesses"] if x["kind"] == "store"]
    assert len(store_ok) == 1 and store_ok[0]["verdict"] == "clean", a_ok


def test_extractvalue_aggregate_overflow_buggy_and_clean_pair(tmp_path: Path):
    """Index flowing through insertvalue/extractvalue must not become a false-clean .havoc."""
    buggy_ir = """
define void @k_agg(float addrspace(1)* %out, i32 addrspace(2)* %stride, i32 %tid) {
entry:
  %s = load i32, i32 addrspace(2)* %stride, align 4
  %mul = mul i32 %tid, %s
  %agg0 = insertvalue { i32, i32 } undef, i32 %mul, 0
  %agg1 = insertvalue { i32, i32 } %agg0, i32 7, 1
  %idx32 = extractvalue { i32, i32 } %agg1, 0
  %idx64 = sext i32 %idx32 to i64
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx64
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}
""" + _kernel_meta("k_agg")

    clean_ir = """
define void @k_agg(float addrspace(1)* %out, i32 addrspace(2)* %stride, i32 %tid) {
entry:
  %s = load i32, i32 addrspace(2)* %stride, align 4
  %t64 = zext i32 %tid to i64
  %s64 = sext i32 %s to i64
  %mul = mul i64 %t64, %s64
  %agg0 = insertvalue { i64, i32 } undef, i64 %mul, 0
  %agg1 = insertvalue { i64, i32 } %agg0, i32 7, 1
  %idx64 = extractvalue { i64, i32 } %agg1, 0
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx64
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}
""" + _kernel_meta("k_agg")

    p_bug = tmp_path / "agg_bug.ll"
    p_ok = tmp_path / "agg_ok.ll"
    p_bug.write_text(buggy_ir)
    p_ok.write_text(clean_ir)

    rec_req = {
        "air": str(p_bug), "kernel": "k_agg", "recorded": True,
        "rec": [[1, 0, 32, 65536]], "tptg": [1, 1, 1], "tgpg": [65537, 1, 1], "tpg": [65537, 1, 1],
    }
    a_bug = _ask(rec_req)
    store_bug = [x for x in a_bug["accesses"] if x["kind"] == "store"]
    assert len(store_bug) == 1 and store_bug[0]["verdict"] == "maywrap", a_bug
    assert store_bug[0]["definite"] is True, store_bug[0]

    # Full SAT search also finds the concrete overflow through insertvalue/extractvalue.
    res_bug = overflow.analyze_ll(p_bug)
    assert len(res_bug) == 1 and res_bug[0].reports, res_bug

    a_ok = _ask({"air": str(p_ok), "kernel": "k_agg"})
    store_ok = [x for x in a_ok["accesses"] if x["kind"] == "store"]
    assert len(store_ok) == 1 and store_ok[0]["verdict"] == "clean", a_ok
    res_ok = overflow.analyze_ll(p_ok)
    assert len(res_ok) == 1 and not res_ok[0].reports, res_ok


def test_alloca_stack_slot_overflow_buggy_and_clean_pair(tmp_path: Path):
    """Index flowing through stack alloca/store/load must not become a false-clean .havoc."""
    buggy_ir = """
define void @k_alloca(float addrspace(1)* %out, i32 addrspace(2)* %stride, i32 %tid) {
entry:
  %slot = alloca i32, align 4
  %s = load i32, i32 addrspace(2)* %stride, align 4
  %mul = mul i32 %tid, %s
  store i32 %mul, i32* %slot, align 4
  %idx32 = load i32, i32* %slot, align 4
  %idx64 = sext i32 %idx32 to i64
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx64
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}
""" + _kernel_meta("k_alloca")

    clean_ir = """
define void @k_alloca(float addrspace(1)* %out, i32 addrspace(2)* %stride, i32 %tid) {
entry:
  %slot = alloca i64, align 8
  %s = load i32, i32 addrspace(2)* %stride, align 4
  %t64 = zext i32 %tid to i64
  %s64 = sext i32 %s to i64
  %mul = mul i64 %t64, %s64
  store i64 %mul, i64* %slot, align 8
  %idx64 = load i64, i64* %slot, align 8
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx64
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}
""" + _kernel_meta("k_alloca")

    p_bug = tmp_path / "alloca_bug.ll"
    p_ok = tmp_path / "alloca_ok.ll"
    p_bug.write_text(buggy_ir)
    p_ok.write_text(clean_ir)

    rec_req = {
        "air": str(p_bug), "kernel": "k_alloca", "recorded": True,
        "rec": [[1, 0, 32, 65536]], "tptg": [1, 1, 1], "tgpg": [65537, 1, 1], "tpg": [65537, 1, 1],
    }
    a_bug = _ask(rec_req)
    store_bug = [x for x in a_bug["accesses"] if x["kind"] == "store"]
    assert len(store_bug) == 1 and store_bug[0]["verdict"] == "maywrap", a_bug
    assert store_bug[0]["definite"] is True, store_bug[0]

    # Full SAT search also finds the concrete overflow through stack alloca.
    res_bug = overflow.analyze_ll(p_bug)
    assert len(res_bug) == 1 and res_bug[0].reports, res_bug

    a_ok = _ask({"air": str(p_ok), "kernel": "k_alloca"})
    store_ok = [x for x in a_ok["accesses"] if x["kind"] == "store"]
    assert len(store_ok) == 1 and store_ok[0]["verdict"] == "clean", a_ok
    res_ok = overflow.analyze_ll(p_ok)
    assert len(res_ok) == 1 and not res_ok[0].reports, res_ok


def test_uninlined_deep_helper_not_false_clean_and_no_double_inline(tmp_path: Path):
    """A 5-deep helper chain exceeds maxDepth=4 so h5 stays uninlined; handle must mark the
    resulting access maywrap (never false-clean) with definite=False (zero FP), and searchKernel
    must not double-inline h5."""
    ir = """
define internal i32 @h5(i32 %a, i32 %b) {
entry:
  %m = mul i32 %a, %b
  ret i32 %m
}
define internal i32 @h4(i32 %a, i32 %b) {
entry:
  %r = call i32 @h5(i32 %a, i32 %b)
  ret i32 %r
}
define internal i32 @h3(i32 %a, i32 %b) {
entry:
  %r = call i32 @h4(i32 %a, i32 %b)
  ret i32 %r
}
define internal i32 @h2(i32 %a, i32 %b) {
entry:
  %r = call i32 @h3(i32 %a, i32 %b)
  ret i32 %r
}
define internal i32 @h1(i32 %a, i32 %b) {
entry:
  %r = call i32 @h2(i32 %a, i32 %b)
  ret i32 %r
}
define void @k_deep(float addrspace(1)* %out, i32 addrspace(2)* %stride, i32 %tid) {
entry:
  %s = load i32, i32 addrspace(2)* %stride, align 4
  %idx32 = call i32 @h1(i32 %tid, i32 %s)
  %idx64 = sext i32 %idx32 to i64
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx64
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}
""" + _kernel_meta("k_deep")

    p = tmp_path / "deep.ll"
    p.write_text(ir)
    a = _ask({
        "air": str(p), "kernel": "k_deep", "recorded": True,
        "rec": [[1, 0, 32, 65536]], "tptg": [1, 1, 1], "tgpg": [65537, 1, 1], "tpg": [65537, 1, 1],
    })
    store_acc = [x for x in a["accesses"] if x["kind"] == "store"]
    assert len(store_acc) == 1
    assert store_acc[0]["verdict"] == "maywrap", store_acc[0]
    assert store_acc[0]["definite"] is False, store_acc[0]

    # searchKernel must run single-pass inlining consistently (not double-inlining h5):
    # the store must be searched (not falsely proved lean_clean), and lean_definite stays empty.
    from airlean.lean import airinfo
    info = airinfo.kernel(p, "k_deep")
    rec = {(1, 0, 32): 65536}
    launch = {"rec": rec, "tptg": (1, 1, 1), "tgpg": (65537, 1, 1), "tpg": (65537, 1, 1)}
    kr = overflow.analyze_kernel(p, "k_deep", info, recorded=rec, launch=launch)
    assert any(kind == "store" for _ln, kind in kr.searched), kr
    assert kr.lean_definite == [], kr
    assert not kr.reports, kr
