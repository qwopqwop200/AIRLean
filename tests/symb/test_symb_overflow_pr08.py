"""Regression tests for PR-08: Symb solver compression, multi-exit/switch merge, and Overflow shl/thresholds."""
from __future__ import annotations

import numpy as np
import pytest
from air_ref import air_file
from air_ref.parse import parse_module
from test_sem_ir import DECLS, DL, HDR, MD
from test_symb import IR_DECLS, assert_safe

from airlean.air.compile import compile_metal
from airlean.checks import overflow
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.lean import exe as leanexe
from airlean.symb import check_all_threads
from airlean.symb import lean as symblean


def _run_symbcheck(queries: list[str], args: tuple[str, ...] = ()) -> list[str]:
    exe = leanexe.require("symbcheck", "PR-08 symbcheck tests")
    return symblean.run(queries, exe=exe, args=args, timeout=20)


# --------------------------------------------------------------------------- 1. V42 + J08: Simp rewrites & COI pruning

@pytest.mark.lean
def test_pr08_tiling_recombination_folds_to_zero_clauses():
    """Shift/mask, mul/mask, and general symbolic udiv/urem tiling identities fold directly to `valid`
    with 0 clauses, while off-by-1 variants stay `invalid` with verified models."""
    q_shl_add = (
        "var 32 x\n"
        "udiv 32 0 #16\n"
        "shl 32 1 #4\n"
        "urem 32 0 #16\n"
        "add 32 2 3\n"
        "eq 1 4 0\n"
        "goal 5\n"
    )
    q_shl_or = (
        "var 32 x\n"
        "lshr 32 0 #5\n"
        "shl 32 1 #5\n"
        "and 32 0 #31\n"
        "or 32 2 3\n"
        "eq 1 4 0\n"
        "goal 5\n"
    )
    q_mul_add = (
        "var 32 x\n"
        "udiv 32 0 #8\n"
        "mul 32 1 #8\n"
        "urem 32 0 #8\n"
        "add 32 2 3\n"
        "eq 1 4 0\n"
        "goal 5\n"
    )
    q_sym_div_add = (
        "var 64 x\n"
        "var 64 d\n"
        "udiv 64 0 1\n"
        "mul 64 2 1\n"
        "urem 64 0 1\n"
        "add 64 3 4\n"
        "eq 1 5 0\n"
        "goal 6\n"
    )
    q_bad = (
        "var 32 x\n"
        "udiv 32 0 #16\n"
        "shl 32 1 #4\n"
        "urem 32 0 #16\n"
        "add 32 2 3\n"
        "add 32 4 #1\n"
        "eq 1 5 0\n"
        "goal 6\n"
    )
    out = _run_symbcheck([q_shl_add, q_shl_or, q_mul_add, q_sym_div_add, q_bad])
    for ans in out[:4]:
        assert ans.startswith("valid ") and "clauses=0" in ans, ans
    assert out[4].startswith("invalid "), out[4]


@pytest.mark.lean
def test_pr08_bitslice_rewrites_fold_to_zero_clauses():
    """Bit-slice identities (extract-of-extract, extract-of-zext, extract-of-concat, concat-of-extracts)
    fold to `valid` with 0 clauses, while mismatched slices stay `invalid`."""
    q_ext_ext = (
        "var 32 x\n"
        "extract 16 4 0\n"
        "extract 8 4 1\n"
        "extract 8 8 0\n"
        "eq 1 2 3\n"
        "goal 4\n"
    )
    q_ext_zext = (
        "var 16 x\n"
        "zext 32 0\n"
        "extract 16 0 1\n"
        "eq 1 2 0\n"
        "goal 3\n"
    )
    q_concat_ext = (
        "var 32 x\n"
        "extract 16 16 0\n"
        "extract 16 0 0\n"
        "concat 32 1 2\n"
        "eq 1 3 0\n"
        "goal 4\n"
    )
    q_ext_concat = (
        "var 16 hi\n"
        "var 16 lo\n"
        "concat 32 0 1\n"
        "extract 16 16 2\n"
        "extract 16 0 2\n"
        "eq 1 3 0\n"
        "eq 1 4 1\n"
        "and 1 5 6\n"
        "goal 7\n"
    )
    q_bad = (
        "var 32 x\n"
        "extract 16 16 0\n"
        "extract 16 0 0\n"
        "concat 32 2 1\n"
        "eq 1 3 0\n"
        "goal 4\n"
    )
    out = _run_symbcheck([q_ext_ext, q_ext_zext, q_concat_ext, q_ext_concat, q_bad])
    for ans in out[:4]:
        assert ans.startswith("valid ") and "clauses=0" in ans, ans
    assert out[4].startswith("invalid "), out[4]


@pytest.mark.lean
def test_pr08_coi_pruning_and_sat_model_remapping():
    """Dead nodes before the goal are pruned by COI, and SAT models remap kept var indices back to the
    original query's variable names."""
    lines = ["var 32 dead_a", "var 32 dead_b"]
    prev = 0
    for i in range(60):
        nxt = len(lines)
        lines.append(f"mul 32 {prev} {1 if i % 2 == 0 else prev}")
        prev = nxt
    x_idx = len(lines)
    lines.append("var 8 x")
    cmp_idx = len(lines)
    lines.append(f"eq 1 {x_idx} #42")
    not_idx = len(lines)
    lines.append(f"not 1 {cmp_idx}")
    lines.append(f"goal {not_idx}")
    q = "\n".join(lines) + "\n"
    (ans,) = _run_symbcheck([q])
    assert ans.startswith("invalid "), ans
    assert "x=42" in ans.split(), ans


@pytest.mark.lean
def test_pr08_simp_before_divfacts_recognizes_simplified_product():
    """`(x + 0) * y / m < y` (with `x < m`, `0 < y`) succeeds because `simpProg` folds `x + 0` before
    `withDivFacts` runs."""
    q = (
        "var 21 x0\n"
        "var 21 y0\n"
        "var 21 m0\n"
        "add 21 0 #0\n"
        "zext 64 3\n"
        "zext 64 1\n"
        "zext 64 2\n"
        "mul 64 4 5\n"
        "udiv 64 7 6\n"
        "ult 1 4 6\n"
        "ult 1 #0 5\n"
        "and 1 9 10\n"
        "ult 1 8 5\n"
        "not 1 11\n"
        "or 1 13 12\n"
        "goal 14\n"
    )
    (ans,) = _run_symbcheck([q], args=("--conflicts", "20000"))
    assert ans.startswith("valid "), ans


# --------------------------------------------------------------------------- 2. V43: Multi-exit merge & hSwitch merge

def _check_ir(body: str, n: int = 8, out_len: int | None = None):
    out_n = n if out_len is None else out_len
    mod = parse_module(DL + HDR + body + "\n}\n" + IR_DECLS + DECLS + MD, "pr08.ll")
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(n, 1, 1),
        threads_per_threadgroup=(n, 1, 1),
        buffers=[
            BufferBinding(0, out_n * 4, data=np.zeros(out_n, np.int32).tobytes(), data_valid=True),
            BufferBinding(1, n * 4, data=np.arange(n, dtype=np.int32).tobytes(), data_valid=True),
        ],
    )
    return check_all_threads(air_file(mod), d, use_cache=False)


@pytest.mark.lean
def test_pr08_multi_exit_try_merge_early_return():
    """An inner diamond with an early-return arm merges the remaining arms at ipdom and strengthens
    the merged path condition with the disjunction of `done` guards (buggy DEFINITE vs fixed clean)."""
    def make_ir(buggy: bool) -> str:
        # Outer branch: gid < 2 returns; otherwise gid in [2, 8) enters inner branch:
        #   if gid == 2 -> early return (exits!)
        #   else -> join at %cont with phi %v (either 10 if buggy else 1)
        # Buggy stores out[v] (v=10 >= 8 -> DEFINITE oob-write); fixed stores out[gid - 1] (in [2, 6] -> clean).
        idx = "%v" if buggy else "%safe"
        return f"""entry:
  %c1 = icmp ult i32 %gid, 4
  br i1 %c1, label %left, label %right
left:
  %c2 = icmp eq i32 %gid, 0
  br i1 %c2, label %early, label %left_ok
early:
  ret void
left_ok:
  br label %join
right:
  br label %join
join:
  %v = phi i32 [ {10 if buggy else 1}, %left_ok ], [ 2, %right ]
  %safe = sub i32 %gid, 1
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 {idx}
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""

    r_bug = _check_ir(make_ir(True))
    assert r_bug.stats.get("merged-partial", 0) >= 1, r_bug.stats
    defs = [f for f in r_bug.findings if f.tier == DEFINITE]
    assert {f.kind for f in defs} == {"oob-write"}, defs

    r_fix = _check_ir(make_ir(False))
    assert r_fix.stats.get("merged-partial", 0) >= 1, r_fix.stats
    assert_safe(r_fix)


@pytest.mark.lean
def test_pr08_switch_merges_arms_at_ipdom():
    """A multi-way `switch` on a symbolic thread coordinate merges arms at its post-dominator
    instead of forking every case (buggy DEFINITE vs fixed clean)."""
    def make_ir(buggy: bool) -> str:
        c2_val = 12 if buggy else 3
        return f"""entry:
  %m = urem i32 %gid, 4
  switch i32 %m, label %def [
    i32 0, label %c0
    i32 1, label %c1
    i32 2, label %c2
  ]
c0:
  br label %join
c1:
  br label %join
c2:
  br label %join
def:
  br label %join
join:
  %idx = phi i32 [ 0, %c0 ], [ 1, %c1 ], [ {c2_val}, %c2 ], [ 4, %def ]
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 7, i32 addrspace(1)* %p, align 4
  ret void"""

    r_bug = _check_ir(make_ir(True))
    assert r_bug.stats.get("merged-regions", 0) >= 1, r_bug.stats
    defs = [f for f in r_bug.findings if f.tier == DEFINITE]
    assert {f.kind for f in defs} == {"oob-write"}, defs

    r_fix = _check_ir(make_ir(False))
    assert r_fix.stats.get("merged-regions", 0) >= 1, r_fix.stats
    assert_safe(r_fix)


# --------------------------------------------------------------------------- 3. V44a: Overflow thresholds & anchFits .shl

@pytest.mark.toolchain
def test_pr08_overflow_thresholds_and_shl_anchfits(tmp_path):
    """Non-power-of-two loop bound (`i < 1000`) seeded into widening thresholds plus interval-based
    `anchFits .shl` proves `out[i << 2]` clean while still flagging genuinely wrapping `out[tid << 24]`."""
    metal = tmp_path / "pr08_ovf.metal"
    metal.write_text(
        """#include <metal_stdlib>
using namespace metal;

kernel void shl_clean(device int* out [[buffer(0)]], uint tid [[thread_position_in_grid]]) {
    if (tid >= 1000u) return;
    int s = 0;
    for (int i = 0; i < 1000; i++) {
        uint idx = (uint(i) << 2u);
        s += out[idx];
    }
    out[tid] = s;
}

kernel void shl_wraps(device int* out [[buffer(0)]], uint tid [[thread_position_in_grid]]) {
    uint idx = tid << 24u;
    out[idx] = 1;
}
"""
    )
    ll = compile_metal(metal)
    r_clean, r_wrap = overflow.analyze_ll(ll, ["shl_clean", "shl_wraps"], budget_s=120.0)
    assert r_clean.error is None and r_clean.reports == [], (r_clean.error, r_clean.reports)
    assert r_wrap.error is None and len(r_wrap.reports) >= 1, (r_wrap.error, r_wrap.reports)
