"""J3: Stage C path-condition interval narrowing, non-dd region merging, and affine loop summarization."""
from __future__ import annotations

import numpy as np
import pytest

from air_ref import air_file
from air_ref.parse import parse_module
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.symb import check_all_threads
from test_sem_ir import DECLS, DL, HDR, MD
from test_symb import IR_DECLS, assert_safe

pytestmark = pytest.mark.lean


def _check_ir(body: str, n: int = 4, out_len: int | None = None, in_len: int | None = None):
    out_n = n if out_len is None else out_len
    in_n = n if in_len is None else in_len
    mod = parse_module(DL + HDR + body + "\n}\n" + IR_DECLS + DECLS + MD, "j3.ll")
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(n, 1, 1),
        threads_per_threadgroup=(n, 1, 1),
        buffers=[
            BufferBinding(0, out_n * 4, data=np.zeros(out_n, np.int32).tobytes(), data_valid=True),
            BufferBinding(1, in_n * 4, data=np.arange(in_n, dtype=np.int32).tobytes(), data_valid=True),
        ],
    )
    return check_all_threads(air_file(mod), d, use_cache=False)


def _assert_definite(r, expected_kinds: set[str]):
    assert r.verdict == "violation-confirmed", (r.verdict, r.stats, r.findings)
    defs = [f for f in r.findings if f.tier == DEFINITE]
    assert {f.kind for f in defs} == expected_kinds, defs
    for f in defs:
        assert f.details["symbcheck"].startswith("valid"), f.details


# --------------------------------------------------------------------------- 1. Path-condition interval narrowing

def test_j3_pc_interval_narrowing_avoids_alloca_havoc_unsigned():
    """Guarded symbolic store into a 128-element alloca (`80 <= gid < 96`) narrows the interval
    and avoids `alloca-havoc`, preserving unrelated cell `slot[0]`."""
    def make_ir(slot0_val: int) -> str:
        return f"""entry:
  %slot = alloca [128 x i32], align 4
  %s0 = getelementptr inbounds [128 x i32], [128 x i32]* %slot, i32 0, i32 0
  store i32 {slot0_val}, i32* %s0, align 4
  %ge = icmp uge i32 %gid, 80
  %lt = icmp ult i32 %gid, 96
  %ok = and i1 %ge, %lt
  br i1 %ok, label %store_bb, label %done
store_bb:
  %sp = getelementptr inbounds [128 x i32], [128 x i32]* %slot, i32 0, i32 %gid
  store i32 7, i32* %sp, align 4
  %v0 = load i32, i32* %s0, align 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %v0
  store i32 1, i32 addrspace(1)* %q, align 4
  br label %done
done:
  ret void"""

    r_ok = _check_ir(make_ir(0), n=128, out_len=4, in_len=4)
    assert_safe(r_ok)
    assert r_ok.stats.get("alloca-havoc", 0) == 0, r_ok.stats
    assert r_ok.stats.get("narrowed-alloca", 0) >= 1, r_ok.stats

    r_bug = _check_ir(make_ir(4), n=128, out_len=4, in_len=4)
    _assert_definite(r_bug, {"oob-write"})
    assert r_bug.stats.get("alloca-havoc", 0) == 0, r_bug.stats
    assert r_bug.stats.get("narrowed-alloca", 0) >= 1, r_bug.stats


def test_j3_pc_interval_narrowing_signed_guard():
    """Signed guard (`x <s 96 && x >=s 80`, in either order) narrows the unsigned interval too."""
    body = """entry:
  %slot = alloca [128 x i32], align 4
  %s0 = getelementptr inbounds [128 x i32], [128 x i32]* %slot, i32 0, i32 0
  store i32 0, i32* %s0, align 4
  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  %x = load i32, i32 addrspace(1)* %p0, align 4
  %lt = icmp slt i32 %x, 96
  br i1 %lt, label %chk2, label %done
chk2:
  %ge = icmp sge i32 %x, 80
  br i1 %ge, label %store_bb, label %done
store_bb:
  %sp = getelementptr inbounds [128 x i32], [128 x i32]* %slot, i32 0, i32 %x
  store i32 9, i32* %sp, align 4
  %v0 = load i32, i32* %s0, align 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %v0
  store i32 1, i32 addrspace(1)* %q, align 4
  br label %done
done:
  ret void"""
    r = _check_ir(body)
    assert_safe(r)
    assert r.stats.get("alloca-havoc", 0) == 0, r.stats
    assert r.stats.get("narrowed-alloca", 0) >= 1, r.stats


# --------------------------------------------------------------------------- 2. Non-dd region merging

def test_j3_non_dd_region_merging_avoids_path_explosion():
    """Chained thread-coordinate-dependent diamonds merge without forking `2^k` paths."""
    def make_chain(oob_offset: int) -> str:
        lines = ["entry:", "  br label %d0"]
        prev = "0"
        for k in range(10):
            bit = 1 << k
            lines += [
                f"d{k}:",
                f"  %acc{k} = phi i32 [ {prev}, %{'entry' if k == 0 else f'm{k - 1}'} ]",
                f"  %b{k} = and i32 %gid, {bit}",
                f"  %c{k} = icmp ne i32 %b{k}, 0",
                f"  br i1 %c{k}, label %t{k}, label %f{k}",
                f"t{k}:",
                f"  %tv{k} = add i32 %acc{k}, 1",
                f"  br label %m{k}",
                f"f{k}:",
                f"  %fv{k} = add i32 %acc{k}, 0",
                f"  br label %m{k}",
                f"m{k}:",
                f"  %mv{k} = phi i32 [ %tv{k}, %t{k} ], [ %fv{k}, %f{k} ]",
                f"  br label %{'d' + str(k + 1) if k < 9 else 'exit'}",
            ]
            prev = f"%mv{k}"
        lines += [
            "exit:",
            f"  %idx = add i32 {prev}, {oob_offset}",
            "  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx",
            "  store i32 %idx, i32 addrspace(1)* %q, align 4",
            "  ret void",
        ]
        return "\n".join(lines)

    # 1024 threads: every bit 0..9 varies across threads (2^10 = 1024 combinations without merging)
    r_ok = _check_ir(make_chain(0), n=1024, out_len=16, in_len=16)
    assert_safe(r_ok)
    assert r_ok.stats.get("merged-non-dd", 0) >= 5, r_ok.stats
    assert r_ok.stats.get("paths", 999) == 1, r_ok.stats

    # popcount(1023) = 10; adding 6 gives idx = 16 -> OOB write on out_len=16
    r_bug = _check_ir(make_chain(6), n=1024, out_len=16, in_len=16)
    _assert_definite(r_bug, {"oob-write"})
    assert r_bug.stats.get("merged-non-dd", 0) >= 5, r_bug.stats
    assert r_bug.stats.get("paths", 999) == 1, r_bug.stats


# --------------------------------------------------------------------------- 3. Affine loop summarization (>64 unroll)

def test_j3_affine_loop_rotated_constant_bound_over_64():
    """Single-block rotated affine loop with 200 iterations (>64) summarizes cleanly and catches OOB at i=150."""
    body = """entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i.next, %loop ]
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 %i, i32 addrspace(1)* %q, align 4
  %i.next = add nuw nsw i32 %i, 1
  %cmp = icmp ult i32 %i.next, 200
  br i1 %cmp, label %loop, label %exit
exit:
  ret void"""

    r_ok = _check_ir(body, n=4, out_len=200, in_len=4)
    assert_safe(r_ok)
    assert r_ok.stats.get("affine-loops", 0) >= 1, r_ok.stats

    r_bug = _check_ir(body, n=4, out_len=150, in_len=4)
    _assert_definite(r_bug, {"oob-write"})
    assert r_bug.stats.get("affine-loops", 0) >= 1, r_bug.stats


def test_j3_affine_loop_symbolic_bound_and_reduction():
    """Single-block rotated loop with symbolic bound `100 + gid` (>64) and an accumulator phi."""
    body = """entry:
  %lim = add nuw nsw i32 %gid, 100
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i.next, %loop ]
  %acc = phi i32 [ 0, %entry ], [ %acc.next, %loop ]
  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %i
  %v = load i32, i32 addrspace(1)* %p, align 4
  %acc.next = add i32 %acc, %v
  %i.next = add nuw nsw i32 %i, 1
  %cmp = icmp ult i32 %i.next, %lim
  br i1 %cmp, label %loop, label %exit
exit:
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %acc.next, i32 addrspace(1)* %op, align 4
  ret void"""

    # n=4 -> lim in [100, 103]; in_len=103 -> safe (max index 102)
    r_ok = _check_ir(body, n=4, out_len=4, in_len=103)
    assert_safe(r_ok)
    assert r_ok.stats.get("affine-loops", 0) >= 1, r_ok.stats

    # in_len=102 -> gid=3 reads in[102] OOB!
    r_bug = _check_ir(body, n=4, out_len=4, in_len=102)
    _assert_definite(r_bug, {"oob-read"})
    assert r_bug.stats.get("affine-loops", 0) >= 1, r_bug.stats


def test_j3_affine_loop_header_tested_strided():
    """Two-block header-tested (`header -> body -> header`) strided affine loop (`step = 2`, `N = 200`)."""
    body = """entry:
  br label %header
header:
  %i = phi i32 [ 0, %entry ], [ %i.next, %body ]
  %cmp = icmp ult i32 %i, 200
  br i1 %cmp, label %body, label %exit
body:
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 %i, i32 addrspace(1)* %q, align 4
  %i.next = add nuw nsw i32 %i, 2
  br label %header
exit:
  ret void"""

    r_ok = _check_ir(body, n=4, out_len=200, in_len=4)
    assert_safe(r_ok)
    assert r_ok.stats.get("affine-loops", 0) >= 1, r_ok.stats

    r_bug = _check_ir(body, n=4, out_len=180, in_len=4)
    _assert_definite(r_bug, {"oob-write"})
    assert r_bug.stats.get("affine-loops", 0) >= 1, r_bug.stats


def test_j3_non_summarizable_alloca_loop_stays_incomplete():
    """A loop mutating a private alloca with >64 symbolic iterations must fall back to `incomplete`, never false-clean."""
    body = """entry:
  %slot = alloca i32, align 4
  store i32 0, i32* %slot, align 4
  %lim = add nuw nsw i32 %gid, 100
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i.next, %loop ]
  %cur = load i32, i32* %slot, align 4
  %nxt = add i32 %cur, 1
  store i32 %nxt, i32* %slot, align 4
  %i.next = add nuw nsw i32 %i, 1
  %cmp = icmp ult i32 %i.next, %lim
  br i1 %cmp, label %loop, label %exit
exit:
  ret void"""
    r = _check_ir(body, n=4, out_len=4, in_len=4)
    assert r.verdict == "incomplete", (r.verdict, r.stats)
    assert "loop unroll bound reached" in r.stats.get("incomplete_reasons", {}), r.stats
