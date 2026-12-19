"""Stage C signed/affine enum bounds, ceil-div DivFact, aliased buffers & symbolic tgmem,
and SAT query caching."""
from __future__ import annotations

import os
import subprocess

import numpy as np
import pytest
from air_ref import air_file
from air_ref.parse import parse_module
from test_sem_ir import DECLS, DL, HDR, MD
from test_symb import IR_DECLS, assert_safe

from airlean.dispatch import BufferBinding, Dispatch
from airlean.lean import exe as leanexe
from airlean.symb import SymSpec, bv, check_symbolic_sizes, concretize
from airlean.symb import lean as symb_lean

pytestmark = pytest.mark.lean


def _run_symbenum(script: str, *, ext: bool = True, check_tables: bool = True) -> list[str]:
    from conftest import lean_bin

    exe = lean_bin("symbenum") / "symbenum"
    cmd = [str(exe), "--cadical", leanexe.cadical()]
    if check_tables:
        cmd.append("--check-tables")
    if ext:
        cmd.append("--ext")
    out = subprocess.run(
        cmd,
        input=script,
        text=True,
        capture_output=True,
        timeout=60,
        env={**os.environ, "LEAN_ABORT_ON_PANIC": "1"},
    )
    assert out.returncode == 0, out.stderr[-2000:]
    return out.stdout.splitlines()


def _parse_enum_line(line: str):
    verdict, *rest = line.split()
    kv = dict(x.split("=") for x in rest)
    fields = {k: int(v) for k, v in kv.items() if not k.isdigit()}
    model = {int(k): int(v) for k, v in kv.items() if k.isdigit()}
    return verdict, fields, model


def _run_symbcheck(query: str, timeout: int = 30) -> str:
    out = subprocess.run(
        [symb_lean.EXE, "--cadical", leanexe.cadical(), "--timeout", str(timeout)],
        input=query,
        text=True,
        capture_output=True,
        timeout=timeout + 10,
    )
    assert out.returncode == 0, out.stderr[-2000:]
    return out.stdout.strip()


# --------------------------------------------------------------------------- 1. Signed & affine enum bounds


def test_j4_enum_signed_bounds():
    """Signed `slt`/`sle` bounds on non-negative inputs (`varHi < 2^(aw-1)`) are enumerated
    without falling back to CaDiCaL under `--ext`."""
    # var 0 has varHi = 100_000_000 (> ENUM_LIMIT = 67_108_864, < 2^31):
    # without signed bound recognition it is unbounded and goes to symbcheck.
    script = "\n".join([
        "conflicts 50000",
        "var 32 100000000 v",
        "const 32 50",
        "slt 1 0 1",            # 2: v <s 50
        "const 32 10",
        "slt 1 0 3",            # 4: v <s 10
        "not 1 4",              # 5: !(v <s 10)  <=>  10 <=s v
        "const 32 4294967295",  # 6: -1 (signed 32-bit)
        "slt 1 0 6",            # 7: v <s -1  (always false for v >= 0)
        "slt 1 6 0",            # 8: -1 <s v  (always true for v >= 0)
        "push 2",
        "check 5",              # v in [10, 49]
        "check 7",              # unsat
        "check 8",              # v in [0, 49]
        "pop 1",
    ]) + "\n"

    ext_lines = _run_symbenum(script, ext=True, check_tables=True)
    assert len(ext_lines) == 3

    v0, f0, m0 = _parse_enum_line(ext_lines[0])
    assert v0 == "sat" and f0["enum"] == 1 and f0["symb"] == 0, ext_lines[0]
    assert m0.get(0, 0) == 10, m0

    v1, f1, _ = _parse_enum_line(ext_lines[1])
    assert v1 == "unsat" and f1["enum"] == 1 and f1["symb"] == 0, ext_lines[1]

    v2, f2, m2 = _parse_enum_line(ext_lines[2])
    assert v2 == "sat" and f2["enum"] == 1 and f2["symb"] == 0, ext_lines[2]
    assert m2.get(0, 0) == 0, m2

    # Legacy mode (no --ext) cannot enumerate the signed upper bound and falls back to symbcheck.
    legacy_lines = _run_symbenum(script, ext=False, check_tables=True)
    _, fl0, _ = _parse_enum_line(legacy_lines[0])
    assert fl0["symb"] == 1 and fl0["enum"] == 0, legacy_lines[0]


def test_j4_enum_affine_bounds():
    """Non-wrapping affine bounds (`4 * v + 4 <= 40`, `4 * v + 4 == 24`, `12 < 4 * v + 4`)
    are enumerated directly under `--ext` with `--check-tables` verifying agreement."""
    script = "\n".join([
        "conflicts 50000",
        "var 32 100000000 v",   # 0: hi=1e8, 4*hi+4 < 2^32 (no wrap!)
        "const 32 4",           # 1
        "mul 32 0 1",           # 2: 4 * v
        "add 32 2 1",           # 3: 4 * v + 4
        "const 32 40",          # 4
        "ule 1 3 4",            # 5: 4*v + 4 <= 40  =>  v in [0..9]
        "const 32 12",          # 6
        "ult 1 6 3",            # 7: 12 < 4*v + 4   =>  v >= 3
        "const 32 24",          # 8
        "eq 1 3 8",             # 9: 4*v + 4 == 24  =>  v == 5
        "const 32 25",          # 10
        "eq 1 3 10",            # 11: 4*v + 4 == 25 =>  unsat
        "push 5",
        "check 7",              # v in [3..9], first row v=3
        "check 9",              # v == 5
        "check 11",             # unsat
        "pop 1",
    ]) + "\n"

    ext_lines = _run_symbenum(script, ext=True, check_tables=True)
    assert len(ext_lines) == 3

    v0, f0, m0 = _parse_enum_line(ext_lines[0])
    assert v0 == "sat" and f0["enum"] == 1 and f0["symb"] == 0, ext_lines[0]
    assert m0.get(0, 0) == 3, m0

    v1, f1, m1 = _parse_enum_line(ext_lines[1])
    assert v1 == "sat" and f1["enum"] == 1 and f1["symb"] == 0, ext_lines[1]
    assert m1.get(0, 0) == 5, m1

    v2, f2, _ = _parse_enum_line(ext_lines[2])
    assert v2 == "unsat" and f2["enum"] == 1 and f2["symb"] == 0, ext_lines[2]


# --------------------------------------------------------------------------- 2. Ceil-div DivFact


def test_j4_ceil_div_fact_product_valid_and_invalid():
    """64-bit `(x * y + (m - 1)) / m <= y` under `x <= m` and `0 < m` is proved quickly by
    `symbcheck` via `Prog.addCeilDivFact`; dropping `x <= m` remains `invalid`."""
    # Prove: (x <= m && 0 < m) -> ((x * y + (m - 1)) / m <= y)
    # Negated goal for symbcheck (valid iff goal holds for all inputs):
    # goal = !((x <= m) & (0 < m) & (y < (x * y + (m - 1)) / m))
    valid_q = "\n".join([
        "var 64 x",
        "var 64 y",
        "var 64 m",
        "mul 64 0 1",           # 3: x * y
        "sub 64 2 #1",          # 4: m - 1
        "add 64 3 4",           # 5: x * y + (m - 1)
        "udiv 64 5 2",          # 6: (x * y + (m - 1)) / m
        "ule 1 0 2",            # 7: x <= m
        "ult 1 #0 2",           # 8: 0 < m
        "ult 1 1 6",            # 9: y < q  (contradicts q <= y)
        "and 1 7 8",            # 10
        "and 1 10 9",           # 11
        "not 1 11",             # 12: goal
        "goal 12",
    ]) + "\n"
    ans = _run_symbcheck(valid_q, timeout=15)
    assert ans.startswith("valid"), ans

    # Falsifiable: drop `x <= m` (e.g. x=2, y=1, m=1 -> q=2 > y=1)
    invalid_q = "\n".join([
        "var 64 x",
        "var 64 y",
        "var 64 m",
        "mul 64 0 1",           # 3
        "sub 64 2 #1",          # 4
        "add 64 3 4",           # 5
        "udiv 64 5 2",          # 6
        "ult 1 #0 2",           # 7: 0 < m
        "ult 1 1 6",            # 8: y < q
        "and 1 7 8",            # 9
        "not 1 9",              # 10
        "goal 10",
    ]) + "\n"
    ans_bad = _run_symbcheck(invalid_q, timeout=15)
    assert ans_bad.startswith("invalid"), ans_bad


def test_j4_ceil_div_fact_tg_mul_lt_grid():
    """64-bit `tg < (G + (T - 1)) / T && 0 < T -> tg * T < G` (from `dispatchThreads`) is proved
    quickly by `symbcheck` via `Prog.addCeilMulFact`, while `tg <= ceil(G/T)` stays `invalid`."""
    valid_q = "\n".join([
        "var 64 tg",
        "var 64 G",
        "var 64 T",
        "sub 64 2 #1",          # 3: T - 1
        "add 64 1 3",           # 4: G + (T - 1)
        "udiv 64 4 2",          # 5: ceil(G / T)
        "mul 64 0 2",           # 6: tg * T
        "ult 1 0 5",            # 7: tg < ceil(G / T)
        "ult 1 #0 2",           # 8: 0 < T
        "ule 1 1 6",            # 9: G <= tg * T  (negation of tg * T < G)
        "and 1 7 8",            # 10
        "and 1 10 9",           # 11
        "not 1 11",             # 12
        "goal 12",
    ]) + "\n"
    ans = _run_symbcheck(valid_q, timeout=15)
    assert ans.startswith("valid"), ans

    # Falsifiable: replace `tg < ceil(G / T)` with `tg <= ceil(G / T)` (e.g. G=1, T=1, tg=1)
    invalid_q = "\n".join([
        "var 64 tg",
        "var 64 G",
        "var 64 T",
        "sub 64 2 #1",          # 3
        "add 64 1 3",           # 4
        "udiv 64 4 2",          # 5
        "mul 64 0 2",           # 6
        "ule 1 0 5",            # 7: tg <= ceil(G / T)
        "ult 1 #0 2",           # 8: 0 < T
        "ule 1 1 6",            # 9: G <= tg * T
        "and 1 7 8",            # 10
        "and 1 10 9",           # 11
        "not 1 11",             # 12
        "goal 12",
    ]) + "\n"
    ans_bad = _run_symbcheck(invalid_q, timeout=15)
    assert ans_bad.startswith("invalid"), ans_bad


# --------------------------------------------------------------------------- 3. Aliased buffers & symbolic tgmem


def _alias_ir(oob_extra: int) -> str:
    """Kernel with two buffer bindings (`%out` = buffer(0), `%in` = buffer(1)) that reads `%in[gid]`
    and writes `%out[gid + oob_extra]`."""
    return f"""entry:
  %p1 = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %v = load i32, i32 addrspace(1)* %p1, align 4
  %idx = add nuw nsw i32 %gid, {oob_extra}
  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 %v, i32 addrspace(1)* %p0, align 4
  ret void"""


def test_j4_symbolic_sizes_aliased_buffers_buggy_and_safe():
    """Aliased bindings sharing `buffer_id` are supported in symbolic-size mode: a buggy
    in-place kernel is confirmed DEFINITE, and its fixed twin is proved safe."""
    def make_dispatch(n: int) -> Dispatch:
        data = np.zeros(n, np.int32).tobytes()
        return Dispatch(
            kernel="k",
            dispatch_kind="threads",
            grid=(n, 1, 1),
            threads_per_threadgroup=(4, 1, 1),
            buffers=[
                BufferBinding(0, n * 4, data=data, data_valid=True, buffer_id="shared0", alloc_length=n * 4),
                BufferBinding(1, n * 4, data=data, data_valid=True, buffer_id="shared0", alloc_length=n * 4),
            ],
        )

    sym = {"G": ("grid", 0), "L0": ("buffer_length", 0)}

    def pre(V_):
        return bv.And(bv.UGE(V_["G"], 1), bv.ULE(V_["G"], 16), V_["L0"] == 4 * V_["G"])

    # Safe twin: both buffer(0) and buffer(1) share the resized allocation of length 4 * G.
    mod_ok = parse_module(DL + HDR + _alias_ir(0) + "\n}\n" + IR_DECLS + DECLS + MD, "j4_alias_ok.ll")
    r_ok = check_symbolic_sizes(air_file(mod_ok), make_dispatch(4), sym, pre)
    assert_safe(r_ok)

    # Buggy twin: writes out[gid + 1] -> OOB on last thread even though buffer(0) and buffer(1) alias.
    mod_bug = parse_module(DL + HDR + _alias_ir(1) + "\n}\n" + IR_DECLS + DECLS + MD, "j4_alias_bug.ll")
    r_bug = check_symbolic_sizes(air_file(mod_bug), make_dispatch(4), sym, pre)
    assert r_bug.verdict == "violation-confirmed", (r_bug.verdict, r_bug.stats, r_bug.findings)
    defs = r_bug.definite()
    assert {f.kind for f in defs} == {"oob-write"}, defs
    for f in defs:
        assert f.details["symbcheck"].startswith("valid"), f.details

    # Python `concretize` keeps aliased buffer_id bindings synchronized too.
    dc = concretize(make_dispatch(4), SymSpec(sym, pre), {"G": 8, "L0": 32})
    assert dc.buffers[0].length == 32 and dc.buffers[0].alloc_length == 32
    assert dc.buffers[1].length == 32 and dc.buffers[1].alloc_length == 32


TGMEM_HDR = """define void @k(i32 addrspace(1)* %out, i32 addrspace(3)* %sm, i32 %lid) {
"""
TGMEM_MD = """
!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(3)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.threadgroup", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 3, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"sm"}
!5 = !{i32 2, !"air.thread_position_in_threadgroup", !"air.arg_type_name", !"uint"}
"""


def test_j4_symbolic_sizes_tgmem_buggy_and_safe():
    """Dynamic threadgroup memory (`("tgmem", 0)`) is supported in symbolic-size mode: a kernel
    that overruns `threadgroup(0)` is confirmed DEFINITE, and its fixed twin is proved safe."""
    def make_ir(extra: int) -> str:
        return f"""entry:
  %idx = add nuw nsw i32 %lid, {extra}
  %sp = getelementptr inbounds i32, i32 addrspace(3)* %sm, i32 %idx
  store i32 %lid, i32 addrspace(3)* %sp, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %lid
  store i32 %lid, i32 addrspace(1)* %op, align 4
  ret void"""

    def make_dispatch(t: int = 4) -> Dispatch:
        return Dispatch(
            kernel="k",
            dispatch_kind="threadgroups",
            grid=(1, 1, 1),
            threads_per_threadgroup=(t, 1, 1),
            buffers=[BufferBinding(0, 64, data=np.zeros(16, np.int32).tobytes(), data_valid=True)],
            threadgroup_memory={"0": t * 4},
        )

    sym = {"T": ("tptg", 0), "SM": ("tgmem", 0)}

    def pre(V_):
        return bv.And(bv.UGE(V_["T"], 1), bv.ULE(V_["T"], 8), V_["SM"] == 4 * V_["T"])

    mod_ok = parse_module(DL + TGMEM_HDR + make_ir(0) + "\n}\n" + IR_DECLS + DECLS + TGMEM_MD, "j4_tg_ok.ll")
    r_ok = check_symbolic_sizes(air_file(mod_ok), make_dispatch(4), sym, pre)
    assert_safe(r_ok)

    mod_bug = parse_module(DL + TGMEM_HDR + make_ir(1) + "\n}\n" + IR_DECLS + DECLS + TGMEM_MD, "j4_tg_bug.ll")
    r_bug = check_symbolic_sizes(air_file(mod_bug), make_dispatch(4), sym, pre)
    assert r_bug.verdict == "violation-confirmed", (r_bug.verdict, r_bug.stats, r_bug.findings)
    defs = r_bug.definite()
    assert {f.kind for f in defs} == {"oob-write"}, defs
    for f in defs:
        assert f.details["symbcheck"].startswith("valid"), f.details
        assert "threadgroup_memory" in f.details["dispatch"], f.details["dispatch"]

    # Python `concretize` updates `threadgroup_memory["0"]`.
    dc = concretize(make_dispatch(4), SymSpec(sym, pre), {"T": 6, "SM": 24})
    assert dc.threadgroup_memory["0"] == 24


# --------------------------------------------------------------------------- 4. SAT query caching


def test_j4_sat_query_cache_hits_on_reordered_conjuncts():
    """Repeated canonical SAT/UNSAT queries (even pushed in reversed order) hit `Solver.satCache`
    without re-invoking CaDiCaL."""
    # Two large 64-bit variables without upper bounds force Solver.solve (CaDiCaL).
    script = "\n".join([
        "conflicts 50000",
        "var 64 18446744073709551615 a",  # 0
        "var 64 18446744073709551615 b",  # 1
        "const 64 10",                    # 2
        "add 64 0 1",                     # 3: a + b
        "eq 1 3 2",                       # 4: a + b == 10
        "ult 1 0 1",                      # 5: a < b
        "push 4",
        "check 5",                        # cold SAT query -> symb=1, cachehits=0
        "pop 1",
        "push 5",
        "check 4",                        # reversed conjunct order -> symb=0, cachehits=1
        "pop 1",
        "eq 1 0 1",                       # 6: a == b
        "push 5",
        "check 6",                        # cold UNSAT query -> symb=1, cachehits=0
        "pop 1",
        "push 6",
        "check 5",                        # reversed UNSAT -> symb=0, cachehits=1
        "pop 1",
    ]) + "\n"

    lines = _run_symbenum(script, ext=True, check_tables=False)
    assert len(lines) == 4

    v0, f0, m0 = _parse_enum_line(lines[0])
    v1, f1, m1 = _parse_enum_line(lines[1])
    assert v0 == "sat" and f0["symb"] == 1 and f0["cachehits"] == 0, lines[0]
    assert v1 == "sat" and f1["symb"] == 0 and f1["cachehits"] == 1, lines[1]
    assert m0 == m1 and ((m1.get(0, 0) + m1.get(1, 0)) % (1 << 64) == 10) and (m1.get(0, 0) < m1.get(1, 0))

    v2, f2, _ = _parse_enum_line(lines[2])
    v3, f3, _ = _parse_enum_line(lines[3])
    assert v2 == "unsat" and f2["symb"] == 1 and f2["cachehits"] == 0, lines[2]
    assert v3 == "unsat" and f3["symb"] == 0 and f3["cachehits"] == 1, lines[3]
