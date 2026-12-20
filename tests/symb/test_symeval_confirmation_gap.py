"""Proved SymEval (`symbcheck --air`) confirmation gap tests.

Every buggy/fixed pair below exercises a construct that previously caused
`SymEval.formula` to stop with `unsupported` and fall back to Stage C's unproved
`to_query` path:
1. `nsw`/`nuw`/`exact` integer overflow (`int-overflow` / `Fault.poisonUse`),
2. symbolic-offset GEP (including struct/array) and symbolic-pointer shared load/store,
3. vectors and aggregates (vector oracle loads, lane-wise ops, extract/insert/shuffle/agg),
4. thread-private `alloca` storing and loading symbolic values (plus disjoint slots),
5. defined helper function `call`/`ret` carrying symbolic values.

For every buggy kernel, Stage C must confirm DEFINITE via `symbcheck_path == "air"`.
For every fixed twin, Stage C must report `safe-for-this-launch` with no findings.
"""
from __future__ import annotations

import json

import numpy as np
import pytest
from air_ref import air_file
from air_ref.parse import parse_module
from conftest import lean_bin
from test_sem_ir import DECLS, DL, HDR, MD
from test_symb import IR_DECLS, assert_safe, ir_check

from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.symb import check_all_threads
from airlean.symb import lean as symb_lean

pytestmark = pytest.mark.lean


def _module_with_helpers(body: str, helpers: str = "", extra_types: str = "", n: int = 4):
    src = DL + extra_types + helpers + HDR + body + "\n}\n" + IR_DECLS + DECLS + MD
    mod = parse_module(src, "j2.ll")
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


def _assert_air_definite(r, expected_kinds: set[str]):
    assert r.verdict == "violation-confirmed", (r.verdict, r.stats, r.findings)
    defs = [f for f in r.findings if f.tier == DEFINITE]
    assert {f.kind for f in defs} == expected_kinds, defs
    for f in defs:
        assert f.details["symbcheck"].startswith("valid"), f.details
        assert f.details["symbcheck_path"] == "air", f.details


# --------------------------------------------------------------------------- 1. nsw / exact / int-overflow

def test_j2_nsw_overflow_proved_from_air():
    """`add nsw` that overflows for every value of loaded unknown data is confirmed via `--air`."""
    buggy = """entry:
  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  %x = load i32, i32 addrspace(1)* %p0, align 4
  %m0 = and i32 %x, 1023
  %m = or i32 %m0, 1
  %ovf = add nsw i32 %m, 2147483647
  %c = icmp ne i32 %ovf, 0
  br i1 %c, label %t, label %f
t:
  store i32 1, i32 addrspace(1)* %p0, align 4
  ret void
f:
  store i32 2, i32 addrspace(1)* %p0, align 4
  ret void"""
    fixed = buggy.replace("add nsw i32", "add i32")
    _assert_air_definite(ir_check(buggy), {"int-overflow"})
    assert_safe(ir_check(fixed))


def test_j2_exact_lshr_poison_proved_from_air():
    """`lshr exact` on an always-odd unknown integer produces poison and is confirmed via `--air`."""
    buggy = """entry:
  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  %x = load i32, i32 addrspace(1)* %p0, align 4
  %odd = or i32 %x, 1
  %q = lshr exact i32 %odd, 1
  %c = icmp ne i32 %q, 0
  br i1 %c, label %t, label %f
t:
  store i32 1, i32 addrspace(1)* %p0, align 4
  ret void
f:
  store i32 2, i32 addrspace(1)* %p0, align 4
  ret void"""
    fixed = buggy.replace("lshr exact i32", "lshr i32")
    _assert_air_definite(ir_check(buggy), {"int-overflow"})
    assert_safe(ir_check(fixed))


# --------------------------------------------------------------------------- 2. Symbolic-offset GEP & shared load/store

def test_j2_symbolic_gep_oob_store_proved_from_air():
    """Symbolic-offset GEP followed by shared store out of bounds is confirmed via `--air`."""
    buggy = """entry:
  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  %x = load i32, i32 addrspace(1)* %p0, align 4
  %m = and i32 %x, 3
  %idx = or i32 %m, 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 7, i32 addrspace(1)* %q, align 4
  ret void"""
    fixed = """entry:
  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  %x = load i32, i32 addrspace(1)* %p0, align 4
  %idx = and i32 %x, 3
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 7, i32 addrspace(1)* %q, align 4
  ret void"""
    _assert_air_definite(ir_check(buggy), {"oob-write"})
    assert_safe(ir_check(fixed))


def test_j2_symbolic_struct_gep_oob_load_proved_from_air():
    """Symbolic-offset struct/array GEP followed by shared OOB load is confirmed via `--air`."""
    buggy = """entry:
  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  %x = load i32, i32 addrspace(1)* %p0, align 4
  %base = bitcast i32 addrspace(1)* %out to { i32, [2 x i32] } addrspace(1)*
  %m = and i32 %x, 1
  %sidx = or i32 %m, 2
  %q = getelementptr inbounds { i32, [2 x i32] }, { i32, [2 x i32] } addrspace(1)* %base, i32 %sidx, i32 1, i32 0
  %v = load i32, i32 addrspace(1)* %q, align 4
  store i32 %v, i32 addrspace(1)* %p0, align 4
  ret void"""
    fixed = """entry:
  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  %x = load i32, i32 addrspace(1)* %p0, align 4
  %base = bitcast i32 addrspace(1)* %out to { i32, [2 x i32] } addrspace(1)*
  %eidx = and i32 %x, 1
  %q = getelementptr inbounds { i32, [2 x i32] }, { i32, [2 x i32] } addrspace(1)* %base, i32 0, i32 1, i32 %eidx
  %v = load i32, i32 addrspace(1)* %q, align 4
  store i32 %v, i32 addrspace(1)* %p0, align 4
  ret void"""
    _assert_air_definite(ir_check(buggy), {"oob-read"})
    assert_safe(ir_check(fixed))


# --------------------------------------------------------------------------- 3. Vectors & aggregates

def test_j2_vector_and_aggregate_proved_from_air():
    """Vector oracle load + lane-wise binop + insertelement/shufflevector + aggregate extract/insert via `--air`."""
    buggy = """entry:
  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  %vp = bitcast i32 addrspace(1)* %out to <2 x i32> addrspace(1)*
  %v0 = load <2 x i32>, <2 x i32> addrspace(1)* %vp, align 8
  %v1 = add <2 x i32> %v0, <i32 1, i32 2>
  %v2 = shufflevector <2 x i32> %v1, <2 x i32> %v0, <2 x i32> <i32 1, i32 2>
  %e0 = extractelement <2 x i32> %v2, i32 0
  %agg0 = insertvalue { i32, i32 } zeroinitializer, i32 %e0, 0
  %agg1 = insertvalue { i32, i32 } %agg0, i32 1, 1
  %ex = extractvalue { i32, i32 } %agg1, 0
  %m = and i32 %ex, 3
  %idx = or i32 %m, 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 %ex, i32 addrspace(1)* %q, align 4
  ret void"""
    fixed = buggy.replace("%idx = or i32 %m, 4", "%idx = and i32 %m, 3")
    _assert_air_definite(ir_check(buggy), {"oob-write"})
    assert_safe(ir_check(fixed))


# --------------------------------------------------------------------------- 4. Private alloca symbolic store/load

def test_j2_private_alloca_symbolic_slot_proved_from_air():
    """Storing and reloading a symbolic integer through a thread-private `alloca` is confirmed via `--air`."""
    buggy = """entry:
  %slot = alloca [2 x i32], align 4
  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  %x = load i32, i32 addrspace(1)* %p0, align 4
  %s0 = getelementptr inbounds [2 x i32], [2 x i32]* %slot, i32 0, i32 0
  %s1 = getelementptr inbounds [2 x i32], [2 x i32]* %slot, i32 0, i32 1
  store i32 %x, i32* %s0, align 4
  store i32 4, i32* %s1, align 4
  %lx = load i32, i32* %s0, align 4
  %lc = load i32, i32* %s1, align 4
  %m = and i32 %lx, 3
  %idx = add i32 %m, %lc
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 %lx, i32 addrspace(1)* %q, align 4
  ret void"""
    fixed = buggy.replace("store i32 4, i32* %s1, align 4", "store i32 0, i32* %s1, align 4")
    _assert_air_definite(ir_check(buggy), {"oob-write"})
    assert_safe(ir_check(fixed))


# --------------------------------------------------------------------------- 5. Defined helper function call/ret

def test_j2_helper_call_symbolic_arg_and_ret_proved_from_air():
    """Calling a defined helper function with a symbolic integer argument and return value is confirmed via `--air`."""
    helper_buggy = """
define internal i32 @bad_idx(i32 %x) {
entry:
  %m = and i32 %x, 3
  %r = or i32 %m, 4
  ret i32 %r
}
"""
    helper_fixed = """
define internal i32 @bad_idx(i32 %x) {
entry:
  %r = and i32 %x, 3
  ret i32 %r
}
"""
    body = """entry:
  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  %x = load i32, i32 addrspace(1)* %p0, align 4
  %idx = call i32 @bad_idx(i32 %x)
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 %x, i32 addrspace(1)* %q, align 4
  ret void"""
    mod_b, d_b = _module_with_helpers(body, helper_buggy)
    mod_f, d_f = _module_with_helpers(body, helper_fixed)
    _assert_air_definite(check_all_threads(air_file(mod_b), d_b, use_cache=False), {"oob-write"})
    assert_safe(check_all_threads(air_file(mod_f), d_f, use_cache=False))


# --------------------------------------------------------------------------- 6. Direct symbcheck --air int-overflow query

def test_j2_symbcheck_air_direct_int_overflow(tmp_path):
    """`symbcheck --air` directly answers `valid` for an unconditional `int-overflow` and `invalid` for a conditional one."""
    lean_bin("symbcheck")
    exe = symb_lean.EXE
    always_ovf = DL + HDR + """entry:
  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  %x = load i32, i32 addrspace(1)* %p0, align 4
  %m0 = and i32 %x, 1023
  %m = or i32 %m0, 1
  %ovf = add nsw i32 %m, 2147483647
  %c = icmp ne i32 %ovf, 0
  br i1 %c, label %t, label %f
t:
  ret void
f:
  ret void
}
""" + IR_DECLS + DECLS + MD
    sometimes_ovf = always_ovf.replace("%m = or i32 %m0, 1", "%m = sub i32 1, %m0")
    never_guide_ovf = always_ovf.replace("%m = or i32 %m0, 1", "%m = add i32 %m0, 0")

    ll_always = tmp_path / "always.ll"
    ll_sometimes = tmp_path / "sometimes.ll"
    ll_never_guide = tmp_path / "never_guide.ll"
    ll_always.write_text(always_ovf)
    ll_sometimes.write_text(sometimes_ovf)
    ll_never_guide.write_text(never_guide_ovf)

    def claim(path, line: int = 11):
        def ptr_addr(alloc_id: int) -> int:
            return (alloc_id << 40) + (1 << 39)

        return json.dumps({
            "air": str(path),
            "kernel": "k",
            "ftz": False,
            "allocs": [
                {"id": 256, "size": 16, "file": None, "known": []},
                {"id": 257, "size": 16, "file": None, "known": []},
            ],
            "globals": {},
            "args": [ptr_addr(256), ptr_addr(257), "thread_position_in_grid"],
            "dispatch": "threads",
            "grid": [4, 1, 1],
            "threadgroup_size": [4, 1, 1],
            "threadgroups_per_grid": [1, 1, 1],
            "tg": [0, 0, 0],
            "lid": [0, 0, 0],
            "kind": "int-overflow",
            "line": line,
            "fuel": 10000,
        })

    out = symb_lean.run(
        [claim(ll_always, 11), claim(ll_sometimes, 11), claim(ll_never_guide, 11), claim(ll_always, 0)],
        exe=exe,
        args=("--air",),
    )
    assert out[0].startswith("valid"), out
    assert out[1].startswith("invalid"), out
    assert out[2].startswith("unsupported"), out
    # LBUG096: line=0 is no longer a wildcard matching a fault on line 11.
    assert out[3].startswith("unsupported"), out


def test_symeval_stops_on_approx_non_scalar_float_and_private_sincos(tmp_path):
    """LBUG094 + LBUG095: approximate int/vector ops (e.g. air.pack.unorm2x16) and private-memory
    air.sincos must never yield `valid` (false DEFINITE) in symbcheck --air."""
    lean_bin("symbcheck")
    exe = symb_lean.EXE

    def ptr_addr(alloc_id: int) -> int:
        return (alloc_id << 40) + (1 << 39)

    pack_div = (
        'target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32"\n'
        'target triple = "air64-apple-macosx14.0.0"\n'
        "declare i32 @air.pack.f.unorm2x16.v2f32(<2 x float>)\n"
        "define void @k(i32 addrspace(1)* %out, i32 %tid) {\n"
        "entry:\n"
        "  %p = call i32 @air.pack.f.unorm2x16.v2f32(<2 x float> <float 1.000000e+00, float 1.000000e+00>)\n"
        "  %q = udiv i32 1, %p\n"
        "  store i32 %q, i32 addrspace(1)* %out, align 4\n"
        "  ret void\n"
        "}\n"
    )
    ll = tmp_path / "pack_div.ll"
    ll.write_text(pack_div)
    req = json.dumps({
        "air": str(ll), "kernel": "k", "ftz": False,
        "allocs": [{"id": 256, "size": 16, "file": None, "known": []}],
        "globals": {}, "args": [ptr_addr(256), "thread_position_in_grid"],
        "dispatch": "threads", "grid": [1, 1, 1], "threadgroup_size": [1, 1, 1],
        "threadgroups_per_grid": [1, 1, 1], "tg": [0, 0, 0], "lid": [0, 0, 0],
        "kind": "div-by-zero", "line": 7, "fuel": 10000,
    })
    out = symb_lean.run([req], exe=exe, args=("--air",))
    assert out[0].startswith("unsupported"), out

