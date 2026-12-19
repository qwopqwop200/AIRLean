"""airlean.symb: symbolic all-threads / symbolic-size checks.

Every DEFINITE finding of airlean.symb must have been reproduced by sem_ref on the
witness threadgroup and, when `lake exe symbcheck` is built, proved by Lean for every value of
the unknown data (`lean_decided`); clean twins must come out 'safe-for-this-launch'.
"""
from __future__ import annotations

from functools import lru_cache
from pathlib import Path

import numpy as np
import pytest

from airlean.air.compile import compile_metal
from air_ref.parse import load_kernel
from airlean.dispatch import DEFINITE, BufferBinding, BytesBinding, Dispatch
from sem_ref import run_dispatch
from airlean.errors import ToolError
from airlean.symb import bv, check_all_threads, check_symbolic_sizes, solver
from symb_ref import lean as symb_lean
from symb_ref import values as V
from air_ref import air_file

KDIR = Path(__file__).parents[1] / "kernels"


@lru_cache(maxsize=None)
def ll_path(src):
    return str(compile_metal(KDIR / src))


@lru_cache(maxsize=None)
def module(kernel, src="symb_cases.metal"):
    return load_kernel(ll_path(src), kernel)


def bb(i, arr, valid=True):
    b = np.ascontiguousarray(arr).tobytes()
    return BufferBinding(i, len(b), data=b, data_valid=valid)


def u32(i, v):
    return BytesBinding(i, np.uint32(v).tobytes())


def disp(k, grid, tpt, bufs, byts=(), kind="threadgroups", tgm=None):
    return Dispatch(kernel=k, dispatch_kind=kind, grid=tuple(grid) + (1,) * (3 - len(grid)),
                    threads_per_threadgroup=tuple(tpt) + (1,) * (3 - len(tpt)),
                    buffers=list(bufs), bytes_args=list(byts), threadgroup_memory=tgm or {})


def check(k, d, src="symb_cases.metal", **kw):
    return check_all_threads(air_file(module(k, src)), d, use_cache=False, **kw)


def definite(r):
    return sorted({(f.kind, f.line) for f in r.findings if f.tier == DEFINITE})


def lean_decided(r):
    """Every DEFINITE finding was proved by symbcheck."""
    for f in r.definite():
        assert f.details["symbcheck"].startswith("valid"), f.details


def assert_confirmed(r, kinds):
    assert r.verdict == "violation-confirmed", (r.verdict, r.stats, r.findings)
    assert {k for k, _ in definite(r)} == set(kinds), r.findings
    lean_decided(r)


def assert_safe(r):
    assert r.verdict == "safe-for-this-launch", (r.verdict, r.stats, r.findings)
    assert r.findings == []


N = 200 * 64


# --------------------------------------------------------------------------- unit kernels

@pytest.mark.toolchain
def test_middle_threadgroup_oob_found_and_confirmed():
    d = disp("mid_tg_oob_bug", (200,), (64,), [bb(0, np.zeros(N, np.float32))], [u32(1, N)])
    # the concrete sampler does not run threadgroup 37 and sees nothing
    c = run_dispatch(module("mid_tg_oob_bug"), d)
    assert (37, 0, 0) not in c.threadgroups_run
    assert not [f for f in c.findings if f.tier == DEFINITE]
    r = check("mid_tg_oob_bug", d)
    assert_confirmed(r, ["oob-write"])
    f = r.definite()[0]
    assert f.details["witness_tg"] == [37, 0, 0] and f.details["witness_lid"] == [5, 0, 0]
    assert f.details["source"] == "symb" and f.details["in_concrete_sample"] is False


@pytest.mark.toolchain
def test_middle_threadgroup_twin_safe():
    d = disp("mid_tg_oob_ok", (200,), (64,), [bb(0, np.zeros(N, np.float32))], [u32(1, N)])
    assert_safe(check("mid_tg_oob_ok", d))


@pytest.mark.toolchain
def test_partial_edge_threadgroup_is_modelled():
    a = np.ones(1000, np.float32)
    # dispatchThreads(1000) with 256-thread groups: the last group has 232 threads -> safe
    d = disp("noguard", (1000,), (256,), [bb(0, a), bb(1, np.zeros(1000, np.float32))],
             kind="threads")
    assert_safe(check("noguard", d))
    # dispatchThreadgroups(4) runs 1024 threads -> out of bounds
    d = disp("noguard", (4,), (256,), [bb(0, a), bb(1, np.zeros(1000, np.float32))])
    assert_confirmed(check("noguard", d), ["oob-read", "oob-write"])


@pytest.mark.toolchain
def test_division_by_zero_in_one_threadgroup():
    d = disp("mid_tg_div_bug", (200,), (64,), [bb(0, np.zeros(N, np.uint32))], [u32(1, N)])
    r = check("mid_tg_div_bug", d)
    assert_confirmed(r, ["div-by-zero"])
    assert r.definite()[0].details["witness_tg"] == [99, 0, 0]
    d = disp("mid_tg_div_ok", (200,), (64,), [bb(0, np.zeros(N, np.uint32))], [u32(1, N)])
    assert_safe(check("mid_tg_div_ok", d))


@pytest.mark.toolchain
@pytest.mark.parametrize("k,bug", [("strided_sum_ok", False), ("strided_sum_bug", True)])
def test_symbolic_trip_count_loop(k, bug):
    d = disp(k, (100,), (64,), [bb(0, np.ones(1000, np.float32)),
                                bb(1, np.zeros(6400, np.float32))], [u32(2, 1000)])
    r = check(k, d)
    if bug:
        assert_confirmed(r, ["oob-read"])
    else:
        assert_safe(r)


@pytest.mark.toolchain
@pytest.mark.parametrize("k,bug", [("local_array_ok", False), ("local_array_bug", True)])
def test_thread_local_array(k, bug):
    d = disp(k, (100,), (64,), [bb(0, np.zeros(6400, np.float32))])
    r = check(k, d)
    if bug:
        assert_confirmed(r, ["oob-read"])
    else:
        assert_safe(r)


@pytest.mark.toolchain
@pytest.mark.parametrize("k,bug", [("tg_mem_ok", False), ("tg_mem_bug", True)])
def test_threadgroup_memory(k, bug):
    d = disp(k, (100,), (64,), [bb(0, np.zeros(6400, np.float32))], tgm={"0": 256})
    r = check(k, d)
    if bug:
        assert_confirmed(r, ["oob-write"])
    else:
        assert_safe(r)


@pytest.mark.toolchain
def test_loop_bound_reports_incomplete_not_safe():
    d = disp("prefix_ok", (100,), (64,), [bb(0, np.ones(64, np.float32)),
                                          bb(1, np.zeros(6400, np.float32))])
    assert_safe(check("prefix_ok", d))                 # <= 64 symbolic iterations
    r = check("prefix_ok", d, unroll=4)
    assert r.verdict == "incomplete"
    assert "loop unroll bound reached" in r.stats["incomplete_reasons"]


@pytest.mark.toolchain
def test_data_dependent_index_never_definite_without_confirmation():
    src = np.ones(6400, np.float32)
    idx = np.arange(6400, dtype=np.uint32)
    d = disp("gather", (100,), (64,), [bb(0, src), bb(1, idx), bb(2, np.zeros(6400, np.float32))])
    assert_safe(check("gather", d))          # index range of the valid read-only buffer
    idx[3000] = 6400
    d = disp("gather", (100,), (64,), [bb(0, src), bb(1, idx), bb(2, np.zeros(6400, np.float32))])
    r = check("gather", d)
    assert r.verdict != "safe-for-this-launch"
    for f in r.findings:                     # anything DEFINITE must be the real bug
        assert f.tier != DEFINITE or (f.kind == "oob-read" and f.details["witness_tg"][0] == 46)


# --------------------------------------------------------------------------- 32-bit index overflow

def resample(k, nin, nout):
    return Dispatch(kernel=k, dispatch_kind="threads", grid=(nout, 1, 1),
                    threads_per_threadgroup=(256, 1, 1),
                    buffers=[bb(0, np.arange(nin, dtype=np.float32)),
                             bb(1, np.zeros(nout, np.float32))],
                    bytes_args=[u32(2, nin), u32(3, nout)])


RESAMPLE_SYM = {"nin": ("bytes", 2, 0, 32), "nout": ("bytes", 3, 0, 32), "G": ("grid", 0),
                "lin": ("buffer_length", 0), "lout": ("buffer_length", 1)}


def resample_pre(V_):
    return bv.And(bv.UGE(V_["nin"], 1), bv.ULE(V_["nin"], 1 << 20),
                  bv.UGE(V_["nout"], 1), bv.ULE(V_["nout"], 1 << 20),
                  V_["G"] == V_["nout"], V_["lin"] == 4 * V_["nin"],
                  V_["lout"] == 4 * V_["nout"])


@pytest.mark.toolchain
@pytest.mark.parametrize("k,kind", [("resample_u32", "oob-read"), ("resample_i32", "int-overflow")])
def test_index_overflow_symbolic_sizes_buggy(k, kind):
    m = module(k, "symb_overflow.metal")
    # recorded small sizes: safe for this launch
    assert_safe(check_all_threads(air_file(m), resample(k, 1000, 1000), use_cache=False))
    r = check_symbolic_sizes(air_file(m), resample(k, 1000, 1000), RESAMPLE_SYM, resample_pre)
    assert r.verdict == "violation-confirmed", (r.stats, r.findings)
    lean_decided(r)
    f = [f for f in r.definite() if f.kind == kind][0]
    vals = f.details["symbolic_values"]
    assert vals["nin"] * vals["nout"] >= 1 << 31          # the counterexample really overflows
    # the counterexample is a concrete dispatch that the interpreter confirms on its own
    from airlean.symb import SymSpec, concretize
    dc = concretize(resample(k, 1000, 1000), SymSpec(RESAMPLE_SYM, resample_pre), vals)
    c = run_dispatch(m, dc, tg_sample=[tuple(f.details["witness_tg"])])
    assert any(g.tier == DEFINITE and g.kind == kind and g.line == f.line for g in c.findings)


@pytest.mark.toolchain
def test_index_overflow_symbolic_sizes_fixed_is_safe():
    """The 64-bit index is right for every size: `gid * nin / nout < nin` from `gid < nout` is
    past what bit-blasting the 64-bit product and quotient decides, but symbcheck adds it as a
    proved fact (`AIRLean.Symb.Prog.holds_of_withDivFacts`) and proves the bound."""
    m = module("resample_u64", "symb_overflow.metal")
    r = check_symbolic_sizes(air_file(m), resample("resample_u64", 1000, 1000), RESAMPLE_SYM, resample_pre)
    assert_safe(r)


@pytest.mark.toolchain
def test_results_do_not_depend_on_earlier_checks():
    """Each check builds its terms in its own table and numbers its fresh names from 0: a
    kernel's witness sizes do not change with the kernels checked before it."""
    def run(k):
        r = check_symbolic_sizes(air_file(module(k, "symb_overflow.metal")), resample(k, 1000, 1000),
                                 RESAMPLE_SYM, resample_pre)
        return r.verdict, sorted((f.kind, f.line, f.tier, str(f.details["symbolic_values"]))
                                 for f in r.findings)
    first = run("resample_u32"), run("resample_i32")
    i32, u32 = run("resample_i32"), run("resample_u32")
    assert (u32, i32) == first


@pytest.mark.toolchain
def test_fresh_names_restart_in_each_check():
    """Fresh variable names order the search's inputs: each check numbers them from 0, so a
    check's witnesses and solver work do not depend on the checks the leaneval process ran
    before."""
    d = disp("mid_tg_oob_bug", (200,), (64,), [bb(0, np.zeros(N, np.float32))], [u32(1, N)])

    def run():
        r = check("mid_tg_oob_bug", d)
        return (r.verdict, r.stats["queries"], r.stats.get("paths"),
                sorted((f.kind, f.line, str(f.details.get("witness_tg"))) for f in r.findings))
    first = run()
    check("mid_tg_oob_ok", disp("mid_tg_oob_ok", (200,), (64,), [bb(0, np.zeros(N, np.float32))],
                                [u32(1, N)]))
    assert run() == first


@pytest.mark.toolchain
def test_exploration_budget_is_solver_work(monkeypatch):
    """The budget is counted in solver work and steps, not seconds; the wall clock is only a
    cap at several times the budget."""
    monkeypatch.setattr("airlean.symb.check.WALL_CAP", 1e9)
    d = disp("prefix_ok", (100,), (64,), [bb(0, np.ones(64, np.float32)),
                                          bb(1, np.zeros(6400, np.float32))])
    r = check("prefix_ok", d, budget_s=1e-4, confirm=False)
    assert r.verdict == "incomplete" and "work budget" in r.stats["incomplete_reasons"]


# --------------------------------------------------------------------------- building blocks

def test_float_folding_follows_each_kernels_ftz():
    """Folded float operations are cached per flush-to-zero mode, not per process."""
    from types import SimpleNamespace
    from symb_ref import ops
    tiny = 1e-39                    # a float32 denormal
    for ftz in (True, False, True):
        eng = SimpleNamespace(ftz=ftz)
        assert (ops.float_op(eng, "fadd", "float", tiny, 0.0) == 0.0) is ftz
        assert ops._fcmp1(eng, "oeq", tiny, 0.0) == int(ftz)


def test_overflow_conditions_exact():
    """Every pair of 8-bit operands, and the 64-bit corners."""
    sx = V.sext_int
    for w in (8, 64):
        x, y = bv.BitVec("x", w), bv.BitVec("y", w)
        m, lo, hi = (1 << w) - 1, -(1 << (w - 1)), (1 << (w - 1)) - 1
        vals = range(256) if w == 8 else [0, 1, 2, 3, m, m - 1, 1 << 63, (1 << 63) - 1,
                                          1 << 32, (1 << 32) + 1, 3 << 62, 5]
        for op, flags, pyf in [
                ("add", {"nsw"}, lambda a, b: not lo <= sx(a, w) + sx(b, w) <= hi),
                ("add", {"nuw"}, lambda a, b: a + b > m),
                ("sub", {"nsw"}, lambda a, b: not lo <= sx(a, w) - sx(b, w) <= hi),
                ("sub", {"nuw"}, lambda a, b: a < b),
                ("mul", {"nsw"}, lambda a, b: not lo <= sx(a, w) * sx(b, w) <= hi),
                ("mul", {"nuw"}, lambda a, b: a * b > m)]:
            c = V.overflow_cond(op, flags, V.S(x, w, 0, m), V.S(y, w, 0, m), w)
            for a in vals:
                for b in vals:
                    assert bv.value(c, {x: a, y: b}) == pyf(a, b), (op, flags, w, a, b)


@bv.fresh_context()
def test_an_input_bound_is_part_of_the_input():
    """Size mode explores launch shapes one after the other in one term context: lid0 of a
    64-thread shape must range over 64 values even after a 32-thread shape made its lid0."""
    small, big = bv.BitVec("lid0", 32, 31), bv.BitVec("lid0", 32, 63)
    assert small is not big and big.hi == 63
    s = solver.Solver(run=lambda qs, conflicts: pytest.fail("enumeration decides it"))
    s.push(bv.ULT(big, 64))
    assert s.check(big == 40) == ("sat", {big: 40})


@bv.fresh_context()
def test_narrowed_operations_mean_the_wide_ones():
    """The builder computes an operation of zero-extended or constant operands at the width
    its result needs (bv._narrow), a division or remainder by 2^k as a shift or a mask, an
    extract of a zero extension from the narrow input: on every value of 1-, 3- and 4-bit
    inputs the result is the 8-bit operation's."""
    a, b, c = bv.BitVec("a", 3), bv.BitVec("b", 4), bv.BitVec("c", 1)
    xs = [bv.ZeroExt(5, a), bv.ZeroExt(4, b), bv.ZeroExt(7, c)] + \
        [bv.BitVecVal(k, 8) for k in (0, 1, 2, 5, 7, 8, 16, 128, 200, 255)]
    envs = [{a: i, b: j, c: k} for i in range(8) for j in range(16) for k in range(2)]
    for op in ("add", "mul", "shl", "udiv", "urem", "eq", "ult", "ule", "sub", "lshr"):
        for x in xs:
            for y in xs:
                t = bv._bin(op, x, y)
                for env in envs:
                    want = bv.apply(op, 8, None, (8, 8), (bv.value(x, env), bv.value(y, env)))
                    assert bv.value(t, env) == want, (op, x, y, t, env)
    for hi in range(8):
        for lo in range(hi + 1):
            t = bv.Extract(hi, lo, xs[0])
            assert [bv.value(t, {a: i}) for i in range(8)] == \
                [(i >> lo) & ((1 << (hi - lo + 1)) - 1) for i in range(8)]
    assert bv.ZeroExt(4, bv.ZeroExt(2, a)).a == (a,)
    # a product of two narrow sizes is a narrow multiplier, zero-extended
    assert bv.ZeroExt(61, a) * bv.ZeroExt(60, b) is bv.ZeroExt(57, bv.ZeroExt(4, a) * bv.ZeroExt(3, b))


@bv.fresh_context()
def test_enumeration_ranges_sizes_by_their_bounds():
    """A 64-bit size bounded by a constant, a size an equation defines and a thread id below
    a symbolic count are enumerated (one value or one range per row, not a product), also
    when a size's bound comes in a later level; data without a bound goes to symbcheck."""
    n, m, t = bv.BitVec("n", 64), bv.BitVec("m", 64), bv.BitVec("t", 64)
    asked = []
    s = solver.Solver(run=lambda qs, conflicts: asked.append(qs) or ["unknown limit clauses=7"])
    s.push(bv.ULT(t, n))            # no bound on n yet
    s.push(m == n * 3)
    assert s.check(t == 5) == ("unknown", None) and len(asked) == 1
    s.push(bv.And(bv.ULE(1, n), bv.ULE(n, 300)))
    r, model = s.check(m == 900)
    assert r == "sat" and model[n] == 300 and model[m] == 900 and model[t] < 300
    assert s.check(bv.And(t == 299, m == 897)) == ("unsat", None)
    assert s.rows[-1].n == sum(range(1, 301))           # (n, t) pairs with t < n
    assert s.check(bv.ULT(t, bv.BitVec("d", 64)))[0] == "unknown" and len(asked) == 2
    assert s.work >= 2 * (solver.QUERY_WORK + 7 * solver.CLAUSE_WORK)


@bv.fresh_context()
def test_size_mode_narrows_the_sizes_the_contract_bounds(monkeypatch):
    """Sizes (and the contract's own inputs) that the contract bounds below 2^k become k-bit
    inputs, zero-extended, once the search proves the bounds (here by enumeration)."""
    from symb_ref import engine
    from symb_ref.check import SymSpec, contract_bounds
    monkeypatch.setattr(engine, "_symbcheck", lambda qs, c: pytest.fail("enumeration decides"))

    def pre(V_):
        rows = bv.BitVec("rows", 64)
        return bv.And(bv.UGE(V_["n"], 1), bv.ULE(V_["n"], 6656), bv.ULE(rows, 4),
                      V_["G"] == rows * 32, V_["lx"] == 2 * rows * V_["n"])
    spec = SymSpec({"n": ("bytes", 0, 0, 32), "G": ("grid", 0), "lx": ("buffer_length", 0)},
                   pre)
    his = contract_bounds(spec.constraints())
    assert {str(v.p): h for v, h in his.items()} == \
        {"n": 6656, "rows": 4, "G": 128, "lx": 53248}
    nar = spec.narrowed(1000)
    assert {str(v.p): t.a[0].w for v, t in nar.sub} == {"n": 13, "rows": 3, "G": 8, "lx": 16}
    assert all(v.w < 64 for c in nar.constraints() for v in bv.free_vars(c))
    assert nar.values({x: 7 for x in nar.inputs().values()}) == {"n": 7, "G": 7, "lx": 7}
    # a bound the contract does not imply is not used
    monkeypatch.setattr(engine, "_symbcheck", lambda qs, c: ["invalid n=8 clauses=1 ms=1"])
    monkeypatch.setattr(SymSpec, "constraints", lambda self: [bv.BitVec("n", 64) != 0])
    monkeypatch.setattr("symb_ref.check.contract_bounds",
                        lambda cs: {bv.BitVec("n", 64): 5})
    assert SymSpec({"n": ("grid", 0)}, None).narrowed(1000).sub == ()


@bv.fresh_context()
def test_columns_agree_with_value():
    """The search evaluates terms over numpy columns (bv.columns: enumeration) and one
    assignment at a time (bv.value: models, folding); both give every node the same value."""
    import random

    from test_lean_symb import _pred
    rng = random.Random(3)
    vs = [bv.BitVec(f"v{w}_{i}", w) for w in (1, 3, 4, 8) for i in range(2)]
    for _ in range(300):
        p = _pred(rng, vs, 3)
        nodes = bv.topo([p])
        ins = sorted(bv.free_vars(p), key=lambda v: v.p)
        env = [{v: rng.getrandbits(v.w) for v in ins} for _ in range(16)]
        cols = {v: np.array([e[v] for e in env], dtype=np.uint64) for v in ins}
        got = bv.columns(nodes, cols, 16, nodes)
        for t, col in zip(nodes, got):
            assert [int(x) for x in col] == [bv.value(t, e) for e in env], bv.sexpr(t)


# --------------------------------------------------------------------------- handwritten AIR

IR_DECLS = """
declare void @llvm.memset.p0i8.i64(i8*, i8, i64, i1)
declare void @llvm.memmove.p0i8.p0i8.i64(i8*, i8*, i64, i1)
declare float @air.sincos.f32(float, float*)
declare float @air.exp.f32(float)
declare float @air.fast_exp.f32(float)
declare float @air.fast_sqrt.f32(float)
declare float @air.sqrt.f32(float)
declare float @air.floor.f32(float)
declare float @air.fmin.f32(float, float)
declare float @llvm.pow.f32(float, float)
declare <2 x i32> @llvm.abs.v2i32(<2 x i32>, i1)
"""
# out[1000]: out of bounds of the n-element `out`
OOB_STORE = """  %bad = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 1000
  store i32 1, i32 addrspace(1)* %bad, align 4
  ret void
"""


def ir_launch(body, n=4):
    """test_sem_ir's kernel @k(int* out [[buffer(0)]], const int* in [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) with `body`, and a launch of one threadgroup of n
    threads with in = 0..n-1."""
    from test_sem_ir import DECLS, DL, HDR, MD

    from air_ref.parse import parse_module
    m = parse_module(DL + HDR + body + "\n}\n" + IR_DECLS + DECLS + MD, "t.ll")
    d = disp("k", (n,), (n,), [bb(0, np.zeros(n, np.int32)), bb(1, np.arange(n, dtype=np.int32))],
             kind="threads")
    return m, d


def ir_check(body, n=4):
    m, d = ir_launch(body, n)
    return check_all_threads(air_file(m), d, use_cache=False)


def branch_to_oob(cond):
    return f"""  br i1 {cond}, label %bug, label %ok
bug:
{OOB_STORE}ok:
  ret void"""


def test_merged_region_with_pointer_select():
    # a branch on unknown data (a load of the written buffer) is merged; inside the region a
    # select between two buffers needs a fork, which must refuse the merge, not crash
    r = ir_check("""entry:
  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  %x = load i32, i32 addrspace(1)* %p0, align 4
  %c = icmp sgt i32 %x, 0
  br i1 %c, label %a, label %b
a:
  %c2 = icmp ult i32 %gid, 2
  %q = select i1 %c2, i32 addrspace(1)* %out, i32 addrspace(1)* %in
  %v = load i32, i32 addrspace(1)* %q, align 4
  br label %b
b:
  %r = phi i32 [ %v, %a ], [ 0, %entry ]
  store i32 %r, i32 addrspace(1)* %p0, align 4
  ret void""")
    assert_safe(r)


def test_memmove_within_one_alloca():
    # bytes [1, 2, 2, ...]; memmove(a + 1, a, 8) gives [1, 1, 2, ...]: byte 2 is 2
    r = ir_check("""entry:
  %a = alloca [16 x i8], align 4
  %p = getelementptr inbounds [16 x i8], [16 x i8]* %a, i64 0, i64 0
  %p1 = getelementptr inbounds [16 x i8], [16 x i8]* %a, i64 0, i64 1
  %p2 = getelementptr inbounds [16 x i8], [16 x i8]* %a, i64 0, i64 2
  call void @llvm.memset.p0i8.i64(i8* %p, i8 1, i64 1, i1 false)
  call void @llvm.memset.p0i8.i64(i8* %p1, i8 2, i64 15, i1 false)
  call void @llvm.memmove.p0i8.p0i8.i64(i8* %p1, i8* %p, i64 8, i1 false)
  %v = load i8, i8* %p2, align 1
  %c = icmp eq i8 %v, 2
""" + branch_to_oob("%c"))
    assert_confirmed(r, ["oob-write"])


def test_misaligned_read_is_not_bounded_by_the_buffer_elements():
    # `in` holds 0..255 as int32, but an align-1 load at byte offset gid (> 64 candidates)
    # mixes two elements: at gid = 1 it is 1 << 24. The symbolic engine reads the value as
    # unknown data (not bounded by the elements); the interpreter reproduces the write, and
    # Lean's evaluator, which reads the witness thread's misaligned bytes, proves it
    r = ir_check("""entry:
  %b = bitcast i32 addrspace(1)* %in to i8 addrspace(1)*
  %p = getelementptr inbounds i8, i8 addrspace(1)* %b, i32 %gid
  %q = bitcast i8 addrspace(1)* %p to i32 addrspace(1)*
  %v = load i32, i32 addrspace(1)* %q, align 1
  %c = icmp ugt i32 %v, 255
""" + branch_to_oob("%c"), n=256)
    assert_confirmed(r, ["oob-write"])
    assert r.definite()[0].details["symbcheck_path"] == "air"


def test_without_symbcheck_is_a_tool_failure(monkeypatch):
    """No current leaneval: stage C runs in Lean, so the check stops (exit 4) naming
    `airlean setup --lean`, and the pipeline stage passes that on."""
    from airlean.symb import check as ck
    monkeypatch.setattr("airlean.leanexe.BIN", Path("/nonexistent"))
    with pytest.raises(ToolError, match="leaneval.*airlean setup --lean"):
        ir_check(OOB_STORE)
    m, d = ir_launch(OOB_STORE)
    monkeypatch.setattr("airlean.pipeline.ll_for_dispatch", lambda d, index, *_a: (air_file(m), "test"))
    with pytest.raises(ToolError):
        ck.symbolic_stage([d])


def test_symbcheck_models_are_checked(monkeypatch):
    """A model of symbcheck that does not satisfy its query here, or a query symbcheck rejects,
    is a bug in AIRLean: exit 4. symbcheck's answers are faked."""
    x = bv.BitVec("x", 8)
    hyps, claim = [bv.ULT(x, 4)], bv.ULT(x, 5)            # valid
    answers = {"valid": ["valid ms=1", "invalid x=0 ms=1"],
               "refuted": ["invalid x=9 ms=1", "invalid x=0 ms=1"],   # 9 is not below 4
               "bad hyps model": ["valid ms=1", "invalid x=7 ms=1"],
               "error": ["error bad ms=1", "invalid x=0 ms=1"]}
    for name, ans in answers.items():
        monkeypatch.setattr(symb_lean, "run", lambda qs, timeout=0, a=ans: a)
        if name == "valid":
            assert symb_lean.check_fault(hyps, claim) == (True, "valid ms=1")
        else:
            with pytest.raises(symb_lean.Mismatch):
                symb_lean.check_fault(hyps, claim)
    monkeypatch.delenv("PYTEST_CURRENT_TEST")                 # the same outside pytest
    with pytest.raises(symb_lean.Mismatch, match="tool bug.*symbcheck rejects"):
        symb_lean.check_fault(hyps, claim)
    monkeypatch.setattr(symb_lean, "run", lambda qs, timeout=0: ["invalid x=3 ms=1", "invalid x=0 ms=1"])
    ok, why = symb_lean.check_fault(hyps, bv.ULT(x, 3))
    assert not ok and "does not happen for every value" in why
    monkeypatch.setattr(symb_lean, "run", lambda qs, timeout=0: ["valid ms=1", "valid ms=1"])
    assert symb_lean.check_fault(hyps, claim)[0] is False      # vacuous: hypotheses unsat
    monkeypatch.setattr(symb_lean, "run", lambda qs, timeout=0: ["unknown limit ms=1", "invalid x=0 ms=1"])
    assert symb_lean.check_fault(hyps, claim) == (False, "unchecked: unknown limit ms=1")


def test_sincos_stores_through_its_pointer():
    # the cosine overwrites the 0.0 stored before; cos(0) = 1 for thread 0
    r = ir_check("""entry:
  %a = alloca float, align 4
  store float 0.0, float* %a, align 4
  %f = sitofp i32 %gid to float
  %s = call float @air.sincos.f32(float %f, float* %a)
  %cv = load float, float* %a, align 4
  %c = fcmp une float %cv, 0.0
""" + branch_to_oob("%c"))
    # the interpreter reproduces it, as SUSPECT: its cos is an accuracy model
    assert r.verdict != "safe-for-this-launch", r.stats
    assert [f.kind for f in r.findings] == ["oob-write"]


def test_bool_cell_read_as_byte_is_unknown():
    # an i1 store leaves the upper bits of its byte unspecified: an i8 load of it is unknown
    # (it used to return the i1 value itself, a value of the wrong width)
    r = ir_check("""entry:
  %a = alloca i8, align 1
  %pb = bitcast i8* %a to i1*
  %c0 = icmp ult i32 %gid, 2
  store i1 %c0, i1* %pb, align 1
  %v = load i8, i8* %a, align 1
  %c = icmp eq i8 %v, 1
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  %w = zext i1 %c to i32
  store i32 %w, i32 addrspace(1)* %p, align 4
  ret void""")
    assert_safe(r)


@pytest.mark.parametrize("y", ["add i64 %x, 1099511627776000", "add i64 0, 1099511627776000",
                               "add i64 0, -64"])
def test_integer_to_pointer_outside_every_allocation(y):
    # 1000 << 40 is the address range of allocation 1000, which does not exist; -64 is in the
    # range of alloca numbers, but no alloca has that one
    r = ir_check(f"""entry:
  %x = zext i32 %gid to i64
  %y = {y}
  %p = inttoptr i64 %y to i32 addrspace(1)*
  %v = load i32, i32 addrspace(1)* %p, align 4
  ret void""")
    assert r.verdict == "incomplete" and "invalid address" in str(r.stats["incomplete_reasons"])


def test_vector_select_of_pointers_into_two_buffers():
    # lane 0 is `out` or `in` depending on the thread: not modelled (no per-lane fork)
    r = ir_check("""entry:
  %c = icmp ult i32 %gid, 2
  %cv = insertelement <2 x i1> <i1 true, i1 true>, i1 %c, i32 0
  %a = insertelement <2 x i32 addrspace(1)*> undef, i32 addrspace(1)* %out, i32 0
  %b = insertelement <2 x i32 addrspace(1)*> undef, i32 addrspace(1)* %in, i32 0
  %s = select <2 x i1> %cv, <2 x i32 addrspace(1)*> %a, <2 x i32 addrspace(1)*> %b
  %p = extractelement <2 x i32 addrspace(1)*> %s, i32 0
  %v = load i32, i32 addrspace(1)* %p, align 4
  ret void""")
    assert r.verdict == "incomplete" and "vector select" in str(r.stats["incomplete_reasons"])


def test_symbolic_grid_without_symbolic_buffers_is_confirmed():
    # out has 4 elements; a grid of up to 8 threads writes past it. No buffer length is
    # symbolic, so no buffer can be too large for the replay.
    m, d = ir_launch("""  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void""")
    r = check_symbolic_sizes(air_file(m), d, {"G": ("grid", 0)}, lambda V_: bv.ULE(V_["G"], 8))
    assert r.verdict == "violation-confirmed", r.findings
    assert r.definite()[0].details["symbolic_values"]["G"] > 4


def test_size_mode_branch_on_buffer_contents_is_never_definite():
    # in[gid] > 0 holds for the recorded contents, which size mode only synthesizes: the
    # write is SUSPECT, also when the data-dependent branch is merged instead of forked
    m, d = ir_launch("""entry:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %p, align 4
  %c = icmp sgt i32 %x, 0
  br i1 %c, label %bug, label %ok
bug:
  %bad = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 1000
  store i32 1, i32 addrspace(1)* %bad, align 4
  br label %ok
ok:
  ret void""")
    # G == 4: the replay runs threads 1..3, whose in[gid] > 0 reproduce the write
    r = check_symbolic_sizes(air_file(m), d, {"G": ("grid", 0)}, lambda V_: V_["G"] == 4)
    assert r.stats["merged-regions"] == 1
    (f,) = r.findings
    assert f.tier != DEFINITE and "buffer contents" in f.details["reason"], f


@pytest.mark.parametrize("expr,bit", [
    ("call float @air.exp.f32(float %x)", 1), ("call float @air.fast_exp.f32(float %x)", 1),
    ("call float @air.fast_sqrt.f32(float %x)", 1), ("call float @llvm.pow.f32(float %x, float %x)", 1),
    ("fdiv fast float 1.0, %x", 1),
    ("call float @air.sqrt.f32(float %hx)", 1),             # sqrt(float(h))
    ("fadd fast float %m, 1.0", 1),                         # fused into fma(x, 1.1, 1)
    # fmin(-0, +0): which zero wins the tie depends on what the back end folds
    ("call float @air.fmin.f32(float %nz, float 0.0)", -2147483648)])
def test_approximate_float_result_is_unknown(expr, bit):
    # the GPU's value of expr may differ from the interpreter's accuracy model in any bit: a
    # branch on one bit of it is never decided from the model (one side used to be "safe")
    for pred in ("eq", "ne"):
        r = ir_check(f"""entry:
  %f = sitofp i32 %gid to float
  %x = fadd float %f, 1.5
  %nz = fneg float %f
  %h = fptrunc float %x to half
  %hx = fpext half %h to float
  %m = fmul fast float %x, 0x3FF19999A0000000
  %e = {expr}
  %i = bitcast float %e to i32
  %b = and i32 %i, {bit}
  %c = icmp {pred} i32 %b, 0
""" + branch_to_oob("%c"), n=1)
        assert r.verdict == "incomplete" and not r.definite(), (pred, r.stats, r.findings)


def test_exact_float_function_is_computed():
    # floor(1.5) = 1.0 (bits 0x3f800000) is exact on the GPU: the branch is decided
    verdicts = {ir_check(f"""entry:
  %f = sitofp i32 %gid to float
  %x = fadd float %f, 1.5
  %e = call float @air.floor.f32(float %x)
  %i = bitcast float %e to i32
  %c = icmp {pred} i32 %i, 1065353216
""" + branch_to_oob("%c"), n=1).verdict for pred in ("eq", "ne")}
    assert verdicts == {"violation-confirmed", "safe-for-this-launch"}


@pytest.mark.parametrize("ops", [
    "%s = add nuw i1 %c0, true", "%s = shl i1 true, %c0", "%s = mul nsw i1 %c0, %c0",
    # llvm.abs(INT_MIN, true) in a vector lane
    """%m = select i1 %c0, i32 -2147483648, i32 0
  %v = insertelement <2 x i32> zeroinitializer, i32 %m, i32 1
  %a = call <2 x i32> @llvm.abs.v2i32(<2 x i32> %v, i1 true)
  %e = extractelement <2 x i32> %a, i32 1
  %s = icmp eq i32 %e, 7"""])
def test_poison_of_bool_ops_and_vector_abs_reaches_a_branch(ops):
    r = ir_check(f"""entry:
  %c0 = icmp ult i32 %gid, 2
  {ops}
""" + branch_to_oob("%s"))
    assert r.verdict != "safe-for-this-launch", r.stats
    assert "int-overflow" in {f.kind for f in r.findings}, r.findings


def test_symbolic_grid_near_two_to_the_32():
    # 2^32 - 1 threads in threadgroups of 4: G + T - 1 wraps in 32 bits (0 threadgroups)
    m, d = ir_launch("""  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void""")
    r = check_symbolic_sizes(air_file(m), d, {"G": ("grid", 0)}, lambda V_: V_["G"] == 0xFFFFFFFF)
    assert r.verdict == "violation-confirmed", (r.stats, r.findings)


def test_query_dump(monkeypatch, tmp_path):
    """AIRLEAN_SYMB_DUMP: every query is written as a symbcheck query with the search's
    answer, which symbcheck gives again on the file alone."""
    monkeypatch.setenv("AIRLEAN_SYMB_DUMP", str(tmp_path))
    m, d = ir_launch(OOB_STORE)
    check_all_threads(air_file(m), d, use_cache=False)
    files = sorted(tmp_path.glob("q*.q"))
    assert files
    head = [f.read_text().split("\n", 1) for f in files]
    answers = symb_lean.run([q for _, q in head])
    for (h, _), a in zip(head, answers):
        assert {"sat": "invalid", "unsat": "valid"}[h.split()[1]] == a.split()[0], (h, a)


def test_all_threads_cache_key(monkeypatch):
    import airlean.symb.check as ck
    m, d = ir_launch(OOB_STORE)
    monkeypatch.setattr(ck, "_CACHE", {})
    # no confirmation attempt: SUSPECT only; a later call with attempts must not reuse it
    assert check_all_threads(air_file(m), d, attempts=0).verdict == "incomplete"
    assert check_all_threads(air_file(m), d).verdict == "violation-confirmed"
    # another AIR file is not served the cached result
    m2, _ = ir_launch("  ret void")
    assert_safe(check_all_threads(air_file(m2), d))


# --------------------------------------------------------------------------- recorded MLX bugs
# the known-bug fixtures of tests/fixtures/regress/ (one recorded launch, the buggy and the fixed
# kernel's AIR)


def regress_case(tmp_path, case_id):
    """(launch, buggy kernel, fixed kernel or None) of known-bug fixture `case_id`."""
    import gzip

    from test_regression_known import FX, MANIFEST, _dispatches
    c = next(c for c in MANIFEST if c["id"] == case_id)
    (d,) = _dispatches(c["dispatch"])

    def kernel(name):
        ll = tmp_path / name[:-3]
        ll.write_bytes(gzip.decompress((FX / name).read_bytes()))
        return load_kernel(str(ll), d.kernel)
    return d, kernel(c["buggy_ll"]), kernel(c["fixed_ll"]) if "fixed_ll" in c else None


@pytest.mark.parametrize("case,kind", [
    ("mlx4772_layer_norm", "oob-write"),
    ("mlx4740_fft", "oob-read"),
    ("mlx4430_strided_scan", "oob-read"),       # no fixed twin
    pytest.param("mlx4750_conv1d_flip", "oob-read", marks=pytest.mark.slow)])
def test_mlx_known_bug_all_threads(tmp_path, case, kind):
    """The shipped kernel on its recorded launch: confirmed; the fixed one: safe. (A bug found
    only outside the concrete sample: test_middle_threadgroup_oob_found_and_confirmed.)"""
    d, bug, fix = regress_case(tmp_path, case)
    r = check_all_threads(air_file(bug), d, budget_s=60, use_cache=False)
    assert r.verdict == "violation-confirmed" and kind in {f.kind for f in r.definite()}, r.stats
    lean_decided(r)
    if fix is not None:
        r = check_all_threads(air_file(fix), d, budget_s=60, use_cache=False)
        assert r.verdict == "safe-for-this-launch", (r.stats, r.findings)


@pytest.mark.slow
def test_mlx_conv2d_4653_found_outside_concrete_sample(tmp_path):
    d, bug, fix = regress_case(tmp_path, "mlx4653_conv2d_out_channels")
    r = check_all_threads(air_file(bug), d, budget_s=90, use_cache=False)
    assert r.verdict == "violation-confirmed"
    lean_decided(r)
    assert check_all_threads(air_file(fix), d, budget_s=90, use_cache=False).verdict == "safe-for-this-launch"


# --------------------------------------------------------------------------- stage C gate

GATE_SRC = """#include <metal_stdlib>
using namespace metal;
kernel void last_tg(device float* out [[buffer(0)]], constant uint& n [[buffer(1)]],
                    uint tgid [[threadgroup_position_in_grid]],
                    uint tid [[thread_position_in_threadgroup]],
                    uint gid [[thread_position_in_grid]]) {
  if (gid < n) out[gid] = 1.0f;
  if (tgid == 7 && tid == 5) out[n + OFF] = 0.0f;
}
"""


def gate_launch(off):
    n = 8 * 64
    d = disp("last_tg", (8,), (64,), [bb(0, np.zeros(n, np.float32))], [u32(1, n)])
    d.source = GATE_SRC.replace("OFF", off)
    return d


@pytest.mark.toolchain
def test_stage_c_runs_on_time_limited_launch(monkeypatch):
    """Stage B cut by the time limit (0 of 8 threadgroups) -> stage C checks
    the launch; DEFINITE only after the interpreter reproduced it on the witness threadgroup.
    A launch stage B ran whole is not checked again."""
    from airlean import analyze, symb
    calls = []
    real = symb.symbolic_stage
    monkeypatch.setattr(symb, "symbolic_stage", lambda ds, *a, **k: calls.append(1) or real(ds, *a, **k))

    def run(off, **kw):
        return analyze.analyze_dispatches([gate_launch(off)], gpu=False, workers=1, symb=True, **kw)
    a = run("1", sem_time_limit=1e-9)
    assert a.coverage.time_limited == [("last_tg", 0, 0, 0, 8)] and calls == [1]
    (f,) = a.bugs()
    assert (f.kind, f.tier, f.details["source"]) == ("oob-write", DEFINITE, "symb")
    assert f.details["witness_tg"] == [7, 0, 0] and f.details["symb_condition"]
    assert not run("-1", sem_time_limit=1e-9).findings      # the clean twin
    calls.clear()
    a = run("1")                                              # all 8 threadgroups ran
    assert calls == [] and [x.details.get("source", "sem") for x in a.bugs()] == ["sem"]


@pytest.mark.parametrize("op", ["udiv", "urem", "sdiv", "srem"])
def test_int_op_i1_division_fault(op):
    """i1 division by a symbolic divisor: the fault condition is `b == 0`, and for sdiv/srem
    also -1 / -1, which overflows i1 (LangRef; the Lean spec AIRLean.Sem.IntSpec.sdiv)."""
    from types import SimpleNamespace as NS
    from symb_ref import ops
    conds = []
    eng = NS(check=lambda st, kind, line, cond, dd, msg: conds.append(cond))
    a, b = V.fresh_int(1), V.fresh_int(1)
    ops.int_op(eng, None, NS(op=op, line=1, flags=[]), a, b, None, 1)
    want = bv.Or(bv.Not(b.e), bv.And(a.e, b.e)) if op[0] == "s" else bv.Not(b.e)
    for x in (0, 1):
        for y in (0, 1):
            env = {a.e: x, b.e: y}
            assert bv.value(conds[0], env) == bv.value(want, env), (x, y)
