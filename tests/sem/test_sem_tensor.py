"""Metal 4 matmul2d in the interpreter without a GPU (tests/sem_ref/tensorops.py): handwritten
AIR in the form of the PyTorch 2.15 kernels (6-argument tensor descriptors, run without `_v2`).
A = the first 16 x 16 floats of `in`, B = the next 16 x 16, C = `out`; each SIMD-group runs
C = A @ B. tests/sem/test_sem_tensor_hw.py checks the model against the GPU."""
from __future__ import annotations

import numpy as np
from sem_ref import fp, run_dispatch
from sem_ref.tensorops import GRIDS, _guess_grid, fma32, layout
from test_sem_ir import mod

from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.engine.findings import gate_preview, tier_violation

F32 = 0x10000020
PRE = "i32 2, i32 16, i32 16, i32 16, i8 0, i8 0, i8 0, i32 0"


def _desc(name, base, rows):
    """A 16-column, `rows`-row row-major float tensor at `base`."""
    return f"""
  %{name} = alloca [32 x i8], align 8
  %{name}e = alloca [2 x i32], align 4
  %{name}s = alloca [2 x i32], align 4
  %{name}e0 = getelementptr [2 x i32], [2 x i32]* %{name}e, i64 0, i64 0
  store i32 16, i32* %{name}e0, align 4
  %{name}e1 = getelementptr [2 x i32], [2 x i32]* %{name}e, i64 0, i64 1
  store i32 {rows}, i32* %{name}e1, align 4
  %{name}s0 = getelementptr [2 x i32], [2 x i32]* %{name}s, i64 0, i64 0
  store i32 1, i32* %{name}s0, align 4
  %{name}s1 = getelementptr [2 x i32], [2 x i32]* %{name}s, i64 0, i64 1
  store i32 16, i32* %{name}s1, align 4
  %{name}p = bitcast [32 x i8]* %{name} to i8*
  %{name}ep = bitcast [2 x i32]* %{name}e to i8*
  %{name}sp = bitcast [2 x i32]* %{name}s to i8*
  call void @air.init_strided_private_tensor.i32.global(i8* %{name}p, i16 2, i8 addrspace(1)* {base}, i8* %{name}ep, i8* %{name}sp, i8 0)"""


def _body(rows_b=16, split=None):
    """split: lanes >= 16 run at a second site ('site') or return before the run ('ret')."""
    run = ("call void @__tensorops_impl_matmul2d_op_run_cooperative_dv_f32_dv_f32_f32(i8* %mdp, "
           "i8* %ap, i32 2, i8* %bp, i32 2, i8* %ctp, i32 32)")
    body = """
  %pa = bitcast i32 addrspace(1)* %in to i8 addrspace(1)*
  %pb = getelementptr i8, i8 addrspace(1)* %pa, i64 1024
  %pc = bitcast i32 addrspace(1)* %out to i8 addrspace(1)*""" + _desc("a", "%pa", 16) + \
        _desc("b", "%pb", rows_b) + _desc("c", "%pc", 16) + f"""
  %md = alloca [5 x i32], align 4
  %md0 = getelementptr [5 x i32], [5 x i32]* %md, i64 0, i64 0
  store i32 16, i32* %md0, align 4
  %md1 = getelementptr [5 x i32], [5 x i32]* %md, i64 0, i64 1
  store i32 16, i32* %md1, align 4
  %md2 = getelementptr [5 x i32], [5 x i32]* %md, i64 0, i64 2
  store i32 16, i32* %md2, align 4
  %md3 = getelementptr [5 x i32], [5 x i32]* %md, i64 0, i64 3
  store i32 0, i32* %md3, align 4
  %md4 = getelementptr [5 x i32], [5 x i32]* %md, i64 0, i64 4
  store i32 0, i32* %md4, align 4
  %mdp = bitcast [5 x i32]* %md to i8*
  %ct = alloca [8 x float], align 4
  %ctp = bitcast [8 x float]* %ct to i8*
  %lane = and i32 %gid, 31
  %hi = icmp uge i32 %lane, 16
  br i1 %hi, label %other, label %main
other:
  {"ret void" if split == "ret" else run if split == "site" else "br label %main"}
  {"br label %store" if split == "site" else ""}
main:
  {run}
  br label %store
store:
  call void @__tensorops_impl_matmul2d_op_cooperative_tensor_store_dv_f32({PRE}, i8* %ctp, i8* %cp, i32 2, i32 {F32}, i32 {F32}, i32 {F32}, i32 32)
  ret void"""
    return body.replace("\n  \n", "\n")


EXTRA = """
declare void @air.init_strided_private_tensor.i32.global(i8*, i16, i8 addrspace(1)*, i8*, i8*, i8)
declare void @__tensorops_impl_matmul2d_op_run_cooperative_dv_f32_dv_f32_f32(i8*, i8*, i32, i8*, i32, i8*, i32)
declare void @__tensorops_impl_matmul2d_op_cooperative_tensor_store_dv_f32(i32, i32, i32, i32, i8, i8, i8, i32, i8*, i8*, i32, i32, i32, i32, i32)
"""


def _run(body, in_bytes=2048, tpt=32, nsg_grid=1):
    rng = np.random.default_rng(0)
    a = rng.integers(-4, 5, 512).astype(np.float32)
    n = tpt * nsg_grid
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1),
                 threads_per_threadgroup=(tpt, 1, 1),
                 buffers=[BufferBinding(0, 1024, data=bytes(1024), data_valid=True),
                          BufferBinding(1, in_bytes, data=a.tobytes()[:in_bytes],
                                        data_valid=True)])
    from airlean.engine.runopts import SemOptions
    return run_dispatch(mod(body, EXTRA), d, options=SemOptions(ftz=True, nax=False)), a


def test_matmul2d_runs_and_stores():
    r, a = _run(_body())
    assert r.unsupported is None, r.unsupported
    assert [f for f in r.findings if f.tier != SUSPECT] == []
    want = a[:256].reshape(16, 16) @ a[256:].reshape(16, 16)
    assert (np.frombuffer(r.buffers_out[0], np.float32).reshape(16, 16) == want).all()


def test_oob_through_tensor_extents_is_found():
    """B's descriptor says 16 rows, the buffer ends inside its last row: the run reads past it.
    `tensor-op` graduated out of preview, so the finding stays DEFINITE without `--preview`."""
    r, _ = _run(_body(), in_bytes=2048 - 64)
    oob = [f for f in r.findings if f.kind == "oob-read"]
    assert oob and oob[0].tier == DEFINITE and oob[0].details["source"] == "tensor-op"
    assert tier_violation(oob[0]) is None
    gate_preview(oob)
    assert oob[0].tier == DEFINITE


def test_short_extents_are_not_read():
    """Rows outside B's extents are not read (they count as 0): no finding on a short buffer."""
    r, a = _run(_body(rows_b=15), in_bytes=2048 - 64)
    assert r.unsupported is None and [f for f in r.findings if f.tier != SUSPECT] == []
    b = a[256:512].reshape(16, 16).copy()
    b[15] = 0
    want = a[:256].reshape(16, 16) @ b
    assert (np.frombuffer(r.buffers_out[0], np.float32).reshape(16, 16) == want).all()


def test_uniform_entry():
    """Half of the SIMD-group runs at another site: DEFINITE barrier-divergence; half returns
    before the run: SUSPECT (as a return before a barrier). Both stop the launch."""
    for split, tier in (("site", DEFINITE), ("ret", SUSPECT)):
        r, _ = _run(_body(split=split))
        fs = [f for f in r.findings if f.kind == "barrier-divergence"]
        assert r.unsupported and fs and fs[0].tier == tier, (split, r.findings)
        assert fs[0].details["rule"] == "tensor-op-uniform"


def test_layouts():
    """Every element of a cooperative tensor has one owner; measured grids are used as such."""
    for (R, C, nsg), g in GRIDS.items():
        seen = set()
        for t in range(32 * nsg):
            lay, exact = layout(R, C, nsg, t)
            assert exact
            seen.update(lay)
        assert seen == {(r, c) for r in range(R) for c in range(C)}
    assert layout(16, 16, 2, 0)[1] is False and layout(20, 16, 1, 0) is None
    assert sum(_guess_grid(*k) != g for k, g in GRIDS.items()) == 3


def test_fma32_is_correctly_rounded():
    rng = np.random.default_rng(1)
    x = rng.standard_normal((3, 4000)).astype(np.float32).astype(np.float64)
    x[2] *= 1e-7
    got = fma32(x[0], x[1], x[2])
    want = [fp.fma_round(*map(float, v), fp.r32) for v in x.T]
    assert got.tolist() == want
