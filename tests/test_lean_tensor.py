"""Tensor operations in the Lean stage B engine (lean/AIRLean/Sem/Tensor.lean): each launch of
the interpreter's tensor tests is decided in Lean with the interpreter's findings, stop reason
and steps. Needs `lake` (marker lean)."""
from __future__ import annotations

import pytest

import leandiff

from airlean import leanstageb
from airlean.dispatch import BufferBinding, Dispatch
from air_ref import air_file
from sem_ref import SemOptions, run_dispatch
from test_leanstageb import _view
import test_sem_conv
from test_sem_conv import UNMODELLED, _case, _dispatch, _st
from test_sem_ir import mod
from test_sem_tensor import EXTRA, _body

pytestmark = pytest.mark.lean
ll = test_sem_conv.ll                           # the compiled convolution2d kernels (a fixture)


def _same(m, d):
    """The launch in both engines: Lean decides it, with the interpreter's outcome."""
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert _view(got) == _view(want)
    assert (got.unsupported, got.steps, got.threadgroups_run) == (
        want.unsupported, want.steps, want.threadgroups_run)
    return want


def _memory(m, d, tmp_path):
    """The values the Lean finder's run leaves in memory are the interpreter's (a leandiff case
    of the launch, run by `leaneval` without `findings_only`)."""
    name = leandiff.export(tmp_path, m, d, "auto", 2_000_000, 0, SemOptions())
    [(_, got, why)] = leandiff.results(str(leanstageb.BINARY), [tmp_path / name])
    assert why is None and "findings_unsupported" not in got, (why, got.get("findings_unsupported"))


def _matmul_launch(in_bytes=2048):
    import numpy as np
    a = np.random.default_rng(0).integers(-4, 5, 512).astype(np.float32)
    return Dispatch(kernel="k", dispatch_kind="threads", grid=(32, 1, 1),
                    threads_per_threadgroup=(32, 1, 1),
                    buffers=[BufferBinding(0, 1024, data=bytes(1024), data_valid=True),
                             BufferBinding(1, in_bytes, data=a.tobytes()[:in_bytes],
                                           data_valid=True)])


@pytest.mark.parametrize("body, in_bytes", [
    (_body(), 2048), (_body(), 2048 - 64), (_body(rows_b=15), 2048 - 64),
    (_body(split="site"), 2048), (_body(split="ret"), 2048)],
    ids=["runs", "oob", "short-extents", "divergent-site", "returned"])
def test_lean_engine_runs_matmul2d(body, in_bytes):
    """matmul2d with device operands and a cooperative destination (tests/test_sem_tensor.py):
    the values stored, a read past the buffer through the extents, a scope that enters the run
    in part (DEFINITE at another site, SUSPECT when returned; both stop the launch)."""
    _same(mod(body, EXTRA), _matmul_launch(in_bytes))


def test_lean_engine_stores_the_interpreters_matmul2d_values(tmp_path):
    _memory(mod(_body(), EXTRA), _matmul_launch(), tmp_path)


def test_lean_engine_flushes_a_tiny_step_on_its_exact_value(tmp_path):
    """A product whose exact value is below 2^-126 but rounds to it is a zero
    (`tensorops.fma32z`, `Float.tinyFix`)."""
    import numpy as np
    d = _matmul_launch()
    a = np.zeros(512, np.float32)
    a[0], a[256] = 2.0 ** -63 * (1 - 2.0 ** -24), 2.0 ** -63     # A[0][0] * B[0][0]
    d.buffers[1] = BufferBinding(1, 2048, data=a.tobytes(), data_valid=True)
    m = mod(_body(), EXTRA)
    assert run_dispatch(m, d).buffers_out[0][:4] == bytes(4)
    _memory(m, d, tmp_path)


@pytest.mark.parametrize("tpt", [64, 128])
def test_lean_engine_checks_the_tensor_op_scope(tpt):
    """The launch-limit finding of a scope that does not match the threadgroup, and the stop of a
    run the interpreter does not model (tests/test_sem_ir.py)."""
    body = ("  %s = call i32 @air.get_simdgroup_size.i32()\n  %t = shl i32 %s, 2\n"
            "  call void @__tensorops_impl_matmul2d_op_run_cooperative_dv_f32_dv_f32_f32(i8* null, i32 %t)\n"
            "  ret void")
    extra = ("declare i32 @air.get_simdgroup_size.i32()\n"
             "declare void @__tensorops_impl_matmul2d_op_run_cooperative_dv_f32_dv_f32_f32(i8*, i32)\n")
    d = Dispatch(kernel="k", dispatch_kind="threadgroups", grid=(1, 1, 1),
                 threads_per_threadgroup=(tpt, 1, 1),
                 buffers=[BufferBinding(i, 4, data=bytes(4), data_valid=True) for i in (0, 1)])
    assert _same(mod(body, extra), d).unsupported


@pytest.mark.parametrize("split", ["site", "ret"])
def test_lean_engine_checks_a_threadgroup_scope_run(split):
    """matmul2d over execution_simdgroups<2> waits as a collective of the whole threadgroup;
    half of each SIMD-group at another site or returned is the interpreter's
    tensor-op-uniform finding and stop."""
    d = _matmul_launch()
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(64, 1, 1),
                 threads_per_threadgroup=(64, 1, 1), buffers=d.buffers)
    assert _same(mod(_body(split=split).replace("i32 32)", "i32 64)"), EXTRA), d).unsupported


def _conv(ll, kernel, arrays, nt, lengths=None, tmp_path=None):
    from air_ref.parse import load_kernel
    d = _dispatch(kernel, arrays, nt, lengths)
    r = _same(load_kernel(ll, d.kernel), d)
    if tmp_path is not None:
        _memory(load_kernel(ll, d.kernel), d, tmp_path)
    return r


@pytest.mark.toolchain
@pytest.mark.parametrize("kind", ["ct", "dv"])
@pytest.mark.parametrize("name", ["f32_acc_b2", "bf16", "u8_i8"])
@pytest.mark.parametrize("edge", [False, True])
def test_lean_engine_runs_convolution2d(ll, kind, name, edge, tmp_path):
    """The clean convolution2d kernels of tests/test_sem_conv.py, cooperative and device
    destinations, with whole and short extents: the interpreter's findings and values."""
    nt, arrays = _case(name, kind, edge)
    assert _conv(ll, f"{name}_{kind}", arrays, nt, tmp_path=tmp_path).findings == []


@pytest.mark.toolchain
@pytest.mark.parametrize("kind", ["ct", "dv"])
@pytest.mark.parametrize("what", ["rows", "weights", "batch", "destination"])
def test_lean_engine_finds_convolution2d_oob(ll, kind, what):
    """Each tensor cut short of what convolution2d touches (tests/test_sem_conv.py)."""
    nt, arrays = _case("f32_acc_b2", kind, edge=False)
    a, w, c, p = arrays[:4]
    if what == "weights":
        p[8 + 3] = 2                            # extent 2 rows of a 3 x 3 kernel
    if what == "batch":
        p[3] = 1                                # batch extent 1 of 2
    binding, cut = {"rows": (0, 4 * _st(a.shape)[2] * 4), "weights": (1, 2 * _st(w.shape)[3] * 4),
                    "batch": (0, _st(a.shape)[3] * 4), "destination": (2, c.nbytes - 4 * 8)}[what]
    assert _conv(ll, f"f32_acc_b2_{kind}", arrays, nt, {binding: cut}).findings


@pytest.mark.toolchain
@pytest.mark.parametrize("name,kind,field", list(UNMODELLED))
def test_lean_engine_stops_where_the_interpreter_does(ll, name, kind, field):
    """A destination MetalPerformancePrimitives writes outside of: the SUSPECT oob-write, then
    the interpreter's stop."""
    nt, arrays = _case(name, kind, edge=False)
    if field is not None:
        arrays[3][field] -= 1
    assert "convolution2d" in _conv(ll, f"{name}_{kind}", arrays, nt).unsupported
