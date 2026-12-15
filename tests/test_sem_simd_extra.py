"""SIMD prefix shadows, saturating subtraction and frexp in the interpreter.

An exclusive SIMD prefix gives lane i the combination of lanes < i, so its shadow must not
include lane i's own input. The bug this guards against: lane 0's result (the identity) took
lane 0's own shadow. This gave a false DEFINITE uninit-read in ggml `kernel_cumsum_blk_f32`.
"""
import math
import struct
from pathlib import Path

import pytest

from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, BytesBinding, Dispatch

SRC = Path(__file__).parent / "kernels" / "sem_simd_extra.metal"


def _buf(index, data, n):
    data = data + bytes(n - len(data))
    return BufferBinding(index, n, buffer_id=f"b{index}", alloc_length=n, data=data,
                         data_valid=True)


def _disp(kernel, n, buffers, bytes_args=()):
    return Dispatch(kernel=kernel, dispatch_kind="threads", grid=(n, 1, 1),
                    threads_per_threadgroup=(n, 1, 1), buffers=buffers,
                    bytes_args=[BytesBinding(i, v) for i, v in bytes_args])


@pytest.fixture(scope="module")
def ll():
    pytest.importorskip("llvmlite")
    from conftest import metal_toolchain
    if not metal_toolchain():
        pytest.skip("Metal compiler not available")
    from airlean.air.compile import compile_metal
    return str(compile_metal(SRC))


def _run(ll, d):
    from air_ref.parse import load_kernel
    from sem_ref import run_dispatch
    return run_dispatch(load_kernel(ll, d.kernel), d)


def _prefix(kernel, bad, keep=0xFFFFFFFF, n=8):
    return _disp(kernel, n, [_buf(0, struct.pack(f"<{n}f", *range(1, n + 1)), 4 * n),
                             _buf(1, b"", 4 * n)],
                 [(2, struct.pack("<I", bad)), (3, struct.pack("<I", keep))])


def _kinds(r):
    return [(f.kind, f.tier) for f in r.findings]


@pytest.mark.toolchain
def test_exclusive_prefix_own_lane_garbage_not_in_own_result(ll):
    """Only lane 0's input is garbage: lane 0's exclusive result (the identity) is clean,
    lane 1's result contains lane 0's input."""
    assert _kinds(_run(ll, _prefix("prefix_excl_garbage", bad=0, keep=0))) == []
    assert ("uninit-read", DEFINITE) in _kinds(_run(ll, _prefix("prefix_excl_garbage", bad=0, keep=1)))


@pytest.mark.toolchain
def test_exclusive_prefix_last_lane_garbage_is_clean(ll):
    """The garbage of the last lane reaches no lane's exclusive result (ggml cumsum shape)."""
    assert _kinds(_run(ll, _prefix("prefix_excl_garbage", bad=7))) == []


@pytest.mark.toolchain
def test_inclusive_prefix_own_lane_garbage_is_reported(ll):
    r = _run(ll, _prefix("prefix_incl_garbage", bad=7))
    assert ("uninit-read", DEFINITE) in _kinds(r)


@pytest.mark.toolchain
def test_usub_sat(ll):
    a = [5, 3, 0, 0xFFFFFFFF]
    b = [3, 5, 0, 1]
    d = _disp("usub_sat", 4, [_buf(0, struct.pack("<4I", *a), 16),
                              _buf(1, struct.pack("<4I", *b), 16), _buf(2, b"", 16)])
    r = _run(ll, d)
    assert r.unsupported is None and r.findings == []
    assert list(struct.unpack("<4I", r.buffers_out[2][:16])) == [2, 0, 0, 0xFFFFFFFE]


@pytest.mark.toolchain
def test_frexp(ll):
    xs = [8.0, -0.375, 0.0, 1.5]
    d = _disp("frexp_f32", 4, [_buf(0, struct.pack("<4f", *xs), 16), _buf(1, b"", 16),
                               _buf(2, b"", 16)])
    r = _run(ll, d)
    assert r.unsupported is None and r.findings == []
    m = struct.unpack("<4f", r.buffers_out[1][:16])
    e = struct.unpack("<4i", r.buffers_out[2][:16])
    assert list(zip(m, e)) == [math.frexp(x) for x in xs]


def test_metal_frexp_helper_matches_air_frexp(tmp_path):
    """Metal 4.0 (Xcode 17.6) lowers frexp(float, thread int&) to ___metal_frexp_float_pthreadint32."""
    from air_ref.parse import load_kernel
    from airlean import leanstageb
    from sem_ref import run_dispatch
    ll_text = """\
target datalayout = "e-p:64:64:64-i32:32:32-f32:32:32"
declare float @___metal_frexp_float_pthreadint32(float, i32*)
define void @frexp_f32(float addrspace(1)* %x, float addrspace(1)* %m, i32 addrspace(1)* %e, i32 %i) {
  %ex = alloca i32, align 4
  %idx = zext i32 %i to i64
  %px = getelementptr inbounds float, float addrspace(1)* %x, i64 %idx
  %v = load float, float addrspace(1)* %px, align 4
  %mv = call float @___metal_frexp_float_pthreadint32(float %v, i32* %ex)
  %pm = getelementptr inbounds float, float addrspace(1)* %m, i64 %idx
  store float %mv, float addrspace(1)* %pm, align 4
  %ev = load i32, i32* %ex, align 4
  %pe = getelementptr inbounds i32, i32 addrspace(1)* %e, i64 %idx
  store i32 %ev, i32 addrspace(1)* %pe, align 4
  ret void
}
!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, float addrspace(1)*, i32 addrspace(1)*, i32)* @frexp_f32, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5, !6}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.write"}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.write"}
!6 = !{i32 3, !"air.thread_position_in_grid"}
"""
    ll_path = tmp_path / "frexp_helper.ll"
    ll_path.write_text(ll_text)
    xs = [8.0, -0.375, 0.0, 1.5]
    d = _disp("frexp_f32", 4, [_buf(0, struct.pack("<4f", *xs), 16), _buf(1, b"", 16),
                               _buf(2, b"", 16)])
    r_py = run_dispatch(load_kernel(str(ll_path), "frexp_f32"), d)
    assert r_py.unsupported is None and r_py.findings == []
    m = struct.unpack("<4f", r_py.buffers_out[1][:16])
    e = struct.unpack("<4i", r_py.buffers_out[2][:16])
    assert list(zip(m, e)) == [math.frexp(x) for x in xs]
    r_lean = leanstageb.run_dispatch(str(ll_path), d)
    assert r_lean.unsupported is None and r_lean.findings == []
    d_oob = _disp("frexp_f32", 4, [_buf(0, struct.pack("<4f", *xs), 16), _buf(1, b"", 16),
                                   _buf(2, b"", 8)])
    for r in (run_dispatch(load_kernel(str(ll_path), "frexp_f32"), d_oob),
              leanstageb.run_dispatch(str(ll_path), d_oob)):
        assert ("oob-write", DEFINITE) in _kinds(r)


@pytest.mark.toolchain
def test_fill_up_constant_filling_from_inactive_lane_is_suspect(ll):
    """A constant filling operand read from an inactive lane: SUSPECT, not DEFINITE (torch
    2.15 nonzero computes correct results on M4 with this pattern). The lane gets the
    constant, as on M4, not its own data: the scan is right, so torch's scatter_nonzero_indices
    computes distinct output positions and no same-simdgroup write/write race follows."""
    d = _disp("fill_up_const_scan", 5, [_buf(0, struct.pack("<5I", 1, 0, 1, 1, 0), 20),
                                        _buf(1, b"", 20)])
    r = _run(ll, d)
    assert ("inactive-lane-read", SUSPECT) in _kinds(r)
    assert all(f.tier != DEFINITE for f in r.findings)
    assert struct.unpack("<5I", r.buffers_out[1][:20]) == (1, 1, 2, 3, 3)


@pytest.mark.toolchain
@pytest.mark.parametrize("k", [0, 2, 3, 10])
def test_simdgroup_matrix_lane_beyond_thread_elements(ll, k):
    """A fragment stored to private memory and read back: elements 0 and 1 are the lane's
    own and clean, element 5 (k = 10) is undefined (the fast store path keeps it so)."""
    a = struct.pack("<128f", *[float(i % 7) for i in range(128)])
    d = _disp("sgmm_frag_lane", 32, [_buf(0, a, 512), _buf(1, b"", 128)],
              [(2, struct.pack("<I", k))])
    r = _run(ll, d)
    assert r.unsupported is None
    if k < 4:
        assert r.findings == []
    else:
        [f] = r.findings
        assert (f.kind, f.tier) == ("undef-use", DEFINITE)
        assert "beyond thread_elements" in f.message
