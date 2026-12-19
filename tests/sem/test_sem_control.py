"""Uninitialised (garbage) values deciding branches: reported only when the branch controls a
device-memory store (false-positive pattern from MLX scans, see docs/findings.md)."""
import struct
from pathlib import Path

import pytest
from air_ref.parse import load_kernel
from sem_ref import run_dispatch

from airlean.air.compile import compile_metal
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch

SRC = Path(__file__).parents[1] / "kernels" / "sem_control.metal"

pytestmark = pytest.mark.toolchain


@pytest.fixture(scope="module")
def ll():
    return str(compile_metal(SRC))


def _run(ll, kernel):
    m = load_kernel(ll, kernel)
    d = Dispatch(kernel=kernel, dispatch_kind="threadgroups", grid=(1, 1, 1),
                 threads_per_threadgroup=(128, 1, 1),   # 4 simdgroups: slots 4..31 never written
                 buffers=[BufferBinding(0, 128 * 4, data=bytes(128 * 4), data_valid=True,
                                        buffer_id="o")])
    return run_dispatch(m, d)


def test_garbage_in_discarded_lanes_is_not_a_bug(ll):
    r = _run(ll, "garbage_branch_discarded")
    assert [f for f in r.findings if f.tier == DEFINITE] == []


def test_garbage_controlling_a_device_store_is_a_bug(ll):
    r = _run(ll, "garbage_branch_controls_store")
    kinds = {f.kind for f in r.findings if f.tier == DEFINITE}
    assert "uninit-read" in kinds


def test_stale_binding_on_disabled_function_constant_arg(ll):
    m = load_kernel(ll, "fc_disabled_arg")
    from airlean.dispatch import BytesBinding
    d = Dispatch(kernel="fc_disabled_arg", dispatch_kind="threadgroups", grid=(1, 1, 1),
                 threads_per_threadgroup=(32, 1, 1),
                 function_constants={"0": {"type": "bool", "value": False}},
                 buffers=[BufferBinding(0, 32 * 4, data=bytes(32 * 4), data_valid=True,
                                        buffer_id="o")],
                 bytes_args=[BytesBinding(1, b"\x09\x00\x00\x00")])   # stale 4-byte setBytes
    r = run_dispatch(m, d)
    assert [f for f in r.findings if f.tier == DEFINITE] == []


def _alias_dispatch(kernel, offsets, out_size, extra=()):
    from airlean.dispatch import BytesBinding
    n = 32
    data = bytes(n * 4 * 2)
    return Dispatch(kernel=kernel, dispatch_kind="threadgroups", grid=(1, 1, 1),
                    threads_per_threadgroup=(n, 1, 1),
                    buffers=[BufferBinding(0, n * 4, offset=offsets[0], data=data[:n * 4],
                                           data_valid=True, buffer_id="src", alloc_length=n * 4 * 2),
                             BufferBinding(1, n * 4, offset=offsets[1], data=data[:n * 4],
                                           data_valid=True, buffer_id="src", alloc_length=n * 4 * 2),
                             BufferBinding(2, out_size, data=bytes(out_size), data_valid=True,
                                           buffer_id="dst")],
                    bytes_args=[BytesBinding(i, v) for i, v in extra])


def test_aliased_bindings_compare_equal(ll):
    """Bindings of one MTLBuffer at the same offset are the same pointer (ggml soft_max FP)."""
    m = load_kernel(ll, "alias_pointer_compare")
    d = _alias_dispatch("alias_pointer_compare", (0, 0), 32 * 4,
                        extra=[(3, (64).to_bytes(4, "little"))])   # past the MTLBuffer if taken
    r = run_dispatch(m, d)
    assert [f for f in r.findings if f.tier == DEFINITE] == []


def test_aliased_bindings_at_different_offsets(ll):
    m = load_kernel(ll, "alias_pointer_diff")
    d = _alias_dispatch("alias_pointer_diff", (0, 16), 32 * 8)
    r = run_dispatch(m, d)
    assert [f for f in r.findings if f.tier == DEFINITE] == []
    assert bytes(r.buffers_out[2][:8]) == (4).to_bytes(8, "little")   # 16 bytes / sizeof(float)


def _garbage_times_zero(ll, s_out):
    from airlean.dispatch import BytesBinding
    m = load_kernel(ll, "garbage_times_zero")
    d = Dispatch(kernel="garbage_times_zero", dispatch_kind="threadgroups", grid=(1, 1, 1),
                 threads_per_threadgroup=(32, 1, 1),
                 buffers=[BufferBinding(0, 32 * 8, data=bytes(range(256)), data_valid=True, buffer_id="w"),
                          BufferBinding(1, 32 * 4, data=bytes(32 * 4), data_valid=True, buffer_id="x"),
                          BufferBinding(2, 32 * 32, data=bytes(32 * 32), data_valid=True, buffer_id="o")],
                 bytes_args=[BytesBinding(3, (5).to_bytes(4, "little")),
                             BytesBinding(4, struct.pack("<f", s_out))])
    return run_dispatch(m, d)


def test_garbage_times_an_exact_zero_is_not_definite(ll):
    """MLX affine_qvm (vector shorter than 32): lanes past the end multiply their never-loaded
    weights by scale 0 and x 0; the product is 0 unless the garbage is inf or NaN."""
    r = _garbage_times_zero(ll, 0.0)
    assert [f for f in r.findings if f.tier == DEFINITE] == []
    assert any(f.kind == "uninit-read" for f in r.findings)      # still reported, as SUSPECT


def test_garbage_times_a_nonzero_is_definite(ll):
    r = _garbage_times_zero(ll, 1.0)
    assert "uninit-read" in {f.kind for f in r.findings if f.tier == DEFINITE}
