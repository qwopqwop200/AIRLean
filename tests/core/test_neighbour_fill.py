"""Neighbour-fill confirmation (gpucheck.neighbour_fill) on the real GPU."""
import pytest
from test_gpu_runner import SRC, f32

from airlean.dispatch import BufferBinding, Dispatch
from airlean.gpu.check import neighbour_fill

pytestmark = [pytest.mark.gpu, pytest.mark.toolchain]


def _d(kernel, *buffers):
    return Dispatch(kernel=kernel, source=SRC, dispatch_kind="threads", grid=(4, 1, 1),
                    threads_per_threadgroup=(4, 1, 1), buffers=list(buffers))


def test_read_past_the_end():
    # o[i] = a[i + 4096] with a of 4 floats: thread 0 reads bytes [16384, 16388) of a
    d = _d("oob_read", BufferBinding(0, 16, buffer_id="a", alloc_length=16, data=f32(1, 2, 3, 4), data_valid=True),
           BufferBinding(1, 16, buffer_id="o", alloc_length=16, data=bytes(16), data_valid=True))
    assert neighbour_fill(d, 0, 16384, 4, False)["observed"] is True
    assert neighbour_fill(d, 0, 16400, 4, False)["observed"] is False    # no thread reads there
    assert neighbour_fill(d, 0, 8, 4, False) is None                    # inside the buffer


def test_write_past_the_end():
    # a[i + 64] = 1 with a of 16 floats: thread 0 writes bytes [256, 260)
    d = _d("oob_write", BufferBinding(0, 64, buffer_id="a", alloc_length=64, data=bytes(64), data_valid=True))
    assert neighbour_fill(d, 0, 256, 4, True)["observed"] is True
    assert neighbour_fill(d, 0, 512, 4, True)["observed"] is False


def test_needs_exact_bytes():
    d = _d("oob_write", BufferBinding(0, 64, buffer_id="a", alloc_length=64))
    assert neighbour_fill(d, 0, 256, 4, True) is None
