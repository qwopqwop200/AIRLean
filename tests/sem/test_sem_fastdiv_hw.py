"""Fast-math fp32 division on an index path: the interpreter computes the GPU's
quotient x * rcp(y) (tests/sem_ref/fastdiv.py) from the measured reciprocal table
(airlean/gpu/fastdiv.py), bit for bit, and the index it feeds is exact, where the correctly
rounded quotient picks another element
(ggml upscale: `(long)(i / sf)`, docs/apple-gpu.md 4.6)."""
from __future__ import annotations

import numpy as np
import pytest
from air_ref.parse import load_kernel
from conftest import require_gpu_result
from sem_ref import run_dispatch
from sem_ref.fastdiv import fast_div

from airlean.air.compile import compile_metal
from airlean.dispatch import BufferBinding, Dispatch

pytestmark = [pytest.mark.gpu, pytest.mark.toolchain]

runner = pytest.importorskip("airlean.gpu.runner")

SRC = r"""
#include <metal_stdlib>
using namespace metal;
kernel void q(device const float* a [[buffer(0)]], device const float* b [[buffer(1)]],
              device float* o [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  float x = a[i] / b[i];
  o[2 * i] = x;
  o[2 * i + 1] = as_type<float>(int(x));                               // an index path
}
kernel void up(device const float* src [[buffer(0)]], constant float& sf [[buffer(1)]],
               device float* o [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  o[i] = src[long(float(i) / sf)];                                       // ggml upscale
}
"""


@pytest.fixture(scope="module")
def ll():
    return str(compile_metal(text=SRC, std="metal3.2", fast_math=True))


def _run(ll, kernel, n, bufs, out_bytes):
    bufs = [BufferBinding(index=i, length=len(x), data=x, data_valid=True)
            for i, x in enumerate(bufs)]
    bufs.append(BufferBinding(index=len(bufs), length=out_bytes, data=bytes(out_bytes),
                              data_valid=True))
    d = Dispatch(kernel=kernel, dispatch_kind="threads", grid=(n, 1, 1),
                 threads_per_threadgroup=(256, 1, 1), buffers=bufs)
    g = runner.run_on_gpu(d, code=ll, isolate=False)
    require_gpu_result(g)
    assert fast_div() is not None, "the GPU's reciprocal table could not be measured"
    r = run_dispatch(load_kernel(ll, kernel), d, tg_sample="all")
    assert r.unsupported is None, r.unsupported
    return r, np.frombuffer(r.buffers_out[len(bufs) - 1], np.uint32), \
        np.frombuffer(g.buffers_out[len(bufs) - 1], np.uint32)


def test_fast_division_bit_exact(ll):
    rng = np.random.default_rng(1)
    n = 1 << 14
    edge = np.array([0, 0x80000000, 1, 0x807FFFFF, 0x800000, 0x3F800000, 0x7F7FFFFF, 0x7F800000,
                     0xFF800000, 0x7FC00000, 0x3F7FFFFF, 0x00FFFFFF], np.uint32)
    a = rng.integers(0, 1 << 32, n, np.uint64).astype(np.uint32)
    b = rng.integers(0, 1 << 32, n, np.uint64).astype(np.uint32)
    k = len(edge) ** 2
    a[:k], b[:k] = np.repeat(edge, len(edge)), np.tile(edge, len(edge))
    mid = slice(k, n // 2)              # moderate exponents of both signs
    for x in (a, b):
        x[mid] = (x[mid] & 0x807FFFFF) | (rng.integers(100, 156, n // 2 - k).astype(np.uint32) << 23)
    # x * rcp(y) within 2^-22 of +-2^-126: flushed on its exact value (fp.rz32)
    from sem_ref.fastdiv import rcp

    from airlean.gpu.fastdiv import table
    w = slice(k, k + 4096)
    r = np.array([rcp(float(y), table()) for y in b[w].view(np.float32)])
    t = 2.0 ** -126 * (1 + rng.uniform(-1, 1, 4096) * 2.0 ** -22)
    a[w] = (t / r).astype(np.float32).view(np.uint32)
    _r, ri, gi = _run(ll, "q", n, [a.tobytes(), b.tobytes()], 8 * n)
    nan = np.isnan(ri.view(np.float32)) & np.isnan(gi.view(np.float32))
    bad = np.nonzero((ri != gi) & ~nan)[0]
    assert len(bad) == 0, [(hex(a[k // 2]), hex(b[k // 2]), hex(ri[k]), hex(gi[k])) for k in bad[:5]]




@pytest.mark.parametrize("sf", [1.01587307, 64 / 63, 7 / 3, 1.5])
def test_upscale_index_exact(ll, sf):
    n = 4096
    src = np.arange(n, dtype=np.float32)
    r, ri, gi = _run(ll, "up", n, [src.tobytes(), np.float32(sf).tobytes()], 4 * n)
    assert (ri == gi).all()
    assert not [f for f in r.findings if f.tier != "suspect"]
