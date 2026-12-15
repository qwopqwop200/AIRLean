"""Integer functions and SIMD votes, interpreter against the GPU, bit for bit.

These are the intrinsics that end up in addresses, divisors and branch conditions (`air.min` /
`air.clamp` / `air.mul_hi` / `air.simd_ballot` ...), where a wrong model gives a confident false
finding. Every MSL integer function runs on all triples of edge values (0, 1, 2, 3, max,
max - 1, min, min + 1, -1, ...) of each integer type; the kernels are free of undefined
behaviour, so the interpreter must report nothing above SUSPECT and agree on every output byte.
MSL leaves clamp with lo > hi and mul24 / mad24 outside 24 bits undefined; the GPU computes
min(max(x, lo), hi) and the full product of the low 24 bits (MEASURED, docs/apple-gpu.md 4.13).
"""
from __future__ import annotations

import itertools

import numpy as np
import pytest
from conftest import require_gpu_result

from airlean.air.compile import compile_metal
from air_ref.parse import load_kernel
from airlean.dispatch import BufferBinding, Dispatch
from sem_ref import run_dispatch

pytestmark = [pytest.mark.gpu, pytest.mark.toolchain]

runner = pytest.importorskip("airlean.gpu.runner")

SRC = r"""
#include <metal_stdlib>
using namespace metal;

template <typename T>
void ops(device const T* a, device const T* b, device const T* c, device T* o, uint i) {
  const uint W = sizeof(T) * 8;
  T x = a[i], y = b[i], z = c[i];
  device T* r = o + i * 26;
  r[0] = T(abs(x)); r[1] = T(absdiff(x, y)); r[2] = addsat(x, y); r[3] = subsat(x, y);
  r[4] = hadd(x, y); r[5] = rhadd(x, y); r[6] = mulhi(x, y); r[7] = madhi(x, y, z);
  r[8] = madsat(x, y, z); r[9] = clz(x); r[10] = ctz(x); r[11] = popcount(x);
  r[12] = reverse_bits(x); r[13] = rotate(x, y); r[14] = min(x, y); r[15] = max(x, y);
  r[16] = min3(x, y, z); r[17] = max3(x, y, z); r[18] = median3(x, y, z);
  r[19] = clamp(x, min(y, z), max(y, z));
  uint off = uint(y) % W, bits = uint(z) % (W - off + 1);
  r[20] = extract_bits(x, off, bits); r[21] = insert_bits(x, y, off, bits);
  r[22] = clamp(x, y, z);                                  // lo > hi: undefined in MSL
  T d = (y == 0 || y == T(-1)) ? T(1) : y;
  r[23] = x / d; r[24] = x % d;
  r[25] = rotate(x, T(~y));
}

#define K(T) kernel void ops_##T(device const T* a [[buffer(0)]], device const T* b [[buffer(1)]], \
  device const T* c [[buffer(2)]], device T* o [[buffer(3)]], uint i [[thread_position_in_grid]]) \
  { ops(a, b, c, o, i); }
K(char) K(uchar) K(short) K(ushort) K(int) K(uint) K(long) K(ulong)

#define K24(T) kernel void ops24_##T(device const T* a [[buffer(0)]], device const T* b [[buffer(1)]], \
  device const T* c [[buffer(2)]], device T* o [[buffer(3)]], uint i [[thread_position_in_grid]]) \
  { o[i * 2] = mul24(a[i], b[i]); o[i * 2 + 1] = mad24(a[i], b[i], c[i]); }
K24(int) K24(uint)

static ulong v(simd_vote b) { return ulong(simd_vote::vote_t(b)); }

kernel void votes(device const uint* a [[buffer(0)]], device ulong* o [[buffer(1)]],
                  uint i [[thread_position_in_grid]]) {
  uint x = a[i];
  device ulong* r = o + i * 8;
  r[0] = v(simd_ballot((x & 1) != 0));
  r[1] = v(simd_active_threads_mask());
  r[2] = simd_is_first() ? 1 : 0;
  r[3] = simd_any((x & 8) != 0) ? 1 : 0;
  r[4] = simd_all((x & 8) != 0) ? 1 : 0;
  if (x & 2) {                                             // a divergent subset of the lanes
    r[5] = v(simd_ballot((x & 4) != 0));
    r[6] = v(simd_active_threads_mask());
    r[7] = simd_is_first() ? 1 : 0;
  }
}
"""

OPS = ("abs absdiff addsat subsat hadd rhadd mulhi madhi madsat clz ctz popcount reverse_bits "
       "rotate min max min3 max3 median3 clamp extract_bits insert_bits clamp_inverted div rem "
       "rotate_not").split()
TYPES = {"char": np.int8, "uchar": np.uint8, "short": np.int16, "ushort": np.uint16,
         "int": np.int32, "uint": np.uint32, "long": np.int64, "ulong": np.uint64}


@pytest.fixture(scope="module")
def ll():
    return str(compile_metal(text=SRC, std="metal3.2"))


def _run_both(ll, kernel, arrays, out_bytes, tpt=64):
    bufs = [BufferBinding(index=i, length=a.nbytes, data=a.tobytes(), data_valid=True)
            for i, a in enumerate(arrays)]
    bufs.append(BufferBinding(index=len(arrays), length=out_bytes, data=bytes(out_bytes),
                              data_valid=True))
    n = len(arrays[0])
    d = Dispatch(kernel=kernel, dispatch_kind="threads", grid=(n, 1, 1),
                 threads_per_threadgroup=(min(n, tpt), 1, 1), buffers=bufs)
    g = runner.run_on_gpu(d, code=ll, isolate=False)
    require_gpu_result(g)
    r = run_dispatch(load_kernel(ll, kernel), d)
    assert r.unsupported is None, r.unsupported
    assert [f for f in r.findings if f.tier != "SUSPECT"] == []
    return r.buffers_out[len(arrays)], g.buffers_out[len(arrays)]


def _edges(dt):
    i = np.iinfo(dt)
    v = {0, 1, 2, 3, i.max, i.max - 1, i.min, i.min + 1, i.max // 3, 0x55 & i.max}
    if i.min < 0:
        v |= {-1, -2, -3}
    return np.array(sorted(v), dtype=dt)


def _mismatches(ri, gi, a, b, c, names):
    out = []
    for j, name in enumerate(names):
        bad = np.nonzero(ri[:, j] != gi[:, j])[0]
        if len(bad):
            k = bad[0]
            out.append(f"{name}: {len(bad)} lanes, e.g. ({a[k]}, {b[k]}, {c[k]}) -> "
                       f"interpreter {ri[k, j]}, GPU {gi[k, j]}")
    return out


@pytest.mark.parametrize("t", list(TYPES))
def test_integer_functions_bit_exact(ll, t):
    dt = TYPES[t]
    v = _edges(dt)
    a, b, c = (np.array(x, dt) for x in zip(*itertools.product(v, v, v)))
    ri, gi = _run_both(ll, f"ops_{t}", [a, b, c], len(a) * len(OPS) * a.itemsize)
    ri = np.frombuffer(ri, dt).reshape(-1, len(OPS))
    gi = np.frombuffer(gi, dt).reshape(-1, len(OPS))
    assert _mismatches(ri, gi, a, b, c, OPS) == []


@pytest.mark.parametrize("t", ["int", "uint"])
def test_mul24_outside_24_bits_bit_exact(ll, t):
    dt = TYPES[t]
    v = np.array([0, 1, 3, 0x7FFFFF, 0x800000, 0xFFFFFF, 0x1000000, 0x7FFFFFFF, 0x80000000,
                  0xFFFFFFFF, 12345678, 0xFF800000], np.uint32).view(dt)
    a, b, c = (np.array(x, dt) for x in zip(*itertools.product(v, v, v[:3])))
    ri, gi = _run_both(ll, f"ops24_{t}", [a, b, c], len(a) * 8)
    ri = np.frombuffer(ri, dt).reshape(-1, 2)
    gi = np.frombuffer(gi, dt).reshape(-1, 2)
    assert _mismatches(ri, gi, a, b, c, ["mul24", "mad24"]) == []


@pytest.mark.parametrize("n,tpt", [(64, 32), (54, 27), (12, 6), (40, 40)])
def test_simd_votes_bit_exact(ll, n, tpt):
    """simd_ballot / active_threads_mask / is_first / any / all over full, partial (27, 6) and
    two-SIMD-group (40) threadgroups, uniformly and in a divergent branch."""
    rng = np.random.default_rng(n)
    for a in (rng.integers(0, 16, n).astype(np.uint32), np.full(n, 15, np.uint32)):
        ri, gi = _run_both(ll, "votes", [a], n * 64, tpt=tpt)
        ri = np.frombuffer(ri, np.uint64).reshape(-1, 8)
        gi = np.frombuffer(gi, np.uint64).reshape(-1, 8)
        assert np.argwhere(ri != gi).tolist() == []
