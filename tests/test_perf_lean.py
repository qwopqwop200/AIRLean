"""The performance channel's SIMD access counts from the Lean finder (`leaneval`, case key
`access.simd`, lean/AIRLean/Sem/PerfFacts.lean) against the interpreter's run
they replace (tests/perf_ref.py): per (address space, IR line, direction) the same eight
counters and the same threadgroups too large to group, on the kernels of test_perf.py and
vector accesses, a loop with barriers, divergent lanes, a binding at an offset and indexes read
from unknown bytes."""
import struct

import pytest

from airlean.dispatch import BufferBinding, BytesBinding, Dispatch
from airlean.hazard.access import run_access
from perf_ref import perf_machine, run_interpreter
from test_perf import FACT_SRC, _fact, _launch

pytestmark = pytest.mark.toolchain

SRC = """#include <metal_stdlib>
using namespace metal;
kernel void vec(device const float4* x [[buffer(0)]], device float2* y [[buffer(1)]],
                uint i [[thread_position_in_grid]]) { y[i * 3u % 64u] = x[i].xy + x[(i * 7u) % 64u].zw; }
kernel void loop(device float* y [[buffer(0)]], uint l [[thread_position_in_threadgroup]],
                 uint i [[thread_position_in_grid]]) {
    threadgroup ushort t[256];
    float a = 0.0f;
    for (uint k = 0; k < 3u; k++) {
        t[(l * (k + 1u)) % 256u] = ushort(l + k);
        threadgroup_barrier(mem_flags::mem_threadgroup);
        a += float(t[(l * 33u) % 256u]);
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    y[i] = a;
}
kernel void diverge(device const uint* x [[buffer(0)]], device uint* y [[buffer(1)]],
                    uint i [[thread_position_in_grid]]) {
    if (i % 3u == 0u)
        y[i] = x[i * 5u % 64u];
    else
        y[i] = x[x[i] % 64u];
}
"""


def _d(kernel, bufs, n=64, tpt=64):
    return Dispatch(kernel=kernel, library_kind="source", source=SRC, dispatch_kind="threads",
                    grid=(n, 1, 1), threads_per_threadgroup=(tpt, 1, 1), seq=0, pid=1, buffers=bufs)


def _buf(i, n, bid, offset=0, valid=True):
    return BufferBinding(i, n, buffer_id=bid, offset=offset, alloc_length=n + offset,
                         data=bytes(n) if valid else None, data_valid=valid)


CASES = {
    "strided-1": _launch(0, n=1024, tpt=64),
    "strided-32": _launch(1, stride=32, n=1024, tpt=64),
    "ones": _fact(0, "ones", [("Y", bytes(1024))]),
    "copy": _fact(1, "copy", [("X", bytes(1024)), ("Y", bytes(1024))]),
    "tgstride": _fact(2, "tgstride", [("Y", bytes(1024))], bytes_args=[BytesBinding(1, struct.pack("<I", 32))]),
    "vec": _d("vec", [_buf(0, 1024, "X"), _buf(1, 512, "Y")]),
    "vec-offset": _d("vec", [_buf(0, 1024, "X", offset=16), _buf(1, 512, "Y", offset=8)]),
    "loop": _d("loop", [_buf(0, 1024, "Y")], n=256, tpt=128),
    "diverge": _d("diverge", [_buf(0, 256, "X"), _buf(1, 256, "Y")]),
    "diverge-unknown": _d("diverge", [_buf(0, 256, "X", valid=False), _buf(1, 256, "Y")]),
}
assert FACT_SRC


@pytest.mark.parametrize("name", sorted(CASES))
def test_simd_counts_are_the_interpreters(name):
    d = CASES[name]
    lean = run_access(d, 60.0, simd=True)
    ref, M = run_interpreter(d, perf_machine(), 60.0)
    assert M is not None and not lean.error and lean.complete == ref.complete
    assert lean.simd == M.pf_lines and lean.simd_dropped == M.pf_dropped
    assert any(c[0] for c in lean.simd.values())
