"""`airlean explain`'s witness trace from the Lean finder (lean/AIRLean/Sem/WitTrace.lean,
`explain.lean_trace`) against the interpreter's hooked run it replaced
(tests/explain_reference.py): the same AIR lines, values and hit, on planted defects
(tests/airsmith.py) and on kernels with a loop, a helper function and threadgroup memory."""
import struct

import airsmith
import explain_reference
import pytest
from air_ref import air_file
from air_ref.parse import load_kernel

from airlean.air.compile import compile_metal
from airlean.dispatch import BufferBinding, Dispatch
from airlean.lean import stageb as leanstageb
from airlean.report.explain import fmt_value, lean_trace

pytestmark = pytest.mark.toolchain

LAST = 40


def _same(src, d, tmp_path):
    """Every stage B finding of `d` with a witness thread: the Lean trace equals the
    interpreter's. Returns the number of findings compared."""
    ll = compile_metal(text=src, out_dir=tmp_path)
    module = load_kernel(str(ll), d.kernel)
    fs = [f for f in leanstageb.run_dispatch(air_file(module), d).findings if f.thread]
    for f in fs:
        steps, hit, _notes = lean_trace(air_file(module), d, f, LAST)
        ref, ref_hit = explain_reference.trace(module, d, f, LAST)

        def show(xs):
            return [(line, None if v is None else fmt_value(v)) for line, v in xs]
        assert (show(steps), hit) == (show(ref), ref_hit), f"{f.kind} at line {f.line}"
    return len(fs)


@pytest.mark.parametrize("kind", ["oob-read", "oob-write", "race", "uninit-read"])
def test_planted_defects(kind, tmp_path):
    pl = airsmith.plant(airsmith.generate(3, statements=3), kind)
    assert _same(pl.bug.src, airsmith.dispatch(pl.bug), tmp_path)


LOOP = """#include <metal_stdlib>
using namespace metal;
__attribute__((noinline)) float scale(float x, uint k) { return x * float(k) + 0.5f; }
kernel void loop(device float* out [[buffer(0)]], const device float* in [[buffer(1)]],
                 uint i [[thread_position_in_grid]], uint l [[thread_position_in_threadgroup]]) {
    threadgroup float t[4];
    t[l] = in[i];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    float s = t[(l + 1) % 4];
    for (uint k = 0; k < 4; k++)
        s += scale(in[i + k], k);      // in bounds for k < 4 - i: the fault is a later iteration
    out[i] = s;
}
"""

# a module of its own: the Lean finder runs the AIR trimmed to the kernel (`leandiff.trim_air`),
# so a global only another kernel uses (`t` above) would shift the addresses it prints
ATOM = """#include <metal_stdlib>
using namespace metal;
kernel void atom(device float* out [[buffer(0)]], const device float* in [[buffer(1)]],
                 device atomic_uint* n [[buffer(2)]], uint i [[thread_position_in_grid]]) {
    uint k = atomic_fetch_add_explicit(n, 1u, memory_order_relaxed);
    float s = simd_shuffle(in[i], (ushort)(i ^ 1u));
    out[i] = s + in[k + 1u];           // the last thread to add reads past `in`
}
"""


def _launch(kernel, n=16):
    return Dispatch(kernel=kernel, dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
                    buffers=[BufferBinding(0, n, buffer_id="o", data=bytes(n), data_valid=True),
                             BufferBinding(1, n, buffer_id="i", data=struct.pack(f"<{n // 4}f", *range(n // 4)),
                                           data_valid=True),
                             BufferBinding(2, 4, buffer_id="n", data=bytes(4), data_valid=True)])


def test_loop_call_and_threadgroup_memory(tmp_path):
    """The oob read happens in the loop's second iteration of thread 3 (not the line's first
    run), after a call into a helper (its steps are the thread's too) and a barrier."""
    assert _same(LOOP, _launch("loop"), tmp_path)


def test_atomic_and_collective(tmp_path):
    """An atomic's old value is in the trace (the interpreter ran it at once); a collective's
    result is not (the interpreter's thread waited there, as at a call or a barrier)."""
    assert _same(ATOM, _launch("atom"), tmp_path)
