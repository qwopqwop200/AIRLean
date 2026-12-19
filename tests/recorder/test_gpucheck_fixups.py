"""Stage A (airlean.gpu.check) replays a launch with the pointer fixups the interpreter applies.

The recorder lists every aligned 8-byte value that falls inside a registered MTLBuffer as a
pointer fixup, and the GPU runner rewrites each one with the address of its replay buffer, which
changes from run to run. A PyTorch bool mask (bytes 0/1) holds such patterns
(0x0000010001000001 lies in the 2^40 heap of a 4 MB resource): rewriting them corrupted the mask
differently in each replay of `scatter_nonzero_indices_bool_uint`, a false CONFIRMED race from
the nondeterminism check (test_mps test_dropout). GPU-free: the GPU runs are stubbed; the
kernels' AIR comes from the Metal compiler."""
from __future__ import annotations

import itertools

import pytest

from airlean.dispatch import BufferBinding, BytesBinding, Dispatch
from airlean.engine.findings import SUSPECT
from airlean.gpu import check as gpucheck
from airlean.gpu import runner

SRC = """
#include <metal_stdlib>
using namespace metal;
kernel void fx(device const bool* m [[buffer(0)]], device long* out [[buffer(1)]],
               constant ulong& p [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  out[i] = m[i] ? long(p) : 0;
}
"""


def _launch(fixup_index, source=SRC):
    fix = {"in": "buffer" if fixup_index == 0 else "bytes", "index": fixup_index, "offset": 0,
           "target": "t", "target_offset": 0}
    return Dispatch(kernel="fx", source=source, seq=0, dispatch_kind="threads", grid=(8, 1, 1),
                    threads_per_threadgroup=(8, 1, 1),
                    buffers=[BufferBinding(0, 8, data=bytes([1, 0, 0, 0, 0, 1, 0, 0]),
                                           data_valid=True, buffer_id="m"),
                             BufferBinding(1, 64, data=bytes(64), data_valid=True, buffer_id="o")],
                    bytes_args=[BytesBinding(2, bytes(8))],
                    resources=[BufferBinding(-1, 64, data=bytes(64), data_valid=True, buffer_id="t")],
                    pointer_fixups=[fix])


def _races(monkeypatch, d):
    """The race findings of check_dispatches on d, with a GPU whose output differs from run to
    run whenever the replay rewrites a pointer (its address changes each run)."""
    n = itertools.count()

    def run(d, **kw):
        if kw.get("validation"):
            return runner.GpuResult()
        out = bytes(64) if not d.pointer_fixups else next(n).to_bytes(64, "little")
        return runner.GpuResult(buffers_out={0: d.buffers[0].data, 1: out})

    monkeypatch.setattr(runner, "run_on_gpu", run)
    res = gpucheck.check_dispatches([d], repeats=3, workers=1)
    assert res[0].dispatch is d         # analyze keys its launches by id()
    return [(f.kind, f.tier) for r in res for f in r.findings if f.kind == "race"]


@pytest.mark.toolchain
def test_address_like_bytes_in_a_bool_mask_are_data(monkeypatch):
    assert _races(monkeypatch, _launch(0)) == []


@pytest.mark.toolchain
def test_a_rewritten_pattern_in_a_byte_buffer_leaves_the_race_suspect(monkeypatch):
    """uchar data (a uint8 tensor) may be an argument buffer or plain bytes: the interpreter
    taints it, and a replay that rewrote it is no evidence of a race."""
    assert _races(monkeypatch, _launch(0, SRC.replace("const bool* m", "const uchar* m"))) == \
        [("race", SUSPECT)]
