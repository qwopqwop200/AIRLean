"""Stage A (airlean.gpu.check): the parallel validation phase with warm worker processes
gives the same results as the serial, fresh-process-per-replay path."""
from __future__ import annotations

import re

import pytest

pytestmark = pytest.mark.gpu

# MLX workloads with known bugs (airlean.dev.workloads_mlx), recorded in one program: 18
# launches, 6 with validation reports (FFT, scan, conv), 2 duplicates; serial + parallel ~8 s
NAMES = ["fft_partial_threadgroup", "cumsum_sliced_axis", "shift_by_width",
         "conv1d_large_filter_input_grad"]


def _key(r):
    # the validation layer reports the first invalid access it sees; which thread that is
    # varies from run to run (also between two serial runs), so offsets are not compared
    return (r.dispatch.seq, r.status, r.inputs_exact,
            sorted((f.kind, f.tier, re.sub(r"\d+", "#", f.message)) for f in r.findings))


def test_parallel_validation_matches_serial(tmp_path):
    pytest.importorskip("mlx.core")
    from airlean.dev.workloads_mlx import PRELUDE, WORKLOADS
    from airlean.gpu.check import check_dispatches
    from airlean.record.recorder import record
    code = dict((n, c) for n, _, c in WORKLOADS)
    ds = record(PRELUDE + "".join(code[n] for n in NAMES), tmp_path / "mlx.jsonl")
    serial = check_dispatches(ds, repeats=2, plain_isolate=False, workers=1)
    par = check_dispatches(ds, repeats=2, plain_isolate=False, workers=4)
    assert [_key(r) for r in par] == [_key(r) for r in serial]
    # the known MLX FFT out-of-bounds access is found either way
    assert any(f.details.get("source") == "gpu-validation" for r in par for f in r.findings)


def test_cb_waves_partition_independent_and_interleaved_command_buffers():
    from airlean.dispatch import Dispatch
    from airlean.gpu.check import _cb_waves

    def mk(seq, cb):
        return Dispatch(kernel="k", pid=1, epoch=1, seq=seq, command_buffer=cb)

    # Disjoint contiguous CBs become separate waves that can run in parallel.
    ds = [mk(0, 1), mk(1, 1), mk(2, 2), mk(3, 3), mk(4, 3)]
    waves = _cb_waves(ds)
    assert [[d.seq for d in w] for w in waves] == [[0, 1], [2], [3, 4]]

    # Interleaved CBs (cb 1 wraps cb 2) stay together in one wave; cb 3 stays independent.
    interleaved = [mk(0, 1), mk(1, 2), mk(2, 1), mk(3, 3)]
    waves2 = _cb_waves(interleaved)
    assert [[d.seq for d in w] for w in waves2] == [[0, 1, 2], [3]]


def test_parallel_phase1_across_command_buffers_matches_serial(tmp_path):
    """Multi-command-buffer recording with intra-CB chaining and plain_isolate=True runs
    phase-1 plain replays in parallel across command buffers and matches workers=1."""
    import sys

    from airlean.gpu.check import check_dispatches
    from airlean.hazard import events_path, load_traces
    from airlean.record.recorder import record

    prog = r"""
import struct, Metal
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void fill_idx(device int* idx [[buffer(0)]], constant int& bias [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    idx[i] = int(i) + bias;
}
kernel void use_idx(device const int* idx [[buffer(0)]], device const float* src [[buffer(1)]],
                    device float* out [[buffer(2)]], uint i [[thread_position_in_grid]]) {
    out[i] = src[idx[i]];
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
p_fill = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("fill_idx"), None)[0]
p_use = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("use_idx"), None)[0]
q = dev.newCommandQueue()
for N, bias in ((32, 0), (36, 0), (40, 100000), (44, 0)):  # 4 distinct command buffers; CB 2 chains an OOB index!
    idx = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
    src = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
    out = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
    src.contents().as_buffer(N * 4)[:] = struct.pack(f"<{N}f", *range(N))
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(p_fill)
    enc.setBuffer_offset_atIndex_(idx, 0, 0)
    enc.setBytes_length_atIndex_(struct.pack("<i", bias), 4, 1)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(min(N, 32), 1, 1))
    enc.setComputePipelineState_(p_use)
    enc.setBuffer_offset_atIndex_(idx, 0, 0)
    enc.setBuffer_offset_atIndex_(src, 0, 1)
    enc.setBuffer_offset_atIndex_(out, 0, 2)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(min(N, 32), 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
"""
    rec = tmp_path / "cbs.jsonl"
    ds = record([sys.executable, "-c", prog], rec)
    assert len(ds) == 8
    evs = load_traces(events_path(rec))
    serial = check_dispatches(ds, repeats=2, plain_isolate=True, workers=1, events=evs)
    par = check_dispatches(ds, repeats=2, plain_isolate=True, workers=4, events=evs)
    assert [_key(r) for r in par] == [_key(r) for r in serial]
    assert any(f.kind == "oob-read" for r in par for f in r.findings)
