"""Tests for Core AI custom Metal kernels target driver."""
from __future__ import annotations

import sys

import pytest

from airlean.targets import core_ai


def test_core_ai_cases_and_classification():
    assert {"attention", "matmul", "quant", "norm", "rope"} <= set(core_ai.CORE_AI_CASES)
    assert core_ai.classify_core_ai_kernel("flash_gqa_attention_f16") == "attention"
    assert core_ai.classify_core_ai_kernel("mpp_tiled_gemm_f32") == "matmul"
    assert core_ai.classify_core_ai_kernel("mxfp4_dequant_block") == "quant"
    assert core_ai.classify_core_ai_kernel("fused_rmsnorm_f16") == "norm"
    assert core_ai.classify_core_ai_kernel("apply_rope_kvcache") == "rope"
    assert core_ai.classify_core_ai_kernel("swiglu_gate") == "elementwise"
    assert core_ai.classify_core_ai_kernel("misc_helper") == "other"


@pytest.mark.gpu
def test_core_ai_analyze_live_metal_harness(tmp_path):
    """Record a custom Metal kernel harness with a buggy/fixed pair and analyse via core_ai."""
    from airlean.record.recorder import record

    prog = r"""
import struct, Metal
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void custom_rmsnorm_ok(device const float* inp [[buffer(0)]],
                              device float* out [[buffer(1)]],
                              uint i [[thread_position_in_grid]]) {
    out[i] = inp[i] * 0.5f;
}
kernel void custom_rope_oob(device const float* inp [[buffer(0)]],
                            device float* out [[buffer(1)]],
                            uint i [[thread_position_in_grid]]) {
    out[i] = inp[i + 1];
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
q = dev.newCommandQueue()
N = 32
buf_in = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
buf_in.contents().as_buffer(N * 4)[:] = struct.pack(f"<{N}f", *range(N))
buf_out = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
for kname in ("custom_rmsnorm_ok", "custom_rope_oob"):
    p = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_(kname), None)[0]
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(p)
    enc.setBuffer_offset_atIndex_(buf_in, 0, 0)
    enc.setBuffer_offset_atIndex_(buf_out, 0, 1)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(32, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
"""
    rec = tmp_path / "core_ai_harness.jsonl"
    ds = record([sys.executable, "-c", prog], rec)
    assert len(ds) == 2

    ca = core_ai.analyze_recording(rec, gpu=False, sem=True, workers=1)
    assert ca["dispatches"] == 2
    assert ca["custom_dispatches"] == 2
    assert ca["apple_dispatches"] == 0
    assert ca["families"]["norm"] == 1 and ca["families"]["rope"] == 1
    assert any(f["kind"] == "oob-read" and f["kernel"] == "custom_rope_oob" for f in ca["findings"])
    assert not any(f["kernel"] == "custom_rmsnorm_ok" for f in ca["findings"])


@pytest.mark.toolchain
def test_core_ai_clean_buggy_and_cli_main(tmp_path):
    """GPU-free regression for A3: 0-bug/1-bug exit codes, run_pipeline guards, and CLI log_row."""
    import json

    from airlean.dispatch import BufferBinding, Dispatch

    ok_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void custom_norm_ok(device const float* a [[buffer(0)]], device float* out [[buffer(1)]], "
        "uint i [[thread_position_in_grid]]) { out[i] = a[i]; }\n"
    )
    bug_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void custom_rope_oob(device const float* a [[buffer(0)]], device float* out [[buffer(1)]], "
        "uint i [[thread_position_in_grid]]) { out[i] = a[i + 1]; }\n"
    )
    bufs = [
        BufferBinding(0, 64, buffer_id="0xa", alloc_length=64, data=bytes(64), data_valid=True),
        BufferBinding(1, 64, buffer_id="0xb", alloc_length=64, data=bytes(64), data_valid=True),
    ]
    rec_ok = tmp_path / "ok.jsonl"
    rec_ok.write_text(Dispatch(kernel="custom_norm_ok", library_kind="source", source=ok_src,
                               dispatch_kind="threads", grid=(16, 1, 1), threads_per_threadgroup=(16, 1, 1),
                               pid=1, seq=0, buffers=bufs).to_json() + "\n")
    rec_bug = tmp_path / "bug.jsonl"
    rec_bug.write_text(Dispatch(kernel="custom_rope_oob", library_kind="source", source=bug_src,
                                dispatch_kind="threads", grid=(16, 1, 1), threads_per_threadgroup=(16, 1, 1),
                                pid=1, seq=0, buffers=bufs).to_json() + "\n")

    out_ca = tmp_path / "ca_out"
    assert core_ai.main(["--analyze", str(rec_ok), "--out", str(out_ca), "--no-gpu"]) == 0
    assert core_ai.main(["--analyze", str(rec_bug), "--out", str(out_ca), "--no-gpu"]) == 1
    ca_rows = [json.loads(line) for line in (out_ca / "summary.jsonl").read_text().splitlines()]
    assert len(ca_rows) == 2 and all("core_ai" in r for r in ca_rows)
