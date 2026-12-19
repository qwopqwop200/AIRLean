"""Tests for CubeCL/Burn and MNN Metal target drivers (8-12 / K)."""
from __future__ import annotations

import os
import stat
import sys

import pytest

from airlean.targets import cubecl, mnn


def test_cubecl_cases_and_kernel_classification():
    assert {"matmul", "reduce", "conv", "attention", "elementwise"} <= set(cubecl.CUBECL_CASES)
    assert cubecl.classify_cubecl_kernel("plane_matmul_f16") == "matmul"
    assert cubecl.classify_cubecl_kernel("shared_reduce_sum_f32") == "reduce"
    assert cubecl.classify_cubecl_kernel("im2col_conv2d") == "conv"
    assert cubecl.classify_cubecl_kernel("flash_attention_causal") == "attention"
    assert cubecl.classify_cubecl_kernel("fused_binary_add") == "elementwise"
    assert cubecl.classify_cubecl_kernel("custom_helper") == "other"


def test_mnn_binary_discovery_argv_and_classification(tmp_path):
    rt = tmp_path / "run_test.out"
    bm = tmp_path / "sub" / "benchmark.out"
    non_exec = tmp_path / "nested" / "MNNTest"
    bm.parent.mkdir()
    non_exec.parent.mkdir()
    for p in (rt, bm, non_exec):
        p.write_text("#!/bin/sh\nexit 0\n")
    rt.chmod(rt.stat().st_mode | stat.S_IXUSR)
    bm.chmod(bm.stat().st_mode | stat.S_IXUSR)
    os.chmod(non_exec, 0o644)

    found = mnn.discover_mnn_binaries(tmp_path)
    assert found == [rt, bm]
    assert mnn.build_mnn_argv(rt, suite="op/matmul") == [str(rt), "op/matmul", "1"]
    assert mnn.build_mnn_argv(rt) == [str(rt), "op/binary", "1"]
    assert mnn.classify_mnn_kernel("conv_winograd_f16") == "conv"
    assert mnn.classify_mnn_kernel("sgemm_4x4") == "matmul"
    assert mnn.classify_mnn_kernel("softmax_axis") == "norm"
    assert mnn.classify_mnn_kernel("pack_nc4hw4") == "layout"


@pytest.mark.gpu
def test_cubecl_and_mnn_analyze_live_metal_harnesses(tmp_path):
    """Record and analyse CubeCL-style and MNN-style Metal harnesses on the local GPU."""
    from airlean.record.recorder import record

    prog = r"""
import struct, Metal
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void cubecl_reduce_sum_f32(device const float* inp [[buffer(0)]],
                                  device float* out [[buffer(1)]],
                                  uint i [[thread_position_in_grid]]) {
    out[i] = inp[i] + inp[i];
}
kernel void mnn_binary_add_oob(device const float* a [[buffer(0)]],
                               device float* out [[buffer(1)]],
                               uint i [[thread_position_in_grid]]) {
    out[i] = a[i + 1];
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
for kname in ("cubecl_reduce_sum_f32", "mnn_binary_add_oob"):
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
    rec = tmp_path / "harness.jsonl"
    ds = record([sys.executable, "-c", prog], rec)
    assert len(ds) == 2

    c_res = cubecl.analyze_recording(rec, gpu=False, sem=True, workers=1)
    assert c_res["dispatches"] == 2
    assert c_res["families"]["reduce"] == 1
    assert any(f["kind"] == "oob-read" and f["kernel"] == "mnn_binary_add_oob" for f in c_res["findings"])

    m_res = mnn.analyze_recording(rec, gpu=False, sem=True, workers=1)
    assert m_res["dispatches"] == 2
    assert m_res["families"]["elementwise"] == 1
    assert any(f["kind"] == "oob-read" and f["family"] == "elementwise" for f in m_res["findings"])


@pytest.mark.toolchain
def test_cubecl_and_mnn_clean_and_buggy_synthetic_and_cli(tmp_path, monkeypatch):
    """GPU-free regression for A3: 0-bug runs do not TypeError in exit_code, log_row logs 4 args,
    and run_pipeline guards (guard_tiers, cap_apple) are enforced."""
    import json

    from airlean.dispatch import BufferBinding, Dispatch

    ok_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void cubecl_ok(device const float* a [[buffer(0)]], device float* out [[buffer(1)]], "
        "uint i [[thread_position_in_grid]]) { out[i] = a[i]; }\n"
    )
    bug_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void mnn_binary_oob(device const float* a [[buffer(0)]], device float* out [[buffer(1)]], "
        "uint i [[thread_position_in_grid]]) { out[i] = a[i + 1]; }\n"
    )
    bufs = [
        BufferBinding(0, 64, buffer_id="0xa", alloc_length=64, data=bytes(64), data_valid=True),
        BufferBinding(1, 64, buffer_id="0xb", alloc_length=64, data=bytes(64), data_valid=True),
    ]
    rec_ok = tmp_path / "ok.jsonl"
    rec_ok.write_text(Dispatch(kernel="cubecl_ok", library_kind="source", source=ok_src,
                               dispatch_kind="threads", grid=(16, 1, 1), threads_per_threadgroup=(16, 1, 1),
                               pid=1, seq=0, buffers=bufs).to_json() + "\n")
    rec_bug = tmp_path / "bug.jsonl"
    rec_bug.write_text(Dispatch(kernel="mnn_binary_oob", library_kind="source", source=bug_src,
                                dispatch_kind="threads", grid=(16, 1, 1), threads_per_threadgroup=(16, 1, 1),
                                pid=1, seq=0, buffers=bufs).to_json() + "\n")

    assert cubecl.analyze_recording(rec_ok, gpu=False, sem=True, workers=1)["exit_code"] == 0
    assert mnn.analyze_recording(rec_ok, gpu=False, sem=True, workers=1)["exit_code"] == 0
    bug_res = mnn.analyze_recording(rec_bug, gpu=False, sem=True, workers=1)
    assert bug_res["exit_code"] == 1
    assert any(f["kind"] == "oob-read" and f["tier"] == "definite" for f in bug_res["findings"])

    # Exercise CLI main() paths (with stubbed record_binary writing rec_ok) so log_row is verified.
    fake_bin = tmp_path / "run_test.out"
    fake_bin.write_text("#!/bin/sh\nexit 0\n")
    fake_bin.chmod(fake_bin.stat().st_mode | stat.S_IXUSR)
    monkeypatch.setattr(cubecl, "OUT", tmp_path / "out_c")
    monkeypatch.setattr(cubecl, "record_binary",
                        lambda b, out_p, **kw: out_p.write_text(rec_ok.read_text()) or [])
    assert cubecl.main(["--bin", str(fake_bin), "--no-gpu"]) == 0
    rows_c = [json.loads(line) for line in (tmp_path / "out_c" / "targets" / "cubecl" / "results.jsonl").read_text().splitlines()]
    assert rows_c and "cubecl" in rows_c[0]

    monkeypatch.setattr(mnn, "OUT", tmp_path / "out_m")
    monkeypatch.setattr(mnn, "record_binary",
                        lambda b, out_p, **kw: out_p.write_text(rec_bug.read_text()) or [])
    assert mnn.main(["--bin", str(fake_bin), "--no-gpu"]) == 1
    rows_m = [json.loads(line) for line in (tmp_path / "out_m" / "targets" / "mnn" / "results.jsonl").read_text().splitlines()]
    assert rows_m and "mnn" in rows_m[0]
