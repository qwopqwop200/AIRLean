"""Tests for bounded GGUF / safetensors model file mutation campaign (`airlean.fuzz.model_mutate`)."""
from __future__ import annotations

import json
import struct
import sys
from pathlib import Path

import pytest

from airlean.dispatch import DEFINITE
from airlean.fuzz.model_mutate import (
    GGML_TYPE_F32,
    GGUF_ALIGNMENT,
    GGUF_MAGIC,
    GGUF_VERSION,
    GgufTensor,
    build_gguf,
    build_safetensors,
    mutate_gguf_cases,
    mutate_safetensors_cases,
    run_mutation_campaign,
)

LOADER_RUNNER = r"""
import json, struct, sys
from pathlib import Path
import Metal

model_path, mode = Path(sys.argv[1]), sys.argv[2]
raw = model_path.read_bytes()
if len(raw) < 8:
    sys.exit(2)
hdr_len = struct.unpack("<Q", raw[:8])[0]
if hdr_len == 0 or 8 + hdr_len > len(raw):
    sys.exit(2)
try:
    hdr = json.loads(raw[8:8 + hdr_len].decode("utf-8"))
except Exception:
    sys.exit(2)
entry = hdr.get("weight")
if not isinstance(entry, dict) or entry.get("dtype") != "F32":
    sys.exit(2)
lo, hi = entry["data_offsets"]
payload = raw[8 + hdr_len:]
if lo < 0 or hi > len(payload) or hi <= lo:
    sys.exit(2)
shape = entry["shape"]
n = 1
for d in shape:
    n *= int(d)
if (hi - lo) != n * 4:
    sys.exit(2)

src = '''
#include <metal_stdlib>
using namespace metal;
kernel void apply_bug(device float* w [[buffer(0)]], constant uint& n [[buffer(1)]],
                      uint tid [[thread_position_in_grid]]) {
  uint base = tid & ~31u;
  if (base < n) w[tid] = w[tid] + 1.0f;
}
kernel void apply_ok(device float* w [[buffer(0)]], constant uint& n [[buffer(1)]],
                     uint tid [[thread_position_in_grid]]) {
  if (tid < n) w[tid] = w[tid] + 1.0f;
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(src, None, None)
assert lib is not None, err
fn = lib.newFunctionWithName_("apply_bug" if mode == "buggy" else "apply_ok")
pipe, err = dev.newComputePipelineStateWithFunction_error_(fn, None)
assert pipe is not None, err
buf = dev.newBufferWithLength_options_(n * 4, Metal.MTLResourceStorageModeShared)
buf.contents().as_buffer(n * 4)[:] = payload[lo:hi]
groups = (n + 31) // 32
q = dev.newCommandQueue()
cb = q.commandBuffer()
enc = cb.computeCommandEncoder()
enc.setComputePipelineState_(pipe)
enc.setBuffer_offset_atIndex_(buf, 0, 0)
enc.setBytes_length_atIndex_(struct.pack("<I", n), 4, 1)
enc.dispatchThreadgroups_threadsPerThreadgroup_(Metal.MTLSizeMake(groups, 1, 1), Metal.MTLSizeMake(32, 1, 1))
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
"""


def test_build_safetensors_and_mutations():
    blob = build_safetensors(
        {"w": ("F32", (2, 4), b"\x00" * 32)},
        metadata={"format": "pt"},
    )
    hdr_len = struct.unpack("<Q", blob[:8])[0]
    hdr = json.loads(blob[8:8 + hdr_len].decode("utf-8"))
    assert hdr["__metadata__"] == {"format": "pt"}
    assert hdr["w"] == {"dtype": "F32", "shape": [2, 4], "data_offsets": [0, 32]}
    assert len(blob) == 8 + hdr_len + 32

    cases = mutate_safetensors_cases()
    assert any(not c.malformed and c.name == "st_odd_tail_33_f32" for c in cases)
    assert any(c.malformed and c.name == "st_malformed_offset_oob" for c in cases)
    # Valid safetensors payloads carry numeric edge patterns (non-zero: subnormals, -0.0, Inf, NaN)
    f16_case = next(c for c in cases if c.name == "st_aligned_base_f16")
    hlen = struct.unpack("<Q", f16_case.payload[:8])[0]
    tdata = f16_case.payload[8 + hlen:]
    assert any(b != 0 for b in tdata) and struct.pack("<H", 0x7E00) in tdata and struct.pack("<H", 0x7C00) in tdata


def test_build_gguf_and_mutations():
    blob = build_gguf(
        [GgufTensor("tok.weight", (32, 2), GGML_TYPE_F32, b"\x01" * 256)],
        kv={"general.architecture": "llama", "llama.block_count": 1, "llama.rope.freq_base": 10000.0},
    )
    assert blob[:4] == GGUF_MAGIC
    ver, n_tensors, n_kv = struct.unpack("<IQQ", blob[4:24])
    assert ver == GGUF_VERSION and n_tensors == 1 and n_kv == 3
    assert len(blob) >= 256 and (len(blob) - 256) % GGUF_ALIGNMENT == 0

    cases = mutate_gguf_cases()
    assert any(not c.malformed and c.name == "gguf_q4_0_2blocks" for c in cases)
    assert any(c.malformed and c.name == "gguf_malformed_bad_magic" for c in cases)


@pytest.mark.gpu
@pytest.mark.toolchain
@pytest.mark.lean
def test_mutation_campaign_separates_loader_rejects_and_finds_tail_bug(tmp_path: Path):
    runner = tmp_path / "loader.py"
    runner.write_text(LOADER_RUNNER)

    all_cases = mutate_safetensors_cases(include_malformed=True)
    by_name = {c.name: c for c in all_cases}
    selected = [
        by_name["st_aligned_base_f32"],
        by_name["st_odd_tail_33_f32"],
        by_name["st_malformed_offset_oob"],
    ]

    bug_out = run_mutation_campaign(
        lambda p, _c: [sys.executable, str(runner), str(p), "buggy"],
        selected,
        tmp_path / "bug_run",
    )
    # 1. Valid aligned base -> analysed, clean
    assert bug_out[0].outcome == "analysed" and bug_out[0].dispatches == 1
    assert not [f for f in bug_out[0].findings if f.tier == DEFINITE]
    # 2. Mutated odd tail (4, 33) -> analysed, DEFINITE OOB write
    assert bug_out[1].outcome == "analysed" and bug_out[1].dispatches == 1
    assert any(f.tier == DEFINITE and f.kind == "oob-write" for f in bug_out[1].findings), bug_out[1].findings
    # 3. Malformed header -> loader_rejected, 0 dispatches, 0 findings (never a kernel bug!)
    assert bug_out[2].outcome == "loader_rejected" and bug_out[2].dispatches == 0 and bug_out[2].findings == []

    # Fixed loader/kernel stays clean across all three cases!
    ok_out = run_mutation_campaign(
        lambda p, _c: [sys.executable, str(runner), str(p), "fixed"],
        selected,
        tmp_path / "ok_run",
    )
    assert ok_out[0].outcome == "analysed" and not [f for f in ok_out[0].findings if f.tier == DEFINITE]
    assert ok_out[1].outcome == "analysed" and not [f for f in ok_out[1].findings if f.tier == DEFINITE]
    assert ok_out[2].outcome == "loader_rejected" and ok_out[2].findings == []
