"""Regression tests for interpose.m blob-store speedup (C hash set, out-of-lock
compression, batched flock/fwrite, optional LZ4 codec 3, staging buffer pool, and
MTLREC_AFTER stored in.blobs)."""
from __future__ import annotations

import json
import struct
import sys
from pathlib import Path

import pytest

from airlean.checks import nan
from airlean.record import pack, validate
from airlean.record import reader as recording
from airlean.record.recorder import record


def test_lz4_raw_pure_python_and_bounds_check():
    # Craft valid LZ4 raw block: 4 literals "ABCD" + match (offset=4, len=8) -> "ABCDABCDABCD"
    lz4_rle = bytes([(4 << 4) | 4]) + b"ABCD" + struct.pack("<H", 4)
    assert recording._decompress_lz4_raw_py(lz4_rle, 12) == b"ABCD" * 3
    assert recording._decompress_lz4_raw(lz4_rle, 12) == b"ABCD" * 3

    # Strict output cap rejects forged blocks that try to inflate past expected_len
    assert recording._decompress_lz4_raw_py(lz4_rle, 8) == b""
    assert recording._decompress_lz4_raw(lz4_rle, 8) == b""

    # Corrupt offset 0 or truncated input rejected
    assert recording._decompress_lz4_raw_py(bytes([(1 << 4) | 0]) + b"A" + b"\x00\x00", 16) == b""


@pytest.mark.gpu
def test_lz4_codec_and_after_in_blobs_end_to_end(tmp_path: Path):
    """Record a multi-chunk (>192 KiB) Metal workload with blob_codec='lz4' and after=True:
    verifies codec 3 records in .blobs, .after.jsonl using 'blob' references, Python + Lean
    decompression, validate(), nan._After, and rec pack."""
    prog = r"""
import struct, Metal
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void bump(device const uint* src [[buffer(0)]],
                 device uint* dst [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) {
    dst[i] = src[i] + 7u;
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
pso, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("bump"), None)
assert pso is not None, err
q = dev.newCommandQueue()
N = 65536  # 256 KiB -> 4 chunks of 64 KiB + manifest (tests batched flock/fwrite)
src = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
dst = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
# Highly compressible pattern so LZ4 beats raw
src.contents().as_buffer(N * 4)[:] = struct.pack(f"<{N}I", *[(i % 16) for i in range(N)])
dst.contents().as_buffer(N * 4)[:] = bytes(N * 4)
for _ in range(2):
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(pso)
    enc.setBuffer_offset_atIndex_(src, 0, 0)
    enc.setBuffer_offset_atIndex_(dst, 0, 1)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(256, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
"""
    rec = tmp_path / "lz4_after.jsonl"
    ds = record([sys.executable, "-c", prog], rec, after=True, blob_codec="lz4")
    assert len(ds) == 2

    # 1) Verify codec 3 (LZ4 raw) records exist in .blobs
    st = recording.open_store(rec)
    assert st is not None
    codecs = {v[4] for v in st.index.values()}
    assert 3 in codecs, f"expected LZ4 codec 3 in .blobs, got codecs {codecs}"

    # 2) Verify input snapshots decode identically in Python (libcompression and pure-Python)
    expected_src = struct.pack("<65536I", *[(i % 16) for i in range(65536)])
    expected_dst = struct.pack("<65536I", *[(i % 16) + 7 for i in range(65536)])
    assert ds[0].buffer(0).data == expected_src
    for bid, (at, n, sn, kind, codec) in st.index.items():
        if codec == 3:
            raw = st._read_bytes(at, sn)
            assert recording._decompress_lz4_raw_py(raw, n) == recording._decompress_lz4_raw(raw, n)

    # 3) Verify .after.jsonl uses 'blob' (not inline base64 'data') and resolves cleanly
    after_lines = [json.loads(ln) for ln in Path(f"{rec}.after.jsonl").read_text().splitlines() if ln.strip()]
    assert after_lines and all("blob" in a and "data" not in a for a in after_lines)
    after_map = recording.read_after(rec)
    assert after_map[ds[0].key()][1] == expected_dst
    assert nan._After(rec).get(ds[0].key(), 1) == expected_dst

    # 4) Verify validate() reports 0 problems
    rep = validate.validate(rec)
    assert rep.n_problems == 0, rep.problems

    # 5) Verify Lean (leaneval + airlean-check Blobs.lean) reads LZ4 codec 3 blobs cleanly
    from airlean import analyze
    a = analyze.run_pipeline(ds, rec, analyze.Options(gpu=False, workers=1))
    assert a.findings == []
    assert a.stats["sem:analyzed"] == 1
    assert not a.not_analysed

    # Also verify Lean's Blobs.lean directly replays a DEFINITE OOB from an LZ4-encoded recording
    oob_prog = r"""
import struct, Metal
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void oob_lz4(device const uint* idx [[buffer(0)]],
                    device uint* dst [[buffer(1)]],
                    uint i [[thread_position_in_grid]]) {
    dst[idx[i]] = 1u;
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, _ = dev.newLibraryWithSource_options_error_(SRC, None, None)
pso, _ = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("oob_lz4"), None)
q = dev.newCommandQueue()
N = 4096
idx = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
dst = dev.newBufferWithLength_options_(64, Metal.MTLResourceStorageModeShared)
vals = [0] * N
vals[0] = 5000
idx.contents().as_buffer(N * 4)[:] = struct.pack(f"<{N}I", *vals)
dst.contents().as_buffer(64)[:] = bytes(64)
cb = q.commandBuffer()
enc = cb.computeCommandEncoder()
enc.setComputePipelineState_(pso)
enc.setBuffer_offset_atIndex_(idx, 0, 0)
enc.setBuffer_offset_atIndex_(dst, 0, 1)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(4, 1, 1), Metal.MTLSizeMake(4, 1, 1))
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
"""
    oob_rec = tmp_path / "lz4_oob.jsonl"
    oob_ds = record([sys.executable, "-c", oob_prog], oob_rec, blob_codec="lz4")
    oob_st = recording.open_store(oob_rec)
    assert 3 in {v[4] for v in oob_st.index.values()}
    a_oob = analyze.run_pipeline(oob_ds, oob_rec, analyze.Options(gpu=False, workers=1))
    assert any(f.kind == "oob-write" and f.tier == "definite" for f in a_oob.findings)
    assert a_oob.stats["lean:verified"] >= 1

    # 6) Verify rec pack + unpack preserves LZ4 blobs cleanly
    archive = tmp_path / "packed.tar.gz"
    pack.pack_recording(rec, archive, redact_weights=True, weight_min_bytes=1024 * 1024)
    unpacked_dir = tmp_path / "unpacked"
    unpacked_rec = pack.unpack_recording(archive, unpacked_dir)
    assert recording.read_after(unpacked_rec)[ds[0].key()][1] == expected_dst


@pytest.mark.gpu
def test_staging_pool_gpu_snapshots_and_private_buffers(tmp_path: Path):
    """Repeated private-buffer and GPU-side snapshots exercise the staging buffer pool
    without corrupting contents or leaking across command buffers."""
    prog = r"""
import struct, Metal
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void copy_add(device const uint* a [[buffer(0)]],
                     device uint* b [[buffer(1)]],
                     constant uint& k [[buffer(2)]],
                     uint i [[thread_position_in_grid]]) {
    b[i] = a[i] + k;
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
pso, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("copy_add"), None)
assert pso is not None, err
q = dev.newCommandQueue()
N = 2048
src = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
priv = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModePrivate)
out = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
for step in range(4):
    src.contents().as_buffer(N * 4)[:] = struct.pack(f"<{N}I", *[step * 100 + i for i in range(N)])
    cb = q.commandBuffer()
    bl = cb.blitCommandEncoder()
    bl.copyFromBuffer_sourceOffset_toBuffer_destinationOffset_size_(src, 0, priv, 0, N * 4)
    bl.endEncoding()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(pso)
    enc.setBuffer_offset_atIndex_(priv, 0, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 1)
    enc.setBytes_length_atIndex_(struct.pack("<I", step + 1), 4, 2)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(64, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
"""
    rec = tmp_path / "staging_pool.jsonl"
    ds = record([sys.executable, "-c", prog], rec, env={"MTLREC_GPU_SNAPSHOT": "2"}, after=True)
    assert len(ds) == 4
    after_map = recording.read_after(rec)
    for step, d in enumerate(ds):
        got_in = struct.unpack("<2048I", d.buffer(0).data)
        assert got_in == tuple(step * 100 + i for i in range(2048))
        got_out = struct.unpack("<2048I", after_map[d.key()][1])
        assert got_out == tuple(step * 100 + i + step + 1 for i in range(2048))
    rep = validate.validate(rec)
    assert rep.n_problems == 0, rep.problems
