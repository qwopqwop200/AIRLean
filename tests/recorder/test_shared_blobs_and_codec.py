"""Tests for cross-process shared blob store and codec 2 (4-byte shuffle + zlib)."""
from __future__ import annotations

import json
import struct
import subprocess
import sys

import pytest

from airlean.dispatch import DEFINITE
from airlean.errors import ToolError
from airlean.lean import exe as leanexe
from airlean.lean import stageb as leanstageb
from airlean.record import pack
from airlean.record import reader as recording
from airlean.record.recorder import record

_METAL_PROG = r"""
import struct, sys
import Metal

mode = sys.argv[1]
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void copy_idx(device const int* idx [[buffer(0)]],
                     device float* out [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    out[i] = float(idx[i]);
}
'''
N = 16384  # 64 KiB int32 buffer
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
p, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("copy_idx"), None)
assert p is not None, err
data = struct.pack(f"<{N}i", *[i * 3 for i in range(N)])
if mode == "oob":
    # Small out buffer triggers oob-write in Stage B
    out_len = 64
else:
    out_len = N * 4
b_idx = dev.newBufferWithLength_options_(len(data), Metal.MTLResourceStorageModeShared)
b_idx.contents().as_buffer(len(data))[:] = data
b_out = dev.newBufferWithLength_options_(out_len, Metal.MTLResourceStorageModeShared)
b_out.contents().as_buffer(out_len)[:] = bytes(out_len)
q = dev.newCommandQueue()
cb = q.commandBuffer()
enc = cb.computeCommandEncoder()
enc.setComputePipelineState_(p)
enc.setBuffer_offset_atIndex_(b_idx, 0, 0)
enc.setBuffer_offset_atIndex_(b_out, 0, 1)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N if mode == "ok" else 32, 1, 1),
                                         Metal.MTLSizeMake(32, 1, 1))
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
"""


@pytest.mark.gpu
def test_shared_blob_store_deduplicates_across_processes_and_packs(tmp_path):
    shared = tmp_path / "suite.blobs"
    r1 = tmp_path / "run1.jsonl"
    r2 = tmp_path / "run2.jsonl"

    ds1 = record([sys.executable, "-c", _METAL_PROG, "ok"], r1, shared_blobs=shared)
    assert len(ds1) == 1
    assert not (tmp_path / "run1.jsonl.blobs").exists()
    assert shared.is_file()
    size_after_first = shared.stat().st_size

    # Second separate process with identical 64 KiB buffer reuses existing blobs!
    ds2 = record([sys.executable, "-c", _METAL_PROG, "ok"], r2, shared_blobs=shared)
    assert len(ds2) == 1
    assert not (tmp_path / "run2.jsonl.blobs").exists()
    size_after_second = shared.stat().st_size
    assert size_after_second == size_after_first

    # Both Python and Lean read the exact original 64 KiB int32 data from the shared store.
    want = struct.pack("<16384i", *[i * 3 for i in range(16384)])
    loaded1 = list(recording.iter_dispatches(r1))
    loaded2 = list(recording.iter_dispatches(r2))
    assert loaded1[0].buffers[0].data == want
    assert loaded2[0].buffers[0].data == want

    # Verify Lean recread reads identical bytes from the shared blob store!
    r_lean = subprocess.run([str(leanexe.path("recread")), "dump", str(r2)],
                            capture_output=True, text=True, check=True, timeout=120)
    lines = [json.loads(ln) for ln in r_lean.stdout.splitlines() if ln.strip()]
    disps = [x for x in lines if "kernel" in x]
    assert len(disps) == 1, lines
    import hashlib
    assert disps[0]["buffers"][0]["data"] == [len(want), hashlib.sha256(want).hexdigest()]

    # Portable pack bundles the shared store into recording.jsonl.blobs and strips blobs_path.
    archive = tmp_path / "portable.tar.gz"
    pack.pack_recording(r2, archive)
    unpacked_dir = tmp_path / "unpacked"
    unpacked_rec = pack.unpack_recording(archive, unpacked_dir)
    assert (unpacked_dir / "recording.jsonl.blobs").is_file()
    meta_lines = [json.loads(l) for l in (unpacked_dir / "recording.jsonl.meta.jsonl").read_text().splitlines() if l.strip()]
    assert all("blobs_path" not in m for m in meta_lines)
    unpacked_ds = list(recording.iter_dispatches(unpacked_rec))
    assert unpacked_ds[0].buffers[0].data == want


@pytest.mark.gpu
def test_shuffle4_zlib_codec_beats_zlib_and_matches_lean(tmp_path):
    r_zlib = tmp_path / "zlib.jsonl"
    r_shuf = tmp_path / "shuf.jsonl"

    record([sys.executable, "-c", _METAL_PROG, "oob"], r_zlib, blob_codec="zlib", blob_level=1)
    record([sys.executable, "-c", _METAL_PROG, "oob"], r_shuf, blob_codec="shuffle-zlib", blob_level=6)

    zlib_size = (tmp_path / "zlib.jsonl.blobs").stat().st_size
    shuf_size = (tmp_path / "shuf.jsonl.blobs").stat().st_size
    # 4-byte shuffle + zlib crushes 64 KiB strided int32 indices dramatically vs plain zlib.
    assert shuf_size < zlib_size * 0.5, f"expected shuffle-zlib ({shuf_size}) << zlib ({zlib_size})"

    # Verify codec=2 record exists in the blob file.
    blob_bytes = (tmp_path / "shuf.jsonl.blobs").read_bytes()
    pos, codecs = 0, set()
    while pos + 28 <= len(blob_bytes):
        _id, _n, sn, _kind, codec = struct.unpack_from("<16sIIBB2x", blob_bytes, pos)
        codecs.add(codec)
        pos += 28 + sn
    assert 2 in codecs

    # Verify Python reads identical bytes from both recordings.
    d_z = list(recording.iter_dispatches(r_zlib))[0]
    d_s = list(recording.iter_dispatches(r_shuf))[0]
    assert d_z.buffers[0].data == d_s.buffers[0].data

    # Verify Lean recread decodes codec-2 blobs identically to Python!
    r_lean = subprocess.run([str(leanexe.path("recread")), "dump", str(r_shuf)],
                            capture_output=True, text=True, check=True, timeout=120)
    lines = [json.loads(ln) for ln in r_lean.stdout.splitlines() if ln.strip()]
    disps = [x for x in lines if "kernel" in x]
    assert len(disps) == 1, lines
    import hashlib
    assert disps[0]["buffers"][0]["data"] == [len(d_s.buffers[0].data),
                                              hashlib.sha256(d_s.buffers[0].data).hexdigest()]

    # Verify Lean (Stage B + airlean-rec) reads and confirms the OOB write from codec-2 blobs!
    from airlean.air.compile import compile_metal
    ll = compile_metal(text=d_s.source, out_dir=tmp_path / "ll")
    res = leanstageb.run_dispatch(ll, d_s)
    assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in res.findings), res


def test_blob_store_rejects_unknown_codec(tmp_path):
    bad = tmp_path / "bad.jsonl.blobs"
    # 28-byte header with codec=4 (unsupported)
    bad.write_bytes(struct.pack("<16sIIBB2x", b"\x00" * 16, 4, 4, 0, 4) + b"abcd")
    with pytest.raises(ToolError, match="bad blob record"):
        recording.open_store(tmp_path / "bad.jsonl")
