"""Tests for dedupe signature alignment (compile_options / function_tables),
concurrent snapshot budget cap, and explicit blob write-failure reporting."""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.dispatch import load_jsonl
from airlean.engine.pipeline import launch_signature
from airlean.record.reader import gaps, write_failures
from airlean.record.recorder import ensure_built, recorder_env
from airlean.record.validate import validate

_COMPILE_OPTS_SCRIPT = """
import struct
import Metal

SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void k(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
              uint i [[thread_position_in_grid]]) {
    out[i] = a[i] * float(FACTOR);
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
q = dev.newCommandQueue()

def make_pso(factor: int):
    opts = Metal.MTLCompileOptions.new()
    opts.setPreprocessorMacros_({"FACTOR": str(factor)})
    lib, err = dev.newLibraryWithSource_options_error_(SRC, opts, None)
    assert lib is not None, err
    pso, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("k"), None)
    assert pso is not None, err
    return pso

p1 = make_pso(2)
p2 = make_pso(3)
n = 64
a = dev.newBufferWithLength_options_(n * 4, Metal.MTLResourceStorageModeShared)
a.contents().as_buffer(n * 4)[:] = struct.pack(f"<{n}f", *range(n))
out = dev.newBufferWithLength_options_(n * 4, Metal.MTLResourceStorageModeShared)

for p in (p1, p1, p2, p2):
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(p)
    enc.setBuffer_offset_atIndex_(a, 0, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 1)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(n, 1, 1), Metal.MTLSizeMake(32, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
"""

_FUNC_TABLE_SCRIPT = """
import struct
import Metal

SRC = '''
#include <metal_stdlib>
using namespace metal;
[[visible]] float fn_a(float x) { return x + 1.0f; }
[[visible]] float fn_b(float x) { return x * 2.0f; }
kernel void k(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
              visible_function_table<float(float)> tbl [[buffer(2)]],
              uint i [[thread_position_in_grid]]) {
    out[i] = tbl[0](a[i]);
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
q = dev.newCommandQueue()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
fa = lib.newFunctionWithName_("fn_a")
fb = lib.newFunctionWithName_("fn_b")
fk = lib.newFunctionWithName_("k")
lf = Metal.MTLLinkedFunctions.linkedFunctions()
lf.setFunctions_([fa, fb])
desc = Metal.MTLComputePipelineDescriptor.new()
desc.setComputeFunction_(fk)
desc.setLinkedFunctions_(lf)
pso, err = dev.newComputePipelineStateWithDescriptor_options_reflection_error_(desc, 0, None, None)
assert pso is not None, err
td = Metal.MTLVisibleFunctionTableDescriptor.visibleFunctionTableDescriptor()
td.setFunctionCount_(1)
tbl = pso.newVisibleFunctionTableWithDescriptor_(td)
ha = pso.functionHandleWithFunction_(fa)
hb = pso.functionHandleWithFunction_(fb)

n = 32
a = dev.newBufferWithLength_options_(n * 4, Metal.MTLResourceStorageModeShared)
a.contents().as_buffer(n * 4)[:] = struct.pack(f"<{n}f", *range(n))
out = dev.newBufferWithLength_options_(n * 4, Metal.MTLResourceStorageModeShared)

for h in (ha, ha, hb, hb):
    tbl.setFunction_atIndex_(h, 0)
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(pso)
    enc.setBuffer_offset_atIndex_(a, 0, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 1)
    enc.setVisibleFunctionTable_atBufferIndex_(tbl, 2)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(n, 1, 1), Metal.MTLSizeMake(n, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
"""

_CONCURRENT_BUDGET_SCRIPT = """
import threading
import Metal, numpy as np

SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void k(device uchar* a [[buffer(0)]], uint i [[thread_position_in_grid]]) { a[i] = a[i]; }
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
pso, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("k"), None)
assert pso is not None, err
q = dev.newCommandQueue()

N_THREADS = 6
rng = np.random.default_rng(42)
bufs = []
for _ in range(N_THREADS):
    raw = rng.integers(0, 256, 256_000, dtype=np.uint8).tobytes()
    bufs.append(dev.newBufferWithBytes_length_options_(raw, len(raw), Metal.MTLResourceStorageModeShared))

bar = threading.Barrier(N_THREADS)

def worker(idx):
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(pso)
    enc.setBuffer_offset_atIndex_(bufs[idx], 0, 0)
    bar.wait()
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(64, 1, 1), Metal.MTLSizeMake(64, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()

ts = [threading.Thread(target=worker, args=(i,)) for i in range(N_THREADS)]
for t in ts:
    t.start()
for t in ts:
    t.join()
"""

_BLOB_IO_FAIL_SCRIPT = """
import resource, signal
import Metal, numpy as np

SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void k(device uchar* a [[buffer(0)]], uint i [[thread_position_in_grid]]) { a[i] = a[i]; }
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
pso, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("k"), None)
assert pso is not None, err
q = dev.newCommandQueue()

rng = np.random.default_rng(99)
raw = rng.integers(0, 256, 128_000, dtype=np.uint8).tobytes()
buf = dev.newBufferWithBytes_length_options_(raw, len(raw), Metal.MTLResourceStorageModeShared)

# Cap per-file size to 16 KiB so the 128 KiB incompressible blob fails with EFBIG while
# the tiny JSONL / meta files (< 4 KiB) continue to write cleanly.
signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
resource.setrlimit(resource.RLIMIT_FSIZE, (16384, 16384))

cb = q.commandBuffer()
enc = cb.computeCommandEncoder()
enc.setComputePipelineState_(pso)
enc.setBuffer_offset_atIndex_(buf, 0, 0)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(64, 1, 1), Metal.MTLSizeMake(64, 1, 1))
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
"""


def _run_child(tmp_path: Path, name: str, script: str, extra_env: dict[str, str] | None = None) -> Path:
    ensure_built()
    rec = tmp_path / f"{name}.jsonl"
    env = recorder_env(rec, os.environ, snapshot=True)
    if extra_env:
        env.update(extra_env)
    proc = subprocess.run([sys.executable, "-c", script], env=env, capture_output=True, text=True, timeout=60)
    assert proc.returncode == 0, f"child failed:\nstdout={proc.stdout}\nstderr={proc.stderr}"
    return rec


@pytest.mark.gpu
def test_dedupe_distinguishes_compile_options(tmp_path: Path):
    rec = _run_child(tmp_path, "dedupe_opts", _COMPILE_OPTS_SCRIPT, extra_env={"MTLREC_DEDUPE_N": "1"})
    v = validate(str(rec))
    assert not v.problems, v.problems
    ds = load_jsonl(rec)
    assert len(ds) == 4
    assert not ds[0].extra.get("skipped") and any(b.data is not None for b in ds[0].buffers)
    assert ds[1].extra.get("skipped") == "dedupe" and all(b.data is None for b in ds[1].buffers)
    assert not ds[2].extra.get("skipped") and any(b.data is not None for b in ds[2].buffers)
    assert ds[3].extra.get("skipped") == "dedupe" and all(b.data is None for b in ds[3].buffers)
    assert launch_signature(ds[0]) != launch_signature(ds[2])
    recorded = {launch_signature(d) for d in ds if not d.extra.get("skipped")}
    assert all(launch_signature(d) in recorded for d in ds)


@pytest.mark.gpu
def test_dedupe_distinguishes_function_tables(tmp_path: Path):
    rec = _run_child(tmp_path, "dedupe_vft", _FUNC_TABLE_SCRIPT, extra_env={"MTLREC_DEDUPE_N": "1"})
    v = validate(str(rec))
    assert not v.problems, v.problems
    ds = load_jsonl(rec)
    assert len(ds) == 4
    assert not ds[0].extra.get("skipped") and any(b.data is not None for b in ds[0].buffers)
    assert ds[1].extra.get("skipped") == "dedupe"
    assert not ds[2].extra.get("skipped") and any(b.data is not None for b in ds[2].buffers)
    assert ds[3].extra.get("skipped") == "dedupe"
    assert launch_signature(ds[0]) != launch_signature(ds[2])
    recorded = {launch_signature(d) for d in ds if not d.extra.get("skipped")}
    assert all(launch_signature(d) in recorded for d in ds)


@pytest.mark.gpu
def test_concurrent_encoding_respects_budget_cap(tmp_path: Path):
    rec = _run_child(
        tmp_path,
        "conc_budget",
        _CONCURRENT_BUDGET_SCRIPT,
        extra_env={"MTLREC_MAX_BYTES": "200000", "MTLREC_DEDUPE_N": "0"},
    )
    v = validate(str(rec))
    assert not v.problems, v.problems
    ds = load_jsonl(rec)
    assert len(ds) == 6
    kept = [d for d in ds if not d.extra.get("skipped")]
    skipped = [d for d in ds if d.extra.get("skipped") == "budget"]
    assert len(kept) == 1, f"expected only 1 concurrent launch within 200 KB budget, got {len(kept)}"
    assert len(skipped) == 5
    total_bytes = rec.stat().st_size + (Path(f"{rec}.blobs").stat().st_size if Path(f"{rec}.blobs").exists() else 0)
    assert total_bytes < 450_000, f"concurrent encoding blew budget: {total_bytes} bytes"


@pytest.mark.gpu
def test_blob_write_failure_emits_explicit_meta_note(tmp_path: Path):
    rec = _run_child(tmp_path, "blob_fail", _BLOB_IO_FAIL_SCRIPT)
    meta_path = Path(f"{rec}.meta.jsonl")
    assert meta_path.exists()
    notes = [json.loads(line) for line in meta_path.read_text().splitlines() if line.strip()]
    blob_fails = [m for m in notes if m.get("phase") == "note" and m.get("what") == "write-failed"
                  and m.get("file") == "blobs"]
    assert blob_fails, f"expected write-failed note for blobs in meta, got: {notes}"
    assert blob_fails[0].get("bytes", 0) > 0
    assert blob_fails[0].get("error")

    wf = write_failures(rec)
    assert any("blobs file" in msg for msg in wf), wf
    g = gaps(rec, load_jsonl(rec))
    assert any("blobs file" in msg for msg in g), g
