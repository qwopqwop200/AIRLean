"""GPU tests for exact MTLResidencySet commit-state lifecycle, promote_residency, and MTLHeap.setPurgeableState."""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.analyze import Options, run_pipeline
from airlean.dispatch import load_jsonl
from airlean.record.recorder import ensure_built, recorder_env
from airlean.record.validate import validate

_RSET_SCRIPT = """
import struct, sys
import Metal

mode = sys.argv[1]
SRC = '''
#include <metal_stdlib>
using namespace metal;
struct Args { device const float* src; };
kernel void through(constant Args& a [[buffer(0)]], device float* out [[buffer(1)]],
                    uint i [[thread_position_in_grid]]) {
    out[i] = a.src[i] + 1.0f;
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
p, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("through"), None)
assert p is not None, err

N = 64
src = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
src.contents().as_buffer(N * 4)[:] = struct.pack(f"<{N}f", *range(N))
other = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
out = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
q = dev.newCommandQueue()

rs, err = dev.newResidencySetWithDescriptor_error_(Metal.MTLResidencySetDescriptor.new(), None)
assert rs is not None, err

if mode == "other_only":
    rs.addAllocation_(other)
    rs.commit()
    q.addResidencySet_(rs)
elif mode == "uncommitted":
    rs.addAllocation_(src)
    q.addResidencySet_(rs)
elif mode == "removed_committed":
    rs.addAllocation_(src)
    rs.commit()
    q.addResidencySet_(rs)
    rs.removeAllocation_(src)
    rs.commit()
elif mode == "removed_uncommitted":
    rs.addAllocation_(src)
    rs.commit()
    q.addResidencySet_(rs)
    rs.removeAllocation_(src)
elif mode == "remove_all_committed":
    rs.addAllocation_(src)
    rs.commit()
    q.addResidencySet_(rs)
    rs.removeAllAllocations()
    rs.commit()
elif mode == "request_residency":
    rs.addAllocation_(src)
    rs.commit()
    rs.requestResidency()
elif mode == "end_residency":
    rs.addAllocation_(src)
    rs.commit()
    rs.requestResidency()
    rs.endResidency()
elif mode == "cb_use_rset":
    rs.addAllocation_(src)
    rs.commit()
elif mode == "late_commit":
    rs.addAllocation_(src)
    q.addResidencySet_(rs)

cb = q.commandBuffer()
if mode == "cb_use_rset":
    cb.useResidencySet_(rs)
enc = cb.computeCommandEncoder()
enc.setComputePipelineState_(p)
enc.setBytes_length_atIndex_(struct.pack("<QQ", src.gpuAddress(), 0), 16, 0)
enc.setBuffer_offset_atIndex_(out, 0, 1)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(32, 1, 1))
enc.endEncoding()
if mode == "late_commit":
    rs.commit()
cb.commit()
cb.waitUntilCompleted()
if mode == "request_residency":
    rs.endResidency()
"""

_HEAP_PURGE_SCRIPT = """
import struct, sys
import Metal

mode = sys.argv[1]  # "buggy" or "fixed"
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void slow_sum(device uint* a [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    uint x = a[i];
    for (uint k = 0; k < 20000; k++) x = (x * 1664525u + 1013904223u);
    a[i] = x;
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
pso, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("slow_sum"), None)
assert pso is not None, err

hd = Metal.MTLHeapDescriptor.new()
hd.setSize_(65536)
hd.setStorageMode_(Metal.MTLStorageModeShared)
heap = dev.newHeapWithDescriptor_(hd)
assert heap is not None
buf = heap.newBufferWithLength_options_(4096, Metal.MTLResourceStorageModeShared)
assert buf is not None

q = dev.newCommandQueue()
cb = q.commandBuffer()
enc = cb.computeCommandEncoder()
enc.setComputePipelineState_(pso)
enc.setBuffer_offset_atIndex_(buf, 0, 0)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(1024, 1, 1), Metal.MTLSizeMake(64, 1, 1))
enc.endEncoding()
cb.commit()
if mode == "buggy":
    heap.setPurgeableState_(Metal.MTLPurgeableStateVolatile)
    cb.waitUntilCompleted()
else:
    cb.waitUntilCompleted()
    heap.setPurgeableState_(Metal.MTLPurgeableStateVolatile)
"""


def _run_rset(tmp_path: Path, mode: str):
    dylib = ensure_built()
    out = tmp_path / f"rset_{mode}.jsonl"
    env = recorder_env(out, os.environ.copy(), dylib=dylib, snapshot=True)
    env["MTLREC_CENSUS"] = "1"
    res = subprocess.run(
        [sys.executable, "-c", _RSET_SCRIPT, mode],
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert res.returncode == 0, (mode, res.stdout, res.stderr)
    v = validate(str(out))
    assert not v.problems and not v.gaps, (mode, v.problems, v.gaps)
    ds = load_jsonl(str(out))
    return run_pipeline(ds, out, Options(gpu=False, sem=True, hazard=False, preview=True, workers=1))


@pytest.mark.gpu
@pytest.mark.parametrize(
    "mode, expected_tier",
    [
        ("other_only", "definite"),
        ("uncommitted", "definite"),
        ("removed_committed", "definite"),
        ("removed_uncommitted", None),
        ("remove_all_committed", "definite"),
        ("request_residency", None),
        ("end_residency", "definite"),
        ("cb_use_rset", None),
        ("late_commit", "suspect"),
    ],
)
def test_residency_set_exact_lifecycle(tmp_path: Path, mode: str, expected_tier: str | None):
    """Verify exact MTLResidencySet commit-state tracking and promote_residency promotion."""
    res = _run_rset(tmp_path, mode)
    fs = [(f.kind, f.tier) for f in res.findings if f.kind == "non-resident"]
    if expected_tier is None:
        assert fs == [], (mode, [f.message for f in res.findings])
    else:
        assert fs == [("non-resident", expected_tier)], (mode, [f.message for f in res.findings])


@pytest.mark.gpu
def test_heap_set_purgeable_state_lifecycle(tmp_path: Path):
    """MTLHeap.setPurgeableState:Volatile emits release for live heap buffers before completion, clean after."""
    dylib = ensure_built()
    for mode in ("buggy", "fixed"):
        out = tmp_path / f"heap_{mode}.jsonl"
        env = recorder_env(out, os.environ.copy(), dylib=dylib, snapshot=True)
        res = subprocess.run(
            [sys.executable, "-c", _HEAP_PURGE_SCRIPT, mode],
            env=env,
            capture_output=True,
            text=True,
            timeout=30,
        )
        assert res.returncode == 0, (mode, res.stdout, res.stderr)
        v = validate(str(out))
        assert not v.problems and not v.gaps, (mode, v.problems, v.gaps)
        evs = [json.loads(l) for l in Path(f"{out}.events.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
        rels = [e for e in evs if e.get("ev") == "release" and e.get("how") == "volatile"]
        if mode == "buggy":
            assert len(rels) >= 1, f"expected volatile release from MTLHeap.setPurgeableState:, got {evs}"
        else:
            assert rels == [], f"expected no volatile release after waitUntilCompleted, got {rels}"
