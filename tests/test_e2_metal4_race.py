"""End-to-end M4 Pro Metal 4 ordering race tests (E2): buggy/fixed Metal 4 compute race pairs
and vis=0 barrier SUSPECT cap through recording + Lean hazardcheck + verdictcheck."""
from __future__ import annotations

import json
import sys

import pytest

from airlean import analyze, cli
from airlean.dispatch import DEFINITE, SUSPECT
from airlean.record import record

pytestmark = pytest.mark.gpu

_M4_RACE_SCRIPT = r'''
import sys, Metal

mode = sys.argv[1]
dev = Metal.MTLCreateSystemDefaultDevice()
if not hasattr(dev, "newMTL4CommandQueue"):
    print("NO_MTL4")
    sys.exit(0)

src = """
#include <metal_stdlib>
using namespace metal;
kernel void write_a(device uint* x [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    x[i] = 100u + i;
}
kernel void write_b(device uint* x [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    x[i] = 200u + i;
}
"""
lib, err = dev.newLibraryWithSource_options_error_(src, None, None)
assert err is None, err
p_a, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("write_a"), None)
assert err is None, err
p_b, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("write_b"), None)
assert err is None, err

q = dev.newMTL4CommandQueue()
alloc = dev.newCommandAllocator()
ev = dev.newSharedEvent()
atd = Metal.MTL4ArgumentTableDescriptor.alloc().init()
atd.setMaxBufferBindCount_(2)
at, err = dev.newArgumentTableWithDescriptor_error_(atd, None)
assert err is None, err

N = 32
buf = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
buf.contents().as_buffer(N * 4)[:] = b"\x00" * (N * 4)
at.setAddress_atIndex_(buf.gpuAddress(), 0)

rsd = Metal.MTLResidencySetDescriptor.alloc().init()
rsd.setInitialCapacity_(4)
rs, err = dev.newResidencySetWithDescriptor_error_(rsd, None)
assert err is None, err
rs.addAllocation_(buf)
rs.commit()
q.addResidencySet_(rs)

G = Metal.MTLSizeMake(N, 1, 1)
T = Metal.MTLSizeMake(N, 1, 1)
STAGE_DISP = 1 << 27

cb = dev.newCommandBuffer()
cb.beginCommandBufferWithAllocator_(alloc)

if mode in ("intra_bug", "intra_fix", "intra_vis0"):
    enc = cb.computeCommandEncoder()
    enc.setArgumentTable_(at)
    enc.setComputePipelineState_(p_a)
    enc.dispatchThreads_threadsPerThreadgroup_(G, T)
    if mode == "intra_fix":
        enc.barrierAfterEncoderStages_beforeEncoderStages_visibilityOptions_(STAGE_DISP, STAGE_DISP, 1)
    elif mode == "intra_vis0":
        enc.barrierAfterEncoderStages_beforeEncoderStages_visibilityOptions_(STAGE_DISP, STAGE_DISP, 0)
    enc.setComputePipelineState_(p_b)
    enc.dispatchThreads_threadsPerThreadgroup_(G, T)
    enc.endEncoding()
elif mode in ("enc2_bug", "enc2_fix", "enc2_vis0"):
    enc1 = cb.computeCommandEncoder()
    enc1.setArgumentTable_(at)
    enc1.setComputePipelineState_(p_a)
    enc1.dispatchThreads_threadsPerThreadgroup_(G, T)
    enc1.endEncoding()
    enc2 = cb.computeCommandEncoder()
    enc2.setArgumentTable_(at)
    if mode == "enc2_fix":
        enc2.barrierAfterQueueStages_beforeStages_visibilityOptions_(STAGE_DISP, STAGE_DISP, 1)
    elif mode == "enc2_vis0":
        enc2.barrierAfterQueueStages_beforeStages_visibilityOptions_(STAGE_DISP, STAGE_DISP, 0)
    enc2.setComputePipelineState_(p_b)
    enc2.dispatchThreads_threadsPerThreadgroup_(G, T)
    enc2.endEncoding()
else:
    raise ValueError(mode)

cb.endCommandBuffer()
q.commit_count_([cb], 1)
q.signalEvent_value_(ev, 1)
ev.waitUntilSignaledValue_timeoutMS_(1, 5000)
'''


def _run_mode(tmp_path, mode: str) -> list:
    rec = tmp_path / f"{mode}.jsonl"
    ds = record([sys.executable, "-c", _M4_RACE_SCRIPT, mode], rec)
    res = analyze.run_pipeline(ds, rec, analyze.Options(gpu=False, sem=True, hazard=True, preview=True))
    return [f for f in res.findings if f.kind == "dispatch-race"]


@pytest.mark.parametrize("mode,rel,want_tier", [
    ("intra_bug", "concurrent-encoder", DEFINITE),
    ("intra_fix", None, None),
    ("intra_vis0", "concurrent-encoder-partial-barrier", SUSPECT),
    ("enc2_bug", "cross-encoder-mtl4", DEFINITE),
    ("enc2_fix", None, None),
    ("enc2_vis0", "cross-encoder-mtl4", SUSPECT),
])
def test_metal4_race_buggy_fixed_and_vis0(tmp_path, mode, rel, want_tier):
    """Real Metal 4 compute launches on M4 Pro: unguarded intra-encoder and cross-encoder WAW
    races lift to DEFINITE (verified by verdictcheck), vis=1 barriers produce 0 findings, and
    vis=0 barriers stay capped at SUSPECT."""
    import Metal
    if not hasattr(Metal.MTLCreateSystemDefaultDevice(), "newMTL4CommandQueue"):
        pytest.skip("Metal 4 not available on this host")
    races = _run_mode(tmp_path, mode)
    if want_tier is None:
        assert races == [], f"{mode}: unexpected findings {races}"
    else:
        assert len(races) == 1, f"{mode}: expected 1 dispatch-race, got {races}"
        r = races[0]
        assert r.tier == want_tier, f"{mode}: expected {want_tier}, got {r.tier} ({r.message})"
        assert r.details["relation"] == rel


def test_metal4_cross_encoder_definite_passes_cli_json(tmp_path):
    """CLI analyze JSON output seals and reports DEFINITE Metal 4 cross-encoder-mtl4 race."""
    import Metal
    if not hasattr(Metal.MTLCreateSystemDefaultDevice(), "newMTL4CommandQueue"):
        pytest.skip("Metal 4 not available on this host")
    rec = tmp_path / "enc2_cli.jsonl"
    out_json = tmp_path / "enc2_cli.json"
    record([sys.executable, "-c", _M4_RACE_SCRIPT, "enc2_bug"], rec)
    rc = cli.main(["analyze", str(rec), "--no-gpu", "--preview", "--json", str(out_json)])
    assert rc == cli.FINDINGS
    data = json.loads(out_json.read_text())
    races = [f for f in data["findings"] if f["kind"] == "dispatch-race"]
    assert len(races) == 1
    assert races[0]["tier"] == "definite"
    assert races[0]["details"]["relation"] == "cross-encoder-mtl4"
