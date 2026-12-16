"""Tests for directed shape synthesis (`airlean.fuzz.shapes`, L2)."""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

from airlean.air.compile import compile_metal
from airlean.dispatch import DEFINITE
from airlean.fuzz.shapes import (
    KernelConstants,
    ShapeProposal,
    extract_air_constants,
    extract_recording_constants,
    run_directed_campaign,
    synthesize_1d_sizes,
    synthesize_shapes,
)

METAL_TAIL_SRC = """
#include <metal_stdlib>
using namespace metal;

// Processes 64-element blocks; forgets bounds check when n % 64 != 0.
// Clean at n == 64; writes out of bounds when n == 65 (proposed by directed synthesis).
kernel void tiled64_bug(device float* out [[buffer(0)]],
                        constant uint& n [[buffer(1)]],
                        uint tid [[thread_position_in_grid]]) {
  uint block = tid / 64u;
  uint lane = tid & 63u;
  uint base = block * 64u;
  if (base < n) {
    out[base + lane] = float(tid);
  }
}

kernel void tiled64_ok(device float* out [[buffer(0)]],
                       constant uint& n [[buffer(1)]],
                       uint tid [[thread_position_in_grid]]) {
  uint block = tid / 64u;
  uint lane = tid & 63u;
  uint base = block * 64u;
  if (base + lane < n) {
    out[base + lane] = float(tid);
  }
}
"""

RUNNER_SCRIPT = """
import struct, sys
from pathlib import Path
import Metal

src_path, kernel_name, n_str = sys.argv[1], sys.argv[2], sys.argv[3]
n = int(n_str)
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(Path(src_path).read_text(), None, None)
assert lib is not None, err
fn = lib.newFunctionWithName_(kernel_name)
pipe, err = dev.newComputePipelineStateWithFunction_error_(fn, None)
assert pipe is not None, err
buf = dev.newBufferWithLength_options_(n * 4, Metal.MTLResourceStorageModeShared)
n_bytes = struct.pack("<I", n)
groups = (n + 63) // 64
q = dev.newCommandQueue()
cb = q.commandBuffer()
enc = cb.computeCommandEncoder()
enc.setComputePipelineState_(pipe)
enc.setBuffer_offset_atIndex_(buf, 0, 0)
enc.setBytes_length_atIndex_(n_bytes, 4, 1)
enc.dispatchThreadgroups_threadsPerThreadgroup_(Metal.MTLSizeMake(groups, 1, 1), Metal.MTLSizeMake(64, 1, 1))
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
"""


def test_extract_air_constants_synthetic_ir():
    ir = """
define void @my_kernel(ptr addrspace(1) %p, i32 %n) {
entry:
  %q = udiv i32 %n, 48
  %m = and i32 %n, 63
  %s = lshr i32 %n, 7
  %c = icmp ult i32 %n, 96
  %v = load <4 x float>, ptr addrspace(1) %p
  ret void
}
define void @other_kernel(i32 %x) {
entry:
  %c = icmp ult i32 %x, 999
  ret void
}
"""
    consts = extract_air_constants(ir, kernel="my_kernel")
    assert 48 in consts.divisors
    assert 63 in consts.masks
    assert 7 in consts.shifts
    assert 96 in consts.thresholds
    assert 999 not in consts.thresholds
    assert 4 in consts.vec_widths

    tiles = consts.tile_candidates()
    assert 48 in tiles and 64 in tiles and 128 in tiles and 96 in tiles and 32 in tiles

    sizes = [p.shape[0] for p in synthesize_1d_sizes(consts, limit=40)]
    assert 65 in sizes and 63 in sizes and 49 in sizes and 97 in sizes


def test_synthesize_shapes_nd_and_non_contiguous():
    consts = KernelConstants(divisors=(64,), masks=(31,), thresholds=(128,))
    props = synthesize_shapes(consts, ndim=2, max_elems=65536, limit=30, include_non_contiguous=True)
    assert props
    assert all(len(p.shape) == 2 for p in props)
    assert all(p.shape[0] * p.shape[1] <= 65536 for p in props)
    assert any(p.stride_mode == "transposed" for p in props)
    assert any(p.stride_mode == "row_padded" for p in props)

    props_3d = synthesize_shapes(consts, ndim=3, max_elems=65536, limit=12)
    assert all(len(p.shape) == 3 and p.shape[0] == 1 for p in props_3d)


@pytest.mark.toolchain
def test_extract_from_compiled_metal_air(tmp_path: Path):
    src = tmp_path / "tail64.metal"
    src.write_text(METAL_TAIL_SRC)
    ll = compile_metal(src)
    consts = extract_air_constants(ll.read_text(), kernel="tiled64_bug")
    tiles = consts.tile_candidates()
    assert 64 in tiles
    sizes = [p.shape[0] for p in synthesize_1d_sizes(consts, limit=20)]
    assert 65 in sizes


@pytest.mark.gpu
@pytest.mark.toolchain
@pytest.mark.lean
def test_directed_campaign_finds_tail_bug_and_clean_twin(tmp_path: Path):
    src = tmp_path / "tail64.metal"
    src.write_text(METAL_TAIL_SRC)
    runner = tmp_path / "run_tail.py"
    runner.write_text(RUNNER_SCRIPT)

    # First extract constants from an initial clean recording at n == 64.
    from airlean import analyze
    from airlean.record import record

    seed_rec = tmp_path / "seed_64.jsonl"
    seed_ds = record([sys.executable, str(runner), str(src), "tiled64_bug", "64"], seed_rec)
    assert len(seed_ds) == 1
    seed_rep = analyze.run_pipeline(seed_ds, seed_rec, analyze.Options())
    assert not [f for f in seed_rep.findings if f.tier == DEFINITE]

    rec_consts = extract_recording_constants(seed_rec)
    assert "tiled64_bug" in rec_consts
    proposals = synthesize_1d_sizes(rec_consts["tiled64_bug"], limit=8)
    # 65 (tile+1 for 64) must be among the top synthesized proposals.
    p65 = [p for p in proposals if p.shape == (65,)]
    assert p65, proposals

    bug_res = run_directed_campaign(
        lambda p: [sys.executable, str(runner), str(src), "tiled64_bug", str(p.shape[0])],
        [ShapeProposal((64,), "baseline"), p65[0]],
        tmp_path / "bug_campaign",
    )
    assert bug_res[0].dispatches == 1
    assert not [f for f in bug_res[0].findings if f.tier == DEFINITE]
    assert bug_res[1].dispatches == 1
    defs = [f for f in bug_res[1].findings if f.tier == DEFINITE]
    assert defs and defs[0].kind == "oob-write", bug_res[1].findings

    ok_res = run_directed_campaign(
        lambda p: [sys.executable, str(runner), str(src), "tiled64_ok", str(p.shape[0])],
        [ShapeProposal((64,), "baseline"), p65[0]],
        tmp_path / "ok_campaign",
    )
    assert all(not [f for f in r.findings if f.tier == DEFINITE] for r in ok_res)
