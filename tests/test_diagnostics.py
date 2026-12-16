"""Tests for non-tiered operational diagnostics (`airlean.diagnostics`, B14/B10/B11)."""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

from airlean.diagnostics import (
    MTL_COMMAND_BUFFER_ERROR_TIMEOUT,
    diagnose_recording,
    gpu_timeout_diagnostics,
    kernel_selection_nondeterminism,
    resource_growth_diagnostics,
)
from airlean.dispatch import Dispatch


def _d(kernel: str, grid=(1, 1, 1), tptg=(32, 1, 1)) -> Dispatch:
    return Dispatch(kernel=kernel, dispatch_kind="threadgroups", grid=grid, threads_per_threadgroup=tptg)


def test_b14_kernel_selection_nondeterminism_clean_and_divergent():
    run_a = [_d("gemm_v1"), _d("softmax_v1"), _d("gemm_v1")]
    run_b_same = [_d("gemm_v1"), _d("softmax_v1"), _d("gemm_v1")]
    assert kernel_selection_nondeterminism(run_a, run_b_same) == []

    run_b_diff = [_d("gemm_v1"), _d("softmax_v2"), _d("gemm_v1")]
    diags = kernel_selection_nondeterminism(run_a, run_b_diff)
    assert len(diags) == 1
    d0 = diags[0].to_dict()
    assert d0["channel"] == "kernel-selection-nondeterminism"
    assert d0["tiered"] is False
    assert d0["details"]["first_sequence_diff"] == {"index": 1, "run_a": "softmax_v1", "run_b": "softmax_v2"}
    assert d0["details"]["only_in_a"] == ["softmax_v1"]
    assert d0["details"]["only_in_b"] == ["softmax_v2"]

    run_b_geom = [_d("gemm_v1", grid=(2, 1, 1)), _d("softmax_v1"), _d("gemm_v1")]
    diags_g = kernel_selection_nondeterminism(run_a, run_b_geom)
    assert len(diags_g) == 1
    assert diags_g[0].to_dict()["tiered"] is False
    assert diags_g[0].details["total_geometry_diffs"] == 1


def _write_events(rec_path: Path, events: list[dict]) -> None:
    rec_path.write_text("")
    evp = Path(str(rec_path) + ".events.jsonl")
    evp.write_text("\n".join(json.dumps(e) for e in events) + "\n")


def test_b10_gpu_timeout_diagnostics_clean_and_timeout(tmp_path: Path):
    clean = tmp_path / "clean.jsonl"
    _write_events(clean, [
        {"n": 1, "pid": 10, "ev": "cb", "cb": 1, "q": 1},
        {"n": 2, "pid": 10, "ev": "enc", "enc": 10, "cb": 1},
        {"n": 3, "pid": 10, "ev": "dispatch", "enc": 10, "cb": 1, "kernel": "fast_kernel"},
        {"n": 4, "pid": 10, "ev": "end", "enc": 10, "cb": 1},
        {"n": 5, "pid": 10, "ev": "commit", "cb": 1, "q": 1},
        {"n": 6, "pid": 10, "ev": "complete", "cb": 1, "status": 4, "code": 0},
    ])
    assert gpu_timeout_diagnostics(clean) == []

    hung = tmp_path / "timeout.jsonl"
    _write_events(hung, [
        {"n": 1, "pid": 10, "ev": "cb", "cb": 2, "q": 1},
        {"n": 2, "pid": 10, "ev": "enc", "enc": 20, "cb": 2},
        {"n": 3, "pid": 10, "ev": "dispatch", "enc": 20, "cb": 2, "kernel": "slow_reduce"},
        {"n": 4, "pid": 10, "ev": "end", "enc": 20, "cb": 2},
        {"n": 5, "pid": 10, "ev": "commit", "cb": 2, "q": 1},
        {
            "n": 6,
            "pid": 10,
            "ev": "complete",
            "cb": 2,
            "status": 5,
            "code": MTL_COMMAND_BUFFER_ERROR_TIMEOUT,
            "error": "Caused GPU Timeout Error",
        },
    ])
    diags = gpu_timeout_diagnostics(hung)
    assert len(diags) == 1
    d0 = diags[0].to_dict()
    assert d0["channel"] == "gpu-timeout"
    assert d0["tiered"] is False
    assert d0["details"]["code"] == MTL_COMMAND_BUFFER_ERROR_TIMEOUT
    assert d0["details"]["kernels"] == ["slow_reduce"]


def test_b11_resource_growth_diagnostics_steady_vs_growing(tmp_path: Path):
    # Steady state: allocate + release one buffer per dispatch (no leak)
    steady = tmp_path / "steady.jsonl"
    ev_steady = []
    n = 1
    for i in range(16):
        uid = 100 + i
        ev_steady.append({"n": n, "pid": 1, "ev": "buffer", "uid": uid, "len": 4096})
        n += 1
        ev_steady.append({"n": n, "pid": 1, "ev": "dispatch", "cb": 1, "enc": 1, "kernel": "step"})
        n += 1
        ev_steady.append({"n": n, "pid": 1, "ev": "release", "uid": uid})
        n += 1
    _write_events(steady, ev_steady)
    assert resource_growth_diagnostics(steady) == []

    # Unbounded growth: allocate a new buffer every dispatch and never release
    growing = tmp_path / "growing.jsonl"
    ev_grow = []
    n = 1
    for i in range(16):
        uid = 200 + i
        ev_grow.append({"n": n, "pid": 1, "ev": "buffer", "uid": uid, "len": 65536})
        n += 1
        ev_grow.append({"n": n, "pid": 1, "ev": "dispatch", "cb": 1, "enc": 1, "kernel": "step"})
        n += 1
    _write_events(growing, ev_grow)
    diags = resource_growth_diagnostics(growing)
    assert len(diags) == 1
    d0 = diags[0].to_dict()
    assert d0["channel"] == "resource-growth"
    assert d0["tiered"] is False
    assert d0["details"]["created_buffers"] == 16
    assert d0["details"]["released_buffers"] == 0
    assert d0["details"]["final_live_buffers"] == 16
    assert d0["details"]["count_growth_ratio"] >= 2.0


@pytest.mark.gpu
def test_diagnostics_clean_on_live_metal_recordings(tmp_path: Path):
    """Two identical clean Metal recordings with reused buffers emit zero diagnostics."""
    from airlean.record.recorder import record

    prog = r"""
import Metal
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void copy_k(device const float* a [[buffer(0)]], device float* b [[buffer(1)]],
                   uint i [[thread_position_in_grid]]) {
    b[i] = a[i];
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
p, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("copy_k"), None)
assert p is not None, err
q = dev.newCommandQueue()
a = dev.newBufferWithLength_options_(128, Metal.MTLResourceStorageModeShared)
b = dev.newBufferWithLength_options_(128, Metal.MTLResourceStorageModeShared)
for _ in range(10):
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(p)
    enc.setBuffer_offset_atIndex_(a, 0, 0)
    enc.setBuffer_offset_atIndex_(b, 0, 1)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(32, 1, 1), Metal.MTLSizeMake(32, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
"""
    rec_a = tmp_path / "run_a.jsonl"
    rec_b = tmp_path / "run_b.jsonl"
    assert len(record([sys.executable, "-c", prog], rec_a)) == 10
    assert len(record([sys.executable, "-c", prog], rec_b)) == 10
    assert diagnose_recording(rec_a, compare_to=rec_b) == []


@pytest.mark.gpu
def test_a7_live_short_lived_buffers_emit_buffer_free_no_false_growth(tmp_path: Path):
    """A7: live Metal recording allocating and freeing fresh buffers each iteration emits
    `buffer_free` events so `resource_growth_diagnostics` does not falsely flag steady-state churn."""
    from airlean import cli
    from airlean.record.recorder import record

    prog = """\
import gc, Metal
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void bump(device float* a [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    a[i] = float(i);
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, _ = dev.newLibraryWithSource_options_error_(SRC, None, None)
pso, _ = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("bump"), None)
q = dev.newCommandQueue()
for _ in range(16):
    b = dev.newBufferWithLength_options_(256, Metal.MTLResourceStorageModeShared)
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(pso)
    enc.setBuffer_offset_atIndex_(b, 0, 0)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(64, 1, 1), Metal.MTLSizeMake(64, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
    del enc, cb, b
    gc.collect()
"""
    rec = tmp_path / "churn.jsonl"
    record([sys.executable, "-c", prog], rec, events=True)
    evp = Path(str(rec) + ".events.jsonl")
    evs = [json.loads(line) for line in evp.read_text().splitlines() if line.strip()]
    frees = [e for e in evs if e.get("ev") == "buffer_free"]
    assert len(frees) >= 8, f"expected buffer_free events for cleanly freed buffers, got {len(frees)}"
    assert resource_growth_diagnostics(rec) == []
    assert cli.main(["diagnose", str(rec), "--json"]) == 0
    assert cli.main(["analyze", str(rec), "--no-gpu", "--diagnostics"]) == 0


def test_a7_cli_diagnose_json_and_text(tmp_path: Path, capsys):
    """A7: `airlean diagnose` CLI exits 0 (non-tiered) in both text and JSON modes."""
    from airlean import cli

    rec = tmp_path / "grow.jsonl"
    rec.write_text("")
    ev = Path(str(rec) + ".events.jsonl")
    rows = []
    n = 0
    for i in range(16):
        rows.append({"n": n, "pid": 1, "epoch": 0, "ev": "buffer", "uid": 100 + i, "len": 4096})
        n += 1
        rows.append({"n": n, "pid": 1, "epoch": 0, "ev": "dispatch", "cb": 1, "enc": 1, "seq": i})
        n += 1
    ev.write_text("\n".join(json.dumps(r) for r in rows) + "\n")

    assert cli.main(["diagnose", str(rec), "--json"]) == 0
    doc = json.loads(capsys.readouterr().out)
    assert doc["tiered"] is False
    assert any(d["channel"] == "resource-growth" for d in doc["diagnostics"]), doc

    assert cli.main(["diagnose", str(rec)]) == 0
    out = capsys.readouterr().out
    assert "[resource-growth]" in out

