"""Tests for opt-in GPU error attribution via EncoderExecutionStatus (#49 / G2)."""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

from airlean.dispatch import SUSPECT, Dispatch
from airlean.hazard.gpu_error import check_gpu_errors
from airlean.hazard.trace import load_traces
from airlean.record import recorder


def test_gpu_error_attributes_faulted_dispatch_by_signpost_and_encoder_label(tmp_path: Path):
    ev_path = tmp_path / "rec.jsonl.events.jsonl"
    ev_path.write_text("\n".join(json.dumps(x) for x in [
        {"ev": "cb", "n": 0, "pid": 1, "epoch": 1, "cb": 10, "q": 1},
        {"ev": "dispatch", "n": 1, "pid": 1, "epoch": 1, "seq": 0, "cb": 10, "enc": 1, "bufs": []},
        {"ev": "dispatch", "n": 2, "pid": 1, "epoch": 1, "seq": 1, "cb": 10, "enc": 2, "bufs": []},
        {
            "ev": "complete", "n": 3, "pid": 1, "epoch": 1, "cb": 10, "status": 5,
            "domain": "MTLCommandBufferErrorDomain", "code": 3, "error": "GPU page fault",
            "encoder_info": [
                {"label": "airlean:enc:1", "state": 1, "signposts": ["airlean:seq:0"]},
                {"label": "airlean:enc:2", "state": 2, "signposts": ["airlean:seq:1"]},
            ],
        },
    ]) + "\n")

    traces = load_traces(str(ev_path))
    t = traces[(1, 1)]
    d0 = Dispatch(kernel="k_ok", pid=1, epoch=1, seq=0, command_buffer=10, origin="rec:pid=1 seq=0 k_ok")
    d1 = Dispatch(kernel="k_fault", pid=1, epoch=1, seq=1, command_buffer=10, origin="rec:pid=1 seq=1 k_fault")
    dmap = {(1, 1, 0): d0, (1, 1, 1): d1}

    fs = check_gpu_errors(t, dmap)
    assert len(fs) == 1
    f = fs[0]
    assert f.kind == "gpu-error"
    assert f.tier == SUSPECT  # evidence only: never promotes tier on its own
    assert f.dispatch_origin == "rec:pid=1 seq=1 k_fault"
    assert "seq 1 (k_fault, faulted)" in f.message
    assert f.details["attributed_dispatches"] == [{
        "seq": 1,
        "kernel": "k_fault",
        "encoder": 2,
        "state": "faulted",
        "label": "airlean:enc:2",
    }]

    # Fallback attribution via encoder label when signposts are absent
    t.cbs[10]["encoder_info"] = [{"label": "airlean:enc:2", "state": 2}]
    fs2 = check_gpu_errors(t, dmap)
    assert len(fs2) == 1
    assert fs2[0].details["attributed_dispatches"][0]["seq"] == 1
    assert fs2[0].details["attributed_dispatches"][0]["kernel"] == "k_fault"
    assert fs2[0].tier == SUSPECT


@pytest.mark.gpu
def test_live_opt_in_gpu_error_status_enables_encoder_options_and_labels(tmp_path: Path):
    rec = tmp_path / "status_optin.jsonl"
    code = """
import Metal
dev = Metal.MTLCreateSystemDefaultDevice()
src = '''
#include <metal_stdlib>
using namespace metal;
kernel void k_ok(device uint* a [[buffer(0)]], uint i [[thread_position_in_grid]]) { a[i] = i; }
'''
lib, err = dev.newLibraryWithSource_options_error_(src, None, None)
assert lib is not None, err
p_ok, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("k_ok"), None)
buf = dev.newBufferWithLength_options_(64, 0)
q = dev.newCommandQueue()
cb = q.commandBuffer()
assert cb.errorOptions() & Metal.MTLCommandBufferErrorOptionEncoderExecutionStatus, cb.errorOptions()
e1 = cb.computeCommandEncoder()
assert (e1.label() or "").startswith("airlean:enc:"), e1.label()
e1.setComputePipelineState_(p_ok)
e1.setBuffer_offset_atIndex_(buf, 0, 0)
e1.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(4, 1, 1), Metal.MTLSizeMake(4, 1, 1))
e1.endEncoding()
cb.commit()
cb.waitUntilCompleted()
assert cb.status() == Metal.MTLCommandBufferStatusCompleted
"""
    ds = recorder.record([sys.executable, "-c", code], str(rec), gpu_error_status=True)
    assert len(ds) == 1 and ds[0].kernel == "k_ok"
