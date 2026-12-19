"""Tests for live MTLREC_GUARD=1 host-GPU race detection, Metal 4 EventSync, and ApiRules q_signal."""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.analyze import Options, run_pipeline
from airlean.dispatch import load_jsonl
from airlean.hazard import lean as hlean
from airlean.hazard.apicheck import table as api_table
from airlean.hazard.trace import Op, Trace, events_path
from airlean.record.recorder import ensure_built, recorder_env
from airlean.record.validate import validate

_E8_GUARD_SCRIPT = """
import struct, sys
import Metal

mode = sys.argv[1]
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void delay_gpu(device uint* scratch [[buffer(0)]], constant uint& iters [[buffer(1)]],
                      uint i [[thread_position_in_grid]]) {
    uint acc = i + 1u;
    for (uint k = 0; k < iters; k++) acc = acc * 1664525u + 1013904223u;
    scratch[i] = acc;
}
kernel void write_buf(device uint* out [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    if (i < 4u) out[i] = 0x12345678u + i;
}
kernel void read_buf(device const uint* src [[buffer(0)]], device uint* dst [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    if (i < 4u) dst[i] = src[i] + 1u;
}
'''

dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
p_d, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("delay_gpu"), None)
assert p_d is not None, err
p_w, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("write_buf"), None)
assert p_w is not None, err
p_r, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("read_buf"), None)
assert p_r is not None, err

q = dev.newCommandQueue()
scratch = dev.newBufferWithLength_options_(16384, Metal.MTLResourceStorageModeShared)
buf = dev.newBufferWithLength_options_(16384, Metal.MTLResourceStorageModeShared)
dst = dev.newBufferWithLength_options_(16384, Metal.MTLResourceStorageModeShared)
buf.contents().as_buffer(16384)[:] = b"\\x00" * 16384
dst.contents().as_buffer(16384)[:] = b"\\x00" * 16384

iters = struct.pack("<I", 4000)
g = Metal.MTLSizeMake(4, 1, 1)
tg = Metal.MTLSizeMake(4, 1, 1)

cb = q.commandBuffer()
enc = cb.computeCommandEncoder()
enc.setComputePipelineState_(p_d)
enc.setBuffer_offset_atIndex_(scratch, 0, 0)
enc.setBytes_length_atIndex_(iters, 4, 1)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(16384, 1, 1), Metal.MTLSizeMake(64, 1, 1))
if mode == "cpu_write_in_flight_buggy":
    enc.setComputePipelineState_(p_r)
    enc.setBuffer_offset_atIndex_(buf, 0, 0)
    enc.setBuffer_offset_atIndex_(dst, 0, 1)
else:
    enc.setComputePipelineState_(p_w)
    enc.setBuffer_offset_atIndex_(buf, 0, 0)
enc.dispatchThreads_threadsPerThreadgroup_(g, tg)
enc.endEncoding()
cb.commit()

if mode == "cpu_read_in_flight_buggy":
    _ = bytes(buf.contents().as_buffer(4))
    cb.waitUntilCompleted()
elif mode == "cpu_read_after_wait_fixed":
    cb.waitUntilCompleted()
    _ = bytes(buf.contents().as_buffer(4))
elif mode == "cpu_write_in_flight_buggy":
    buf.contents().as_buffer(4)[:] = struct.pack("<I", 0xDEADBEEF)
    cb.waitUntilCompleted()
elif mode == "cpu_read_disjoint_offset_clean":
    _ = bytes(buf.contents().as_buffer(16384)[1024:1028])
    cb.waitUntilCompleted()
else:
    raise SystemExit(f"unknown mode: {mode}")
"""


def _run_guard_mode(tmp_path: Path, mode: str):
    dylib = ensure_built()
    out = tmp_path / f"e8_{mode}.jsonl"
    env = recorder_env(out, os.environ.copy(), dylib=dylib, snapshot=True, guard=True)
    res = subprocess.run(
        [sys.executable, "-c", _E8_GUARD_SCRIPT, mode],
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert res.returncode == 0, (mode, res.stdout, res.stderr)
    v = validate(str(out))
    assert not v.problems and not v.gaps, (mode, v.problems, v.gaps)
    ds = load_jsonl(str(out))
    pipe = run_pipeline(ds, out, Options(gpu=False, sem=True, hazard=True, preview=True, workers=1))
    evs = [json.loads(line) for line in events_path(out).read_text().splitlines()]
    return [f for f in pipe.findings if f.kind == "host-race"], evs


@pytest.mark.gpu
@pytest.mark.parametrize(
    "mode, expected_tier",
    [
        ("cpu_read_in_flight_buggy", "definite"),
        ("cpu_read_after_wait_fixed", None),
        ("cpu_write_in_flight_buggy", "suspect"),
        ("cpu_read_disjoint_offset_clean", None),
    ],
)
def test_e8_live_guard_mode_host_races(tmp_path: Path, mode: str, expected_tier: str | None):
    """Verify MTLREC_GUARD=1 traps live in-flight CPU accesses with zero FPs on synced or disjoint-offset reads."""
    races, evs = _run_guard_mode(tmp_path, mode)
    traps = [e for e in evs if e.get("ev") == "host_access"]
    if mode == "cpu_read_after_wait_fixed":
        assert traps == [], traps
    else:
        assert traps, f"expected live host_access trap for {mode}"
    if mode == "cpu_write_in_flight_buggy":
        assert any(t.get("write") is True for t in traps), traps
    elif mode == "cpu_read_in_flight_buggy":
        assert any(t.get("write") is False and t.get("off", -1) < 4 for t in traps), traps
    if expected_tier is None:
        assert races == [], [(r.tier, r.message) for r in races]
    else:
        assert races, f"expected {expected_tier} host-race for {mode}"
        assert any(r.tier == expected_tier for r in races), [(r.tier, r.message) for r in races]


@pytest.mark.lean
def test_e8_metal4_q_signal_eventsync_caps_host_race():
    """A Metal 4 queue-level q_signal on the CB's queue activates EventSync, capping host-race to SUSPECT."""
    def _trace(with_q_signal: bool) -> Trace:
        t = Trace(pid=1, epoch=1)
        t.cbs[1] = dict(q=10, unretained=1, n=0, commit=3, enqueue=None, complete=10,
                        status=4, error="", host=None, encs=[1], mtl4=True)
        t.encs[1] = dict(cb=1, kind="compute", n=1, end=2, concurrent=True, barriers=[],
                         buf_barriers=[], res_barriers={}, updates=[], waits=[], mtl4=True)
        t.buffers[1] = dict(uid=1, buf="0x1000", hazard="untracked", len=64)
        t.ops.append(Op(n=2, pid=1, enc=1, cb=1, kind="dispatch", seq=0, bufs={1: "0x1000"}))
        if with_q_signal:
            t.q_signals.append((4, 10, 99, 1))
        return t

    # [trap_n, op_n, cb, status, write, dispatch, hit, exact_set, complete, fin_d, fin_s, in_d, in_v, host_sync, uid, off]
    row = [5, 2, 1, 2, False, True, 1, True, True, 42, 1, 0, 1, False, 1, 0]
    ans_no_sig = hlean._run(hlean._with_trace(_trace(False), {}, {"host": [row]}))
    ans_with_sig = hlean._run(hlean._with_trace(_trace(True), {}, {"host": [row]}))
    assert ans_no_sig["host"] == ["definite"], ans_no_sig
    assert ans_with_sig["host"] == ["suspect"], ans_with_sig
    assert ans_with_sig["host_why"] and "event" in ans_with_sig["host_why"][0], ans_with_sig


@pytest.mark.lean
def test_e8_apirules_q_signal_marks_cb_signalling():
    """Metal 4 q_signal after CB commit sets CB.sig in apicheck.table (avoiding false DEFINITE UAF)."""
    t = Trace(pid=1, epoch=1)
    t.cbs[1] = dict(q=10, unretained=1, n=0, commit=3, enqueue=None, complete=10,
                    status=4, error="", host=None, encs=[1], mtl4=True)
    t.encs[1] = dict(cb=1, kind="compute", n=1, end=2, concurrent=True, barriers=[],
                     buf_barriers=[], res_barriers={}, updates=[], waits=[], mtl4=True)
    t.buffers[1] = dict(uid=1, buf="0x1000", hazard="untracked", len=64)
    t.ops.append(Op(n=2, pid=1, enc=1, cb=1, kind="copy", bufs={1: "0x1000"}, writes={1: [(0, 64)]}))
    t.api.append((5, dict(ev="release", uid=1, how="free", pending=[[1, 2, 1]])))

    tbl_no_qsig = api_table(t, {})
    assert tbl_no_qsig["cbs"][0][7] is False

    t.q_signals.append((4, 10, 99, 1))
    tbl_with_qsig = api_table(t, {})
    assert tbl_with_qsig["cbs"][0][7] is True
