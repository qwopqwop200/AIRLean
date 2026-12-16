"""Completion-handler and shared-event-listener host synchronization recording (A12).

Verifies that:
- MTLCommandBuffer.addCompletedHandler: records host_wait (via="completed_handler")
  before the program's handler runs, ordering later CPU/GPU work that synchronizes
  through the handler (e.g. a semaphore or event) without waitUntilCompleted().
- A buggy twin that commits conflicting work before waiting for the handler still
  reports a dispatch-race.
- Metal work encoded inside the completion handler itself is recorded (AS_PROGRAM)
  and ordered after the completed command buffer.
- MTLSharedEvent.notifyListener:atValue:block: records host_event (via="notify")
  before the callback runs, ordering later work synchronized through the listener.
"""
from __future__ import annotations

import json
import sys

import pytest

from airlean import hazard
from airlean.hazard import events_path
from airlean.record.recorder import record

pytestmark = pytest.mark.gpu

_PROG = r"""
import struct, sys, threading, time
import dispatch, Metal

mode = sys.argv[1]
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void write_k(device float* x [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    x[i] = 1.0f;
}
kernel void add_k(device float* x [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    x[i] = x[i] + 2.0f;
}
'''

dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
p1, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("write_k"), None)
assert p1 is not None, err
p2, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("add_k"), None)
assert p2 is not None, err

opts = Metal.MTLResourceStorageModeShared | Metal.MTLResourceHazardTrackingModeUntracked
x = dev.newBufferWithLength_options_(64 * 4, opts)
x.contents().as_buffer(64 * 4)[:] = bytes(64 * 4)

q1 = dev.newCommandQueue()
q2 = dev.newCommandQueue()
grid = Metal.MTLSizeMake(64, 1, 1)
tg = Metal.MTLSizeMake(32, 1, 1)

def encode_one(q, pso, wait_ev=None, sig_ev=None):
    cb = q.commandBuffer()
    if wait_ev is not None:
        cb.encodeWaitForEvent_value_(wait_ev, 1)
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(pso)
    enc.setBuffer_offset_atIndex_(x, 0, 0)
    enc.dispatchThreads_threadsPerThreadgroup_(grid, tg)
    enc.endEncoding()
    if sig_ev is not None:
        cb.encodeSignalEvent_value_(sig_ev, 1)
    return cb

if mode == "handler-sync":
    done1 = threading.Event()
    done2 = threading.Event()
    cb1 = encode_one(q1, p1)
    cb1.addCompletedHandler_(lambda _cb: done1.set())
    cb1.commit()
    assert done1.wait(10.0), "cb1 handler did not fire"
    cb2 = encode_one(q2, p2)
    cb2.addCompletedHandler_(lambda _cb: done2.set())
    cb2.commit()
    assert done2.wait(10.0), "cb2 handler did not fire"

elif mode == "handler-unsync-bug":
    gate = dev.newSharedEvent()
    done1 = threading.Event()
    done2 = threading.Event()
    cb1 = encode_one(q1, p1, wait_ev=gate)
    cb1.addCompletedHandler_(lambda _cb: done1.set())
    cb1.commit()
    # Commit conflicting cb2 BEFORE waiting for cb1's completion handler!
    cb2 = encode_one(q2, p2)
    cb2.addCompletedHandler_(lambda _cb: done2.set())
    cb2.commit()
    gate.setSignaledValue_(1)
    assert done1.wait(10.0) and done2.wait(10.0)

elif mode == "handler-nested-cb":
    done2 = threading.Event()
    cb1 = encode_one(q1, p1)
    def on_cb1(_cb):
        cb2 = encode_one(q2, p2)
        cb2.addCompletedHandler_(lambda _cb2: done2.set())
        cb2.commit()
    cb1.addCompletedHandler_(on_cb1)
    cb1.commit()
    assert done2.wait(10.0), "nested cb2 did not finish"

elif mode == "notify-sync":
    ev = dev.newSharedEvent()
    lis = Metal.MTLSharedEventListener.alloc().initWithDispatchQueue_(
        dispatch.dispatch_queue_create(b"airlean.test.notify", None)
    )
    done1 = threading.Event()
    done2 = threading.Event()
    ev.notifyListener_atValue_block_(lis, 1, lambda _e, _v: done1.set())
    cb1 = encode_one(q1, p1, sig_ev=ev)
    cb1.commit()
    assert done1.wait(10.0), "shared event listener did not fire"
    cb2 = encode_one(q2, p2)
    cb2.addCompletedHandler_(lambda _cb: done2.set())
    cb2.commit()
    assert done2.wait(10.0), "cb2 did not finish"

else:
    raise ValueError(mode)
# Let PyObjC's GCD completion-handler thread finish returning before Py_FinalizeEx.
time.sleep(0.05)
"""


def _read_events(rec_path):
    return [json.loads(line) for line in events_path(rec_path).read_text().splitlines() if line.strip()]


def test_completed_handler_sync_orders_cross_queue_work(tmp_path):
    rec = tmp_path / "handler_sync.jsonl"
    ds = record([sys.executable, "-c", _PROG, "handler-sync"], rec)
    assert len(ds) == 2
    evs = _read_events(rec)
    hw = [e for e in evs if e.get("ev") == "host_wait" and e.get("via") == "completed_handler"]
    assert len(hw) >= 2
    # host_wait for cb1 must precede cb2's commit
    commits = [i for i, e in enumerate(evs) if e.get("ev") == "commit"]
    hw1 = next(i for i, e in enumerate(evs) if e.get("ev") == "host_wait" and e.get("cb") == evs[commits[0]]["cb"])
    assert hw1 < commits[1]
    races = [f for f in hazard.check_recording(rec, sem=True, gpu=False) if f.kind == "dispatch-race"]
    assert races == []


def test_completed_handler_without_waiting_still_reports_race(tmp_path):
    rec = tmp_path / "handler_bug.jsonl"
    ds = record([sys.executable, "-c", _PROG, "handler-unsync-bug"], rec)
    assert len(ds) == 2
    races = [f for f in hazard.check_recording(rec, sem=True, gpu=False) if f.kind == "dispatch-race"]
    assert len(races) == 1


def test_nested_metal_work_inside_completed_handler_is_recorded_and_ordered(tmp_path):
    rec = tmp_path / "handler_nested.jsonl"
    ds = record([sys.executable, "-c", _PROG, "handler-nested-cb"], rec)
    assert len(ds) == 2
    races = [f for f in hazard.check_recording(rec, sem=True, gpu=False) if f.kind == "dispatch-race"]
    assert races == []


def test_shared_event_notify_listener_orders_cross_queue_work(tmp_path):
    rec = tmp_path / "notify_sync.jsonl"
    ds = record([sys.executable, "-c", _PROG, "notify-sync"], rec)
    assert len(ds) == 2
    evs = _read_events(rec)
    he = [e for e in evs if e.get("ev") == "host_event" and e.get("via") == "notify"]
    assert len(he) >= 1
    commits = [i for i, e in enumerate(evs) if e.get("ev") == "commit"]
    he_idx = next(i for i, e in enumerate(evs) if e.get("ev") == "host_event" and e.get("via") == "notify")
    assert he_idx < commits[1]
    races = [f for f in hazard.check_recording(rec, sem=True, gpu=False) if f.kind == "dispatch-race"]
    assert races == []
