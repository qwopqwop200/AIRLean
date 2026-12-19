"""airlean.analyze: SUSPECT auto-triage and the exact-input preference of stage B."""
from __future__ import annotations

import numpy as np
import pytest

from airlean.analyze import analyze_dispatches
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch

pytestmark = pytest.mark.toolchain

SRC = r"""
#include <metal_stdlib>
using namespace metal;
kernel void same_value(device int* out [[buffer(0)]], uint g [[thread_position_in_grid]]) {
  out[0] = 1;                               // every threadgroup writes the same value
  out[1 + g] = int(g);
}
kernel void gather(device const int* idx [[buffer(0)]], device const int* x [[buffer(1)]],
                   device int* out [[buffer(2)]], uint g [[thread_position_in_grid]]) {
  out[g] = x[idx[g]];
}
"""


def buf(i, arr, valid=True):
    d = np.ascontiguousarray(arr).tobytes()
    return BufferBinding(index=i, length=len(d), data=d if valid else None, data_valid=valid,
                         buffer_id=str(100 + i))


def disp(kernel, n, tpt, bufs, seq=0):
    return Dispatch(kernel=kernel, dispatch_kind="threads", grid=(n, 1, 1),
                    threads_per_threadgroup=(tpt, 1, 1), buffers=bufs, source=SRC, seq=seq)


def test_benign_race_is_dismissed_by_default():
    d = disp("same_value", 64, 32, [buf(0, np.zeros(65, np.int32))])
    a = analyze_dispatches([d], gpu=False, sem=True, workers=1)
    assert not any(f.kind == "race" for f in a.findings), a.findings
    assert a.dismissed and "benign" in a.dismissed[0].details["triage"]
    assert a.stats["triage:dismissed-benign"] == 1
    # --triage does not double-count already dismissed benign races
    a2 = analyze_dispatches([d], gpu=False, sem=True, workers=1, triage=True)
    assert not any(f.kind == "race" for f in a2.findings), a2.findings
    assert a2.stats["triage:dismissed-benign"] == 1


def test_launch_with_exact_inputs_is_preferred():
    # two launches with the same signature: the first one's index buffer was not snapshotted
    # (unknown -> SUSPECT at best), the second one's was, and it indexes out of bounds
    idx = np.array([0, 1, 2, 1000], np.int32)
    x = np.arange(8, dtype=np.int32)
    d1 = disp("gather", 4, 4, [buf(0, idx, valid=False), buf(1, x), buf(2, np.zeros(4, np.int32))], 0)
    d2 = disp("gather", 4, 4, [buf(0, idx), buf(1, x), buf(2, np.zeros(4, np.int32))], 1)
    a = analyze_dispatches([d1, d2], gpu=False, sem=True, workers=1)
    assert [f.tier for f in a.findings if f.kind == "oob-read"] == [DEFINITE], a.findings
