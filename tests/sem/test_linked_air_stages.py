"""Regression tests for closing link_visible symbol-collision / specialisation gaps
and passing linked AIR to auxiliary stages (Stage C, overflow, NaN, explain)."""
from __future__ import annotations

import struct
from pathlib import Path

import numpy as np
import pytest

from airlean.analyze import analyze_dispatches
from airlean.checks import nan, overflow
from airlean.dispatch import BufferBinding, BytesBinding, Dispatch
from airlean.engine.pipeline import linked_ll_for_dispatch
from airlean.report import explain
from airlean.symb import check as symb_check

K_WITH_OWN_RD = r"""
#include <metal_stdlib>
using namespace metal;
constant int BIAS [[function_constant(0)]];
constant bool USE_BIAS [[function_constant(1)]];
[[visible]] int rd(device const int* p, uint i) {
  return p[i + (USE_BIAS ? BIAS : 0)];
}
kernel void k(device const int* x [[buffer(0)]], device int* out [[buffer(1)]],
              uint g [[thread_position_in_grid]],
              visible_function_table<int(device const int*, uint)> tbl [[buffer(2)]]) {
  out[g] = tbl[0](x, g);
}
"""

OTHER_RD_BUG = r"""
#include <metal_stdlib>
using namespace metal;
[[visible]] int rd(device const int* p, uint i) { return p[i + 100000]; }
"""

OTHER_RD_OK = r"""
#include <metal_stdlib>
using namespace metal;
[[visible]] int rd(device const int* p, uint i) { return p[i]; }
"""

K_SIMPLE_LINKED = r"""
#include <metal_stdlib>
using namespace metal;
[[visible]] int rd(device const int* p, uint i);
kernel void k(device const int* x [[buffer(0)]], device int* out [[buffer(1)]],
              constant uint& off [[buffer(2)]], uint g [[thread_position_in_grid]]) {
  out[g] = rd(x, g + off);
}
"""


def _tbl_dispatch(entry: dict) -> Dispatch:
    x = np.arange(64, dtype=np.int32).tobytes()
    bufs = [
        BufferBinding(index=0, length=len(x), data=x, data_valid=True, buffer_id="100"),
        BufferBinding(index=1, length=256, data=bytes(256), data_valid=True, buffer_id="101"),
    ]
    return Dispatch(
        kernel="k", dispatch_kind="threads", grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1),
        buffers=bufs, source=K_WITH_OWN_RD,
        origin="rec:pid=1 linked-functions function-table",
        extra={
            "linked_functions": [entry],
            "function_tables": [{"index": 2, "size": 1, "entries": ["rd"]}],
        },
    )


@pytest.mark.toolchain
def test_link_visible_handles_same_name_specialised_and_other_library():
    # 1. Function defined in kernel's own library AND specialised with function constants (via table)
    d_bug = _tbl_dispatch({
        "name": "rd", "library_kind": "source", "source": K_WITH_OWN_RD, "compile_options": {},
        "function_constants": {"0": {"type": "int", "value": 100000}, "1": {"type": "bool", "value": True}},
    })
    a_bug = analyze_dispatches([d_bug], gpu=False, workers=1)
    assert any(f.kind == "oob-read" and f.details.get("lean_monitor") == "definite"
               for f in a_bug.findings), (a_bug.findings, a_bug.not_analysed)

    d_fix = _tbl_dispatch({
        "name": "rd", "library_kind": "source", "source": K_WITH_OWN_RD, "compile_options": {},
        "function_constants": {"0": {"type": "int", "value": 100000}, "1": {"type": "bool", "value": False}},
    })
    a_fix = analyze_dispatches([d_fix], gpu=False, workers=1)
    assert a_fix.findings == [] and a_fix.coverage.full == 1

    # 2. Function defined in kernel's own library AND linked from another library (symbol collision)
    d_other_bug = _tbl_dispatch({
        "name": "rd", "library_kind": "source", "source": OTHER_RD_BUG, "compile_options": {},
    })
    a_other_bug = analyze_dispatches([d_other_bug], gpu=False, workers=1)
    assert any(f.kind == "oob-read" and f.details.get("lean_monitor") == "definite"
               for f in a_other_bug.findings), (a_other_bug.findings, a_other_bug.not_analysed)

    d_other_fix = _tbl_dispatch({
        "name": "rd", "library_kind": "source", "source": OTHER_RD_OK, "compile_options": {},
    })
    a_other_fix = analyze_dispatches([d_other_fix], gpu=False, workers=1)
    assert a_other_fix.findings == [] and a_other_fix.coverage.full == 1


@pytest.mark.toolchain
def test_auxiliary_stages_receive_linked_air(tmp_path: Path, monkeypatch):
    x = np.arange(64, dtype=np.int32).tobytes()
    d = Dispatch(
        kernel="k", dispatch_kind="threads", grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1),
        buffers=[
            BufferBinding(index=0, length=len(x), data=x, data_valid=True, buffer_id="100"),
            BufferBinding(index=1, length=256, data=bytes(256), data_valid=True, buffer_id="101"),
        ],
        bytes_args=[BytesBinding(2, struct.pack("<I", 0))],
        source=K_SIMPLE_LINKED,
        origin="rec:pid=1 linked-functions",
        extra={"linked_functions": [{"name": "rd", "library_kind": "source", "source": OTHER_RD_OK, "compile_options": {}}]},
    )

    ll, how = linked_ll_for_dispatch(d)
    assert ll is not None and how == "linked"
    ll_text = Path(ll).read_text()
    assert "define " in ll_text and "@rd(" in ll_text

    # explain.load_air (used by nan.explain_nan / nan_births) gets the linked AIR
    assert explain.load_air(d) == ll

    # nan._types gets binding kinds from linked AIR
    kinds = nan._types(d, {})
    assert kinds is not None and 0 in kinds and 1 in kinds

    # symb.check.symbolic_stage passes linked AIR to check_all_threads
    seen_symb = []
    monkeypatch.setattr(symb_check, "check_all_threads", lambda p, disp, **kw: (seen_symb.append(Path(p)), symb_check.SymbResult([], "ok", {}))[1])
    symb_check.symbolic_stage([d])
    assert seen_symb == [ll]

    # overflow.analyze_recording passes linked AIR to analyze_kernel
    rec = tmp_path / "r.jsonl"
    rec.write_text(d.to_json() + "\n")
    seen_ovf = []
    monkeypatch.setattr(overflow, "analyze_kernel", lambda p, *a, **k: (seen_ovf.append(Path(p)), overflow.KernelResult(d.kernel, str(p)))[1])
    overflow.analyze_recording(rec)
    assert seen_ovf == [ll]
