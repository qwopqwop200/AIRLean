"""Tests for visible_function_table dynamic dispatch and runtime [[visible]] function pointers.

Covers:
  * Runtime `select` and `phi` of linked `[[visible]]` function pointers (exact -> DEFINITE + VERIFIED;
    tainted/approximate selector -> SUSPECT; unlinked pointer -> conservative stop; null pointer -> null-access).
  * Dynamic table indexing (`visible_function_table[idx](...)`) into buggy vs clean visible functions.
  * Concrete out-of-bounds and unset/null table slots -> DEFINITE `oob-read` (`null-access`), verified by airlean-check.
  * Tainted / approximate table index and `table-changed` invalidation -> conservative SUSPECT / blocked (zero FP).
  * `not_interpreted` (airlean.dispatch) and `not_replayable` (airlean.gpu.check) gating for complete `function_tables`.
"""
from __future__ import annotations

import json
import struct
from pathlib import Path

import numpy as np
import pytest

from airlean.analyze import analyze_dispatches
from airlean.dispatch import (
    DEFINITE,
    SUSPECT,
    BufferBinding,
    BytesBinding,
    Dispatch,
    has_complete_function_tables,
    not_interpreted,
)
from airlean.gpu import check as gpucheck
from airlean.record.reader import read_dispatches

SRC = r"""#include <metal_stdlib>
using namespace metal;

[[visible]] int at(device const int* p, uint i) { return p[i]; }
[[visible]] int far(device const int* p, uint i) { return p[i + 100000]; }

kernel void ptr_select(device const int* x [[buffer(0)]],
                       device int* out [[buffer(1)]],
                       device const uint* sel [[buffer(2)]],
                       uint g [[thread_position_in_grid]]) {
    int (*f)(device const int*, uint) = (sel[0] != 0) ? far : at;
    out[g] = f(x, g);
}

kernel void ptr_select_tid(device const int* x [[buffer(0)]],
                           device int* out [[buffer(1)]],
                           constant uint& mode [[buffer(2)]],
                           uint g [[thread_position_in_grid]]) {
    int (*f)(device const int*, uint) = ((g & 1) && mode != 0) ? far : at;
    out[g] = f(x, g);
}

kernel void ptr_select_approx(device const int* x [[buffer(0)]],
                              device int* out [[buffer(1)]],
                              device const float* xf [[buffer(2)]],
                              uint g [[thread_position_in_grid]]) {
    int (*f)(device const int*, uint) = (fast::tan(xf[g]) > 1.0f) ? far : at;
    out[g] = f(x, g);
}

kernel void ptr_phi(device const int* x [[buffer(0)]],
                    device int* out [[buffer(1)]],
                    device const uint* sel [[buffer(2)]],
                    uint g [[thread_position_in_grid]]) {
    int (*f)(device const int*, uint) = at;
    if (sel[0] != 0) {
        out[g] = 42;
        if (g >= 16) f = far;
    }
    out[g] = f(x, g);
}

kernel void ptr_null_select(device const int* x [[buffer(0)]],
                            device int* out [[buffer(1)]],
                            device const uint* sel [[buffer(2)]],
                            uint g [[thread_position_in_grid]]) {
    int (*f)(device const int*, uint) = (sel[0] != 0) ? nullptr : at;
    out[g] = f(x, g);
}

kernel void tbl_dyn(device const int* x [[buffer(0)]],
                    device int* out [[buffer(1)]],
                    device const uint* idxs [[buffer(2)]],
                    visible_function_table<int(device const int*, uint)> t [[buffer(3)]],
                    uint g [[thread_position_in_grid]]) {
    out[g] = t[idxs[g]](x, g);
}

kernel void tbl_dyn_approx(device const int* x [[buffer(0)]],
                           device int* out [[buffer(1)]],
                           device const float* xf [[buffer(2)]],
                           visible_function_table<int(device const int*, uint)> t [[buffer(3)]],
                           uint g [[thread_position_in_grid]]) {
    uint idx = (fast::tan(xf[g]) > 1.0f) ? 1u : 0u;
    out[g] = t[idx](x, g);
}
"""


def _linked(names=("at", "far"), src=SRC):
    return [{"name": n, "library_kind": "source", "source": src, "compile_options": {}} for n in names]


def _ptr_dispatch(kernel: str, buf2: bytes, *, buf2_valid: bool = True, linked=("at", "far"),
                  bytes2: bytes | None = None) -> Dispatch:
    x = np.arange(64, dtype=np.int32).tobytes()
    bufs = [
        BufferBinding(index=0, length=len(x), data=x, data_valid=True, buffer_id="100"),
        BufferBinding(index=1, length=256, data=bytes(256), data_valid=True, buffer_id="101"),
    ]
    bytes_args = []
    if bytes2 is not None:
        bytes_args.append(BytesBinding(index=2, data=bytes2))
    else:
        bufs.append(BufferBinding(index=2, length=len(buf2), data=buf2, data_valid=buf2_valid, buffer_id="102"))
    extra = {"linked_functions": _linked(linked)} if linked else {}
    return Dispatch(
        kernel=kernel, dispatch_kind="threads", grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1),
        buffers=bufs, bytes_args=bytes_args, source=SRC,
        origin="rec:pid=1 linked-functions", extra=extra,
    )


def _tbl_dispatch(kernel: str, buf2: bytes, entries: list, *, buf2_valid: bool = True,
                  origin: str = "rec:pid=1 linked-functions function-table",
                  linked=("at", "far"), extra_extra: dict | None = None,
                  size: int | None = None) -> Dispatch:
    x = np.arange(64, dtype=np.int32).tobytes()
    bufs = [
        BufferBinding(index=0, length=len(x), data=x, data_valid=True, buffer_id="100"),
        BufferBinding(index=1, length=256, data=bytes(256), data_valid=True, buffer_id="101"),
        BufferBinding(index=2, length=len(buf2), data=buf2, data_valid=buf2_valid, buffer_id="102"),
    ]
    extra: dict = {
        "linked_functions": _linked(linked),
        "function_tables": [{"index": 3, "size": len(entries) if size is None else size, "entries": entries}],
    }
    if extra_extra:
        extra.update(extra_extra)
    return Dispatch(
        kernel=kernel, dispatch_kind="threads", grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1),
        buffers=bufs, source=SRC, origin=origin, extra=extra,
    )


@pytest.mark.toolchain
def test_runtime_select_visible_fn_ptr_buggy_vs_fixed():
    # Buggy: concrete selector chooses `far` -> DEFINITE oob-read verified by airlean-check
    d_bug = _ptr_dispatch("ptr_select", struct.pack("<I", 1))
    a_bug = analyze_dispatches([d_bug], gpu=False, workers=1)
    assert a_bug.not_analysed == [] and a_bug.coverage.full == 1
    assert len(a_bug.findings) == 1
    f = a_bug.findings[0]
    assert f.kind == "oob-read" and f.tier == DEFINITE
    assert str(f.details.get("lean", "")).startswith("verified"), f.details

    # Fixed: concrete selector chooses `at` -> clean
    d_fix = _ptr_dispatch("ptr_select", struct.pack("<I", 0))
    a_fix = analyze_dispatches([d_fix], gpu=False, workers=1)
    assert a_fix.findings == [] and a_fix.not_analysed == [] and a_fix.coverage.full == 1

    # Thread-varying select (`(g & 1) && mode != 0`)
    d_tid_bug = _ptr_dispatch("ptr_select_tid", b"", bytes2=struct.pack("<I", 1))
    a_tid_bug = analyze_dispatches([d_tid_bug], gpu=False, workers=1)
    assert any(x.kind == "oob-read" and x.tier == DEFINITE and str(x.details.get("lean", "")).startswith("verified")
               for x in a_tid_bug.findings), (a_tid_bug.findings, a_tid_bug.not_analysed)

    d_tid_fix = _ptr_dispatch("ptr_select_tid", b"", bytes2=struct.pack("<I", 0))
    a_tid_fix = analyze_dispatches([d_tid_fix], gpu=False, workers=1)
    assert a_tid_fix.findings == [] and a_tid_fix.not_analysed == [] and a_tid_fix.coverage.full == 1


@pytest.mark.toolchain
def test_runtime_phi_visible_fn_ptr_buggy_vs_fixed():
    d_bug = _ptr_dispatch("ptr_phi", struct.pack("<I", 1))
    a_bug = analyze_dispatches([d_bug], gpu=False, workers=1)
    assert a_bug.not_analysed == [] and a_bug.coverage.full == 1
    assert any(f.kind == "oob-read" and f.tier == DEFINITE and str(f.details.get("lean", "")).startswith("verified")
               for f in a_bug.findings), (a_bug.findings, a_bug.not_analysed)

    d_fix = _ptr_dispatch("ptr_phi", struct.pack("<I", 0))
    a_fix = analyze_dispatches([d_fix], gpu=False, workers=1)
    assert a_fix.findings == [] and a_fix.not_analysed == [] and a_fix.coverage.full == 1


@pytest.mark.toolchain
def test_runtime_select_tainted_selector_downgrades_to_suspect():
    # Generated/inexact selector buffer -> MUST NOT emit DEFINITE (downgraded to SUSPECT)
    d_gen = _ptr_dispatch("ptr_select", struct.pack("<I", 1), buf2_valid=False)
    a_gen = analyze_dispatches([d_gen], gpu=False, workers=1)
    assert not any(f.tier == DEFINITE for f in a_gen.findings), a_gen.findings
    assert any(f.kind == "oob-read" and f.tier == SUSPECT for f in a_gen.findings), a_gen.findings

    # Approximate fp32 fast::tan(x) > 1.0f selector -> MUST NOT emit DEFINITE (downgraded to SUSPECT)
    xf = np.full(64, 1.0, dtype=np.float32).tobytes()
    d_apx = _ptr_dispatch("ptr_select_approx", xf, buf2_valid=True)
    a_apx = analyze_dispatches([d_apx], gpu=False, workers=1)
    assert not any(f.tier == DEFINITE for f in a_apx.findings), a_apx.findings
    assert any(f.kind == "oob-read" and f.tier == SUSPECT for f in a_apx.findings), a_apx.findings


@pytest.mark.toolchain
def test_dynamic_table_index_buggy_vs_fixed():
    idxs_bug = np.zeros(64, dtype=np.uint32)
    idxs_bug[7] = 1
    d_bug = _tbl_dispatch("tbl_dyn", idxs_bug.tobytes(), ["at", "far"])
    a_bug = analyze_dispatches([d_bug], gpu=False, workers=1)
    assert a_bug.not_analysed == [] and a_bug.coverage.full == 1
    assert any(f.kind == "oob-read" and f.tier == DEFINITE and str(f.details.get("lean", "")).startswith("verified")
               for f in a_bug.findings), (a_bug.findings, a_bug.not_analysed)

    idxs_fix = np.zeros(64, dtype=np.uint32)
    d_fix = _tbl_dispatch("tbl_dyn", idxs_fix.tobytes(), ["at", "far"])
    a_fix = analyze_dispatches([d_fix], gpu=False, workers=1)
    assert a_fix.findings == [] and a_fix.not_analysed == [] and a_fix.coverage.full == 1


@pytest.mark.toolchain
def test_table_oob_and_unset_slot_detected_and_verified():
    # Out-of-bounds index (idx=5 >= size=1)
    idxs_oob = np.zeros(64, dtype=np.uint32)
    idxs_oob[3] = 5
    d_oob = _tbl_dispatch("tbl_dyn", idxs_oob.tobytes(), ["at"])
    a_oob = analyze_dispatches([d_oob], gpu=False, workers=1)
    assert a_oob.not_analysed == [] and a_oob.coverage.full == 1
    assert len(a_oob.findings) == 1
    f_oob = a_oob.findings[0]
    assert f_oob.kind == "oob-read" and f_oob.tier == DEFINITE
    assert f_oob.details.get("rule") == "null-access"
    assert str(f_oob.details.get("lean", "")).startswith("verified"), f_oob.details
    assert "visible function table" in f_oob.message

    # Unset/null slot (entries[1] is None, idx=1)
    idxs_unset = np.zeros(64, dtype=np.uint32)
    idxs_unset[9] = 1
    d_unset = _tbl_dispatch("tbl_dyn", idxs_unset.tobytes(), ["at", None])
    a_unset = analyze_dispatches([d_unset], gpu=False, workers=1)
    assert a_unset.not_analysed == [] and a_unset.coverage.full == 1
    assert len(a_unset.findings) == 1
    f_unset = a_unset.findings[0]
    assert f_unset.kind == "oob-read" and f_unset.tier == DEFINITE
    assert f_unset.details.get("rule") == "null-access"
    assert str(f_unset.details.get("lean", "")).startswith("verified"), f_unset.details

    # Fixed: all indices in bounds and populated with `at`
    d_fix = _tbl_dispatch("tbl_dyn", idxs_unset.tobytes(), ["at", "at"])
    a_fix = analyze_dispatches([d_fix], gpu=False, workers=1)
    assert a_fix.findings == [] and a_fix.not_analysed == [] and a_fix.coverage.full == 1


@pytest.mark.toolchain
def test_dynamic_table_tainted_index_downgrades_to_suspect():
    # Tainted index (inexact buffer) into buggy function `far` -> SUSPECT, never DEFINITE
    idxs_far = np.ones(64, dtype=np.uint32)
    d_far = _tbl_dispatch("tbl_dyn", idxs_far.tobytes(), ["at", "far"], buf2_valid=False)
    a_far = analyze_dispatches([d_far], gpu=False, workers=1)
    assert not any(f.tier == DEFINITE for f in a_far.findings), a_far.findings
    assert any(f.kind == "oob-read" and f.tier == SUSPECT for f in a_far.findings), a_far.findings

    # Tainted index (inexact buffer) into unset/OOB slot -> SUSPECT, never DEFINITE
    idxs_oob = np.full(64, 5, dtype=np.uint32)
    d_oob = _tbl_dispatch("tbl_dyn", idxs_oob.tobytes(), ["at", None], buf2_valid=False)
    a_oob = analyze_dispatches([d_oob], gpu=False, workers=1)
    assert not any(f.tier == DEFINITE for f in a_oob.findings), a_oob.findings
    assert any(f.kind == "oob-read" and f.tier == SUSPECT for f in a_oob.findings), a_oob.findings

    # Approximate float index (`fast::tan`) into unset slot -> SUSPECT, never DEFINITE
    xf = np.full(64, 1.0, dtype=np.float32).tobytes()
    d_apx = _tbl_dispatch("tbl_dyn_approx", xf, ["at", None], buf2_valid=True)
    a_apx = analyze_dispatches([d_apx], gpu=False, workers=1)
    assert not any(f.tier == DEFINITE for f in a_apx.findings), a_apx.findings
    assert any(f.kind == "oob-read" and f.tier == SUSPECT for f in a_apx.findings), a_apx.findings


@pytest.mark.toolchain
def test_table_changed_never_produces_definite(tmp_path: Path):
    # 1. Recorded table-changed meta line: reader strips function_tables and keeps function-table(unsupported)
    idxs = np.ones(64, dtype=np.uint32)
    d_rec = _tbl_dispatch(
        "tbl_dyn", idxs.tobytes(), ["at", "far"],
        origin="rec:pid=1 linked-functions function-table(unsupported)",
    )
    d_rec.pid, d_rec.epoch, d_rec.seq = 1, 0, 0
    rec = tmp_path / "r.jsonl"
    rec.write_text(d_rec.to_json() + "\n")
    meta = tmp_path / "r.jsonl.meta.jsonl"
    meta.write_text(
        json.dumps({"phase": "start", "pid": 1, "epoch": 0, "format": "airlean-recording",
                    "format_version": "2.5", "requires": ["snapshot-validity"]}) + "\n"
        + json.dumps({"phase": "table-changed", "pid": 1, "epoch": 0, "seq": 0, "table": 3}) + "\n"
        + json.dumps({"phase": "exit", "pid": 1, "epoch": 0, "dispatches": 1}) + "\n"
    )
    (loaded,) = read_dispatches(rec)
    assert "function_tables" not in loaded.extra
    assert "function-table(unsupported)" in loaded.origin
    assert not_interpreted(loaded.origin, loaded) == ["function-table(unsupported)"]
    assert "function-table(unsupported)" in gpucheck.not_replayable(loaded)
    a_rec = analyze_dispatches([loaded], gpu=False, workers=1)
    assert a_rec.findings == [] and any("function-table" in why for _, why in a_rec.not_analysed)

    # 2. Synthetic dispatch flagged table_changed=True: never DEFINITE (downgraded to SUSPECT)
    d_syn = _tbl_dispatch("tbl_dyn", idxs.tobytes(), ["at", "far"], extra_extra={"table_changed": True})
    assert not has_complete_function_tables(d_syn)
    assert "table-changed" in gpucheck.not_replayable(d_syn)
    a_syn = analyze_dispatches([d_syn], gpu=False, workers=1)
    assert not any(f.tier == DEFINITE for f in a_syn.findings), a_syn.findings
    assert any(f.kind == "oob-read" and f.tier == SUSPECT and f.details.get("table_changed")
               for f in a_syn.findings), a_syn.findings


@pytest.mark.toolchain
def test_not_interpreted_and_not_replayable_unblock_complete_function_tables():
    idxs = np.ones(64, dtype=np.uint32)
    d_complete = _tbl_dispatch(
        "tbl_dyn", idxs.tobytes(), ["at", "far"],
        origin="rec:pid=1 linked-functions function-table(unsupported)",
    )
    assert has_complete_function_tables(d_complete)
    assert not_interpreted(d_complete.origin, d_complete) == []
    assert gpucheck.not_replayable(d_complete) == ""
    # Without dispatch context, raw string remains conservative
    assert not_interpreted(d_complete.origin) == ["function-table(unsupported)"]

    # End-to-end Stage B analyzes the dispatch and verifies DEFINITE finding via airlean-check
    a = analyze_dispatches([d_complete], gpu=False, workers=1)
    assert a.not_analysed == [] and a.coverage.full == 1
    assert any(f.kind == "oob-read" and f.tier == DEFINITE and str(f.details.get("lean", "")).startswith("verified")
               for f in a.findings), (a.findings, a.not_analysed)

    # Incomplete / mismatched size / missing linked function stay blocked
    d_bad_sz = _tbl_dispatch(
        "tbl_dyn", idxs.tobytes(), ["at", "far"], size=3,
        origin="rec:pid=1 linked-functions function-table(unsupported)",
    )
    assert not has_complete_function_tables(d_bad_sz)
    assert not_interpreted(d_bad_sz.origin, d_bad_sz) == ["function-table(unsupported)"]
    assert "function-table(unsupported)" in gpucheck.not_replayable(d_bad_sz)

    d_missing_linked = _tbl_dispatch(
        "tbl_dyn", idxs.tobytes(), ["at", "other"], linked=("at",),
        origin="rec:pid=1 linked-functions function-table(unsupported)",
    )
    assert "function-table(unsupported)" in gpucheck.not_replayable(d_missing_linked)


@pytest.mark.toolchain
def test_unlinked_fn_pointer_and_null_fn_pointer():
    # Unlinked [[visible]] function pointer -> conservative stop, never false-positive DEFINITE or null-access
    d_unlinked = _ptr_dispatch("ptr_select", struct.pack("<I", 1), linked=())
    a_unlinked = analyze_dispatches([d_unlinked], gpu=False, workers=1)
    assert a_unlinked.findings == []
    assert any("indirect call" in why for _, why in a_unlinked.not_analysed), a_unlinked.not_analysed

    # Explicit null function pointer with exact condition -> DEFINITE oob-read (null-access) verified by airlean-check
    d_null = _ptr_dispatch("ptr_null_select", struct.pack("<I", 1), linked=("at",))
    a_null = analyze_dispatches([d_null], gpu=False, workers=1)
    assert a_null.not_analysed == [] and a_null.coverage.full == 1
    assert len(a_null.findings) == 1
    f_null = a_null.findings[0]
    assert f_null.kind == "oob-read" and f_null.tier == DEFINITE
    assert f_null.details.get("rule") == "null-access"
    assert str(f_null.details.get("lean", "")).startswith("verified"), f_null.details

    # Explicit null function pointer with tainted condition -> SUSPECT
    d_null_taint = _ptr_dispatch("ptr_null_select", struct.pack("<I", 1), buf2_valid=False, linked=("at",))
    a_null_taint = analyze_dispatches([d_null_taint], gpu=False, workers=1)
    assert not any(f.tier == DEFINITE for f in a_null_taint.findings), a_null_taint.findings
    assert any(f.kind == "oob-read" and f.tier == SUSPECT for f in a_null_taint.findings), a_null_taint.findings

    # Fixed: condition selects `at` -> clean
    d_ok = _ptr_dispatch("ptr_null_select", struct.pack("<I", 0), linked=("at",))
    a_ok = analyze_dispatches([d_ok], gpu=False, workers=1)
    assert a_ok.findings == [] and a_ok.not_analysed == [] and a_ok.coverage.full == 1
