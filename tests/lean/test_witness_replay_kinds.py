"""Buggy/fixed witness replay tests for the four new DEFINITE replay kinds (8-1 / A14):
- race-relaxed-flag (relaxed atomic flag message passing vs fenced/ordered)
- hazard-sem (all-threadgroup race scan vs race-free)
- infinite-loop (proven pure state-repeating loop vs terminating loop)
- non-resident (raw GPU address into non-resident resource vs resident buffer)
"""
from __future__ import annotations

import json
import struct

import pytest
from test_hazard import TraceBuilder

from airlean import verify
from airlean.analyze import Options, run_pipeline
from airlean.dispatch import DEFINITE, BufferBinding, BytesBinding, Dispatch, Finding, load_jsonl

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]

H = "#include <metal_stdlib>\nusing namespace metal;\n"


def _dispatch(tmp_path, name: str, src: str, buffers: list[BufferBinding], *,
              grid=(64, 1, 1), tpt=(64, 1, 1), bytes_args=(), resources=(), pointer_fixups=()):
    d = Dispatch(
        kernel=name,
        library_kind="source",
        source=src,
        dispatch_kind="threads",
        grid=grid,
        threads_per_threadgroup=tpt,
        pid=1,
        seq=0,
        buffers=buffers,
        bytes_args=list(bytes_args),
        resources=list(resources),
        pointer_fixups=list(pointer_fixups),
    )
    rec = tmp_path / f"{name}.jsonl"
    rec.write_text(d.to_json() + "\n", encoding="utf-8")
    return d, rec


def test_race_relaxed_flag_buggy_and_fixed(tmp_path):
    """Relaxed-flag message passing across threadgroups is verified by airlean-check under
    rule='race-relaxed-flag'; adding fences around the flag is never confirmed."""
    buggy_src = H + """
kernel void mp_buggy(device int* o [[buffer(0)]], device atomic_int* f [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    if (i == 0u) {
        o[0] = 5;
        atomic_store_explicit(&f[0], 1, memory_order_relaxed);
    } else if (i == 32u) {
        if (atomic_load_explicit(&f[0], memory_order_relaxed) == 1)
            o[2] = o[0];
    }
}
"""
    fixed_src = H + """
kernel void mp_fixed(device int* o [[buffer(0)]], device atomic_int* f [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    if (i == 0u) {
        o[0] = 5;
        atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
        atomic_store_explicit(&f[0], 1, memory_order_relaxed);
    } else if (i == 32u) {
        if (atomic_load_explicit(&f[0], memory_order_relaxed) == 1) {
            atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
            o[2] = o[0];
        }
    }
}
"""
    bufs = [
        BufferBinding(0, 256, buffer_id="0xa", alloc_length=256, data=bytes(256), data_valid=True),
        BufferBinding(1, 256, buffer_id="0xb", alloc_length=256, data=bytes(256), data_valid=True),
    ]
    d_bug, rec_bug = _dispatch(tmp_path, "mp_buggy", buggy_src, bufs, grid=(64, 1, 1), tpt=(32, 1, 1))
    res_bug = run_pipeline([d_bug], rec_bug, Options(gpu=False, hazard=False, workers=1, preview=True))
    races = [f for f in res_bug.findings if f.kind == "race"]
    assert races, res_bug.findings
    assert any(f.details.get("rule") == "race-relaxed-flag" for f in races), races

    # Verify the race-relaxed-flag witness directly through airlean-check
    f_rf = next(f for f in races if f.details.get("rule") == "race-relaxed-flag")
    f_def = Finding("race", DEFINITE, f_rf.kernel, f_rf.message, line=f_rf.line, thread=f_rf.thread,
                    other_thread=f_rf.other_thread, address=f_rf.address,
                    details=dict(f_rf.details or {}, source="sem", rule="race-relaxed-flag"))
    cert = verify.certificate(
        f_def, d_bug, d_bug,
        next(iter(res_bug.air.values())),
        rec_bug,
        verify.dispatch_lines(rec_bug, {d_bug.key()}).get(d_bug.key()),
    )
    cpath = tmp_path / "mp_relaxed.cert.json"
    cpath.write_text(json.dumps(cert), encoding="utf-8")
    verdict, why = verify.lean_check(cpath)
    assert verdict == verify.VERIFIED, (verdict, why)

    # Fixed twin with fences: zero findings and airlean-check never confirms
    d_fix, rec_fix = _dispatch(tmp_path, "mp_fixed", fixed_src, bufs, grid=(64, 1, 1), tpt=(32, 1, 1))
    res_fix = run_pipeline([d_fix], rec_fix, Options(gpu=False, hazard=False, workers=1, preview=True))
    assert not [f for f in res_fix.findings if f.kind == "race"], res_fix.findings


def test_hazard_sem_buggy_and_fixed(tmp_path):
    """hazard-sem catches a cross-threadgroup race in all-threadgroup analysis and airlean-check
    confirms it; a race-free twin produces no DEFINITE finding."""
    buggy_src = H + """
kernel void tg_race_bug(device int* x [[buffer(0)]], uint gid [[thread_position_in_grid]]) {
    uint tg = gid / 4u;
    if (tg == 41u || tg == 42u) x[gid % 4u] = int(gid);
}
"""
    fixed_src = H + """
kernel void tg_race_fix(device int* x [[buffer(0)]], uint gid [[thread_position_in_grid]]) {
    x[gid] = int(gid);
}
"""
    for name, src, expect_bug in [("tg_race_bug", buggy_src, True), ("tg_race_fix", fixed_src, False)]:
        d_dir = tmp_path / name
        d_dir.mkdir(parents=True, exist_ok=True)
        tb = TraceBuilder(d_dir)
        tb.buffer("X", length=16384)
        tb.e(ev="cb", cb=1, q=100, unretained=1)
        tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=True)
        for _ in range(2):
            d = tb.dispatch(10, 1, name, ["X"])
            d.grid, d.threads_per_threadgroup = (512, 1, 1), (4, 1, 1)
            d.buffers[0].data, d.buffers[0].data_valid = bytes(16384), True
            d.source = src
        tb.e(ev="end", enc=10, cb=1)
        tb.e(ev="commit", cb=1)
        rec = tb.write()
        ds = load_jsonl(rec)
        res = run_pipeline(ds, rec, Options(gpu=False, hazard=True, sem=True, workers=1, preview=True))
        hz = [f for f in res.findings if f.kind == "race" and f.details.get("source") == "hazard-sem"]
        if expect_bug:
            def_hz = [f for f in hz if f.tier == DEFINITE]
            assert def_hz, res.findings
            assert all(str(f.details.get("lean", "")).startswith("verified:") for f in def_hz)
        else:
            assert not [f for f in res.findings if f.tier == DEFINITE], res.findings


def test_infinite_loop_buggy_and_fixed(tmp_path):
    """A zero-stride loop reading read-only input is DEFINITE infinite-loop and verified by
    airlean-check; nonzero stride terminates cleanly and refutes a forged certificate."""
    stride_src = H + """
kernel void stride_loop(device int* o [[buffer(0)]], device const int* a [[buffer(1)]],
                        uint i [[thread_position_in_grid]]) {
    uint stride = uint(a[0]);
    for (uint k = i; k < 4u; k += stride) {
        o[k] = a[k];
    }
}
"""
    bug_bufs = [
        BufferBinding(0, 128, buffer_id="0xa", alloc_length=128, data=bytes(128), data_valid=True),
        BufferBinding(1, 128, buffer_id="0xb", alloc_length=128,
                      data=struct.pack("<32i", 0, 1, 2, 3, *([1] * 28)), data_valid=True),
    ]
    fix_bufs = [
        BufferBinding(0, 128, buffer_id="0xa", alloc_length=128, data=bytes(128), data_valid=True),
        BufferBinding(1, 128, buffer_id="0xb", alloc_length=128,
                      data=struct.pack("<32i", 4, 1, 2, 3, *([1] * 28)), data_valid=True),
    ]
    d_bug, rec_bug = _dispatch(tmp_path, "stride_loop", stride_src, bug_bufs, grid=(4, 1, 1), tpt=(4, 1, 1))
    res_bug = run_pipeline([d_bug], rec_bug, Options(gpu=False, hazard=False, workers=1, preview=True))
    loops = [f for f in res_bug.findings if f.kind == "infinite-loop"]
    assert loops and all(f.tier == DEFINITE for f in loops), res_bug.findings
    assert all(str(f.details.get("lean", "")).startswith("verified:") for f in loops)

    d_fix, rec_fix = _dispatch(tmp_path, "stride_loop_fix", stride_src.replace("stride_loop", "stride_loop_fix"),
                               fix_bufs, grid=(4, 1, 1), tpt=(4, 1, 1))
    res_fix = run_pipeline([d_fix], rec_fix, Options(gpu=False, hazard=False, workers=1, preview=True))
    assert not [f for f in res_fix.findings if f.tier == DEFINITE], res_fix.findings

    # Forged infinite-loop certificate against the terminating launch must be refuted by airlean-check
    forged = Finding("infinite-loop", DEFINITE, "stride_loop_fix", "m", line=loops[0].line,
                     thread=((0, 0, 0), (0, 0, 0)),
                     details={"source": "sem", "rule": "infinite-loop"})
    cert = verify.certificate(
        forged, d_fix, d_fix,
        next(iter(res_fix.air.values())),
        rec_fix,
        verify.dispatch_lines(rec_fix, {d_fix.key()}).get(d_fix.key()),
    )
    cpath = tmp_path / "loop_forged.cert.json"
    cpath.write_text(json.dumps(cert), encoding="utf-8")
    verdict, why = verify.lean_check(cpath)
    assert verdict == verify.REFUTED, (verdict, why)


def test_non_resident_direct_certificate_verified_and_refuted(tmp_path):
    """airlean-check confirms a non-resident GPU address dereference and refutes it when the
    kernel does not dereference a non-resident address."""
    src = H + """
struct Args { ulong addr; };
kernel void read_ptr(device int* o [[buffer(0)]], constant Args& a [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    device const int* p = reinterpret_cast<device const int*>(a.addr);
    o[i] = p[i];
}
"""
    raw_addr = 0x200000000
    buf_out = BufferBinding(0, 128, buffer_id="0xa", alloc_length=128, data=bytes(128), data_valid=True,
                            gpu_address=0x100000000)
    res_nonres = BufferBinding(-1, 128, buffer_id="0xb", alloc_length=128, data=bytes(128), data_valid=True,
                               gpu_address=raw_addr, extra={"resident": "none"})
    d, rec = _dispatch(
        tmp_path, "read_ptr", src, [buf_out], grid=(32, 1, 1), tpt=(32, 1, 1),
        bytes_args=[BytesBinding(1, struct.pack("<Q", raw_addr))],
        resources=[res_nonres],
        pointer_fixups=[{"index": 1, "in": "bytes", "offset": 0, "target": "0xb", "target_offset": 0}],
    )
    res = run_pipeline([d], rec, Options(gpu=False, hazard=False, workers=1, preview=True))
    nrs = [f for f in res.findings if f.kind == "non-resident"]
    assert nrs, res.findings
    f = nrs[0]
    promoted = Finding("non-resident", DEFINITE, "read_ptr", f.message, line=f.line, thread=f.thread,
                       details={**(f.details or {}), "source": "api-residency", "rule": "non-resident",
                                "residency_complete": True})
    cert = verify.certificate(
        promoted, d, d,
        next(iter(res.air.values())),
        rec,
        verify.dispatch_lines(rec, {d.key()}).get(d.key()),
    )
    cpath = tmp_path / "nonres.cert.json"
    cpath.write_text(json.dumps(cert), encoding="utf-8")
    verdict, why = verify.lean_check(cpath)
    assert verdict == verify.VERIFIED, (verdict, why)

    # Fixed twin: buffer is made resident -> airlean-check refutes
    src_safe = H + """
kernel void read_safe(device int* o [[buffer(0)]], device const int* a [[buffer(1)]],
                      uint i [[thread_position_in_grid]]) {
    o[i] = a[i];
}
"""
    buf_a = BufferBinding(1, 128, buffer_id="0xb", alloc_length=128, data=bytes(128), data_valid=True,
                          gpu_address=raw_addr)
    d_safe, rec_safe = _dispatch(tmp_path, "read_safe", src_safe, [buf_out, buf_a], grid=(32, 1, 1), tpt=(32, 1, 1))
    res_safe = run_pipeline([d_safe], rec_safe, Options(gpu=False, hazard=False, workers=1, preview=True))
    forged_nr = Finding("non-resident", DEFINITE, "read_safe", "m", line=1, thread=((0, 0, 0), (0, 0, 0)),
                        details={"source": "api-residency", "rule": "non-resident", "residency_complete": True})
    cert_safe = verify.certificate(
        forged_nr, d_safe, d_safe,
        next(iter(res_safe.air.values())),
        rec_safe,
        verify.dispatch_lines(rec_safe, {d_safe.key()}).get(d_safe.key()),
    )
    cpath_safe = tmp_path / "nonres_safe.cert.json"
    cpath_safe.write_text(json.dumps(cert_safe), encoding="utf-8")
    verdict_s, why_s = verify.lean_check(cpath_safe)
    assert verdict_s == verify.REFUTED, (verdict_s, why_s)
