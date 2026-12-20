"""Tests for expanded GPU validation canaries (oob-read, threadgroup OOB),
MTL_DEBUG_LAYER parsing, Stage A nondeterminism (linked pipelines + buffers_before),
and Stage D risk prioritization (linked pipelines, buffers_before, Metal 4.1 relaxed-math)."""
from __future__ import annotations

import struct

import pytest

from airlean.dispatch import CONFIRMED, BufferBinding, Dispatch
from airlean.gpu import canary, diffexec, runner
from airlean.gpu import check as gpucheck


def test_debug_layer_stderr_markers():
    text = (
        "Metal API Validation Enabled\n"
        "Metal API Validation: Invalid buffer binding at index 0\n"
        "-[MTLDebugComputeCommandEncoder validateFunctionArguments]: failed assertion\n"
    )
    msgs = runner._parse_stderr(text)
    assert len(msgs) == 2
    assert "Metal API Validation Enabled" not in msgs
    assert any("Metal API Validation: Invalid" in m for m in msgs)


def test_stage_d_dispatch_risk_prioritization(tmp_path):
    plain_ll = tmp_path / "plain.ll"
    plain_ll.write_text("define void @k() { ret void }\n")
    relaxed_ll = tmp_path / "relaxed.ll"
    relaxed_ll.write_text('define void @k() { ret void }\n!0 = !{!"air.math_mode", i32 1}\n')
    tensor_ll = tmp_path / "tensor.ll"
    tensor_ll.write_text("declare void @air.matmul2d.f32()\ndefine void @k() { call void @air.matmul2d.f32() ret void }\n")

    d_plain = Dispatch(kernel="k", library_kind="source", source="//",
                       buffers=[BufferBinding(0, 16, offset=0, data=bytes(16), data_valid=True)])
    d_relaxed = Dispatch(kernel="k", library_kind="source", source="//",
                         compile_options={"mathMode": 1},
                         buffers=[BufferBinding(0, 16, offset=0, data=bytes(16), data_valid=True)])
    d_linked = Dispatch(kernel="k", library_kind="source", source="//",
                        extra={"linked_functions": [{"name": "helper", "library_kind": "source", "source": "//"}]},
                        buffers=[BufferBinding(0, 16, offset=0, data=bytes(16), data_valid=True)])
    d_before = Dispatch(kernel="k", library_kind="source", source="//",
                        buffers=[BufferBinding(0, 16, offset=16, alloc_length=32,
                                               data=bytes(16), data_valid=True, data_before=bytes(16))])

    assert diffexec.dispatch_risk_score(plain_ll, d_plain) == (0, [])
    sc_r, tags_r = diffexec.dispatch_risk_score(plain_ll, d_relaxed)
    assert sc_r == 2 and "relaxed-math" in tags_r
    # No double counting when both AIR metadata and compile_options report relaxed math.
    sc_r2, tags_r2 = diffexec.dispatch_risk_score(relaxed_ll, d_relaxed)
    assert sc_r2 == 2 and tags_r2.count("relaxed-math") == 1
    sc_l, tags_l = diffexec.dispatch_risk_score(plain_ll, d_linked)
    assert sc_l == 2 and "linked-pipeline" in tags_l
    sc_b, tags_b = diffexec.dispatch_risk_score(plain_ll, d_before)
    assert sc_b == 1 and "buffers-before" in tags_b
    sc_t, tags_t = diffexec.risk_score(tensor_ll)
    assert sc_t == 2 and "tensor-op" in tags_t


def test_stage_a_nondet_detects_buffers_before_and_linked_pipelines(monkeypatch):
    """Stage A nondeterminism checks buffers_before (negative-stride pre-offset writes)
    and does not skip linked pipelines."""
    d_before = Dispatch(
        kernel="k_neg", library_kind="source", source="//",
        dispatch_kind="threads", grid=(8, 1, 1), threads_per_threadgroup=(8, 1, 1),
        buffers=[
            BufferBinding(0, 16, offset=16, alloc_length=32, buffer_id="0x1",
                          data=bytes(16), data_valid=True, data_before=bytes(16)),
        ],
    )
    calls = {"n": 0}

    def fake_run(d, **kw):
        if kw.get("validation"):
            return runner.GpuResult(status="ok")
        calls["n"] += 1
        # Visible bytes [offset, offset+len) are identical; pre-offset bytes [0, offset) differ!
        bef = struct.pack("<4I", calls["n"], 0, 0, 0)
        return runner.GpuResult(status="ok", buffers_out={0: bytes(16)}, buffers_before={0: bef})

    seen_det = []

    def fake_nondet_tier(det, ll, k=""):
        seen_det.append(det)
        return CONFIRMED

    monkeypatch.setattr(runner, "run_on_gpu", fake_run)
    monkeypatch.setattr(gpucheck, "_ll_of", lambda d: "/fake.ll")
    monkeypatch.setattr(gpucheck, "_atomics", lambda ll: False)
    monkeypatch.setattr(gpucheck, "nondet_tier", fake_nondet_tier)

    res = gpucheck.check_dispatches([d_before], repeats=2, plain_isolate=False, validate=True, workers=1)
    assert len(res) == 1
    assert len(seen_det) == 1 and seen_det[0]["buffers"]
    assert any(f.kind == "race" for f in res[0].findings), res[0]

    # Linked pipeline also goes through _ll_of and nondeterminism repeats.
    d_linked = Dispatch(
        kernel="k_link", library_kind="source", source="//",
        dispatch_kind="threads", grid=(8, 1, 1), threads_per_threadgroup=(8, 1, 1),
        buffers=[BufferBinding(0, 16, offset=0, alloc_length=16, buffer_id="0x2",
                               data=bytes(16), data_valid=True)],
        extra={"linked_functions": [{"name": "helper", "library_kind": "source", "source": "//"}]},
    )
    calls["n"] = 0

    def fake_run_linked(d, **kw):
        if kw.get("validation"):
            return runner.GpuResult(status="ok")
        calls["n"] += 1
        return runner.GpuResult(status="ok", buffers_out={0: struct.pack("<4I", calls["n"], 0, 0, 0)})

    monkeypatch.setattr(runner, "run_on_gpu", fake_run_linked)
    res2 = gpucheck.check_dispatches([d_linked], repeats=2, plain_isolate=False, validate=True, workers=1)
    assert len(res2) == 1
    assert len(seen_det) == 2 and seen_det[1]["buffers"]
    assert any(f.kind == "race" and f.details.get("via") == "linked-pipeline"
               for f in res2[0].findings), res2[0]


@pytest.mark.gpu
def test_expanded_gpu_validation_canaries_cover_read_write_and_tg(monkeypatch):
    """Live M4 Pro GPU test: all four OOB canaries (device write, device read, threadgroup write,
    threadgroup read) pass under validation and all four report misses when validation is disabled."""
    assert canary.validation_failures() == []
    monkeypatch.setenv(canary.BREAK_ENV, "validation")
    msgs = canary.validation_failures()
    assert len(msgs) == 4, msgs
    joined = "\n".join(msgs)
    assert "out-of-bounds write" in joined
    assert "out-of-bounds read" in joined
    assert "threadgroup out-of-bounds write" in joined
    assert "threadgroup out-of-bounds read" in joined
