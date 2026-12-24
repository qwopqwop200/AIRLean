"""Wave 5A tests (T1-7): A/B/A/B uninitialized output-buffer differential oracle,
zero-vs-NaN scratchpad probing, and 1-elem/16B/padded-stride view-offset perturbations."""
from __future__ import annotations

import copy
import json
import struct
from pathlib import Path

import jsonschema
import numpy as np
import pytest

from airlean.checks import kernel
from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.fuzz.shapes import view_offset_perturbations
from airlean.gpu.runner import GpuResult
from airlean.gpu.uninit_diff import (
    POISON_A_BYTES,
    POISON_A_F32,
    POISON_A_NONFLOAT,
    POISON_A_NONFLOAT_BYTES,
    POISON_B_BYTES,
    POISON_B_F32,
    POISON_B_NONFLOAT,
    POISON_B_NONFLOAT_BYTES,
    SCRATCH_QNAN_BYTES,
    SCRATCH_QNAN_U32,
    SCRATCH_ZERO_BYTES,
    SCRATCH_ZERO_U32,
    analyze_ab_ab_outputs,
    make_poison_buffer,
    poison_pair,
    run_ab_ab_differential,
    run_scratchpad_zero_vs_nan_differential,
    to_suspect_findings,
)

REPO = Path(__file__).resolve().parents[2]


def test_poison_constants_and_make_poison_buffer():
    assert struct.unpack("<I", POISON_A_BYTES)[0] == POISON_A_F32 == 0x3F800000
    assert struct.unpack("<f", POISON_A_BYTES)[0] == 1.0
    assert struct.unpack("<I", POISON_B_BYTES)[0] == POISON_B_F32 == 0xBF800000
    assert struct.unpack("<f", POISON_B_BYTES)[0] == -1.0

    assert struct.unpack("<I", POISON_A_NONFLOAT_BYTES)[0] == POISON_A_NONFLOAT == 0xA5A5A5A5
    assert struct.unpack("<I", POISON_B_NONFLOAT_BYTES)[0] == POISON_B_NONFLOAT == 0x5A5A5A5A

    assert struct.unpack("<I", SCRATCH_ZERO_BYTES)[0] == SCRATCH_ZERO_U32 == 0x00000000
    assert struct.unpack("<I", SCRATCH_QNAN_BYTES)[0] == SCRATCH_QNAN_U32 == 0x7FC00000
    assert np.isnan(struct.unpack("<f", SCRATCH_QNAN_BYTES)[0])

    assert poison_pair("f32") == (POISON_A_BYTES, POISON_B_BYTES)
    assert poison_pair("nonfloat") == (POISON_A_NONFLOAT_BYTES, POISON_B_NONFLOAT_BYTES)
    assert poison_pair("zero_vs_nan") == (SCRATCH_ZERO_BYTES, SCRATCH_QNAN_BYTES)

    assert make_poison_buffer(0, POISON_A_BYTES) == b""
    assert make_poison_buffer(10, POISON_A_BYTES) == (POISON_A_BYTES * 3)[:10]
    assert make_poison_buffer(8, POISON_A_NONFLOAT_BYTES) == b"\xa5" * 8

    with pytest.raises(ValueError):
        make_poison_buffer(-1, POISON_A_BYTES)
    with pytest.raises(ValueError):
        make_poison_buffer(8, b"")


def test_clean_kernel_zero_findings_and_zero_spans():
    """A clean kernel overwrites every output byte identically under poisons A and B."""
    nbytes = 64
    for const_val in (0.0, 1.0, -1.0, 42.5):
        expected = np.full(nbytes // 4, const_val, dtype="<f4").tobytes()

        def clean_runner(_poison_buf: bytes, *, _out: bytes = expected) -> bytes:
            return _out

        report = run_ab_ab_differential(clean_runner, nbytes)
        assert report.is_clean
        assert report.deterministic is True
        assert report.nondeterministic is False
        assert report.outputs_differ is False
        assert report.unwritten_spans == []
        assert report.uninit_dependent_spans == []
        assert report.unwritten_bytes == 0
        assert report.uninit_dependent_bytes == 0
        assert to_suspect_findings("clean_kern", 1, report) == []


def test_partial_tail_kernel_exact_unwritten_spans_suspect_only():
    """Kernel writes first 12 floats [0, 48) and leaves tail [48, 64) untouched."""
    nbytes = 64

    def partial_tail_runner(poison_buf: bytes) -> bytes:
        arr = np.frombuffer(poison_buf, dtype="<f4").copy()
        arr[:12] = np.arange(12, dtype="<f4")
        return arr.tobytes()

    report = run_ab_ab_differential(partial_tail_runner, nbytes, poison_a=POISON_A_BYTES, poison_b=POISON_B_BYTES)
    assert report.deterministic is True
    assert report.nondeterministic is False
    assert report.outputs_differ is True
    assert report.status == "unwritten"
    assert report.unwritten_spans == [(48, 64)]
    assert report.unwritten_bytes == 16
    assert report.uninit_dependent_spans == []

    findings = to_suspect_findings("tail_kern", 2, report)
    assert len(findings) == 1
    f = findings[0]
    assert f.kind == "unwritten-output"
    assert f.tier == SUSPECT
    assert f.tier not in (CONFIRMED, DEFINITE)
    assert f.details["unwritten_spans"] == [[48, 64]]
    assert f.details["buffer_index"] == 2

    # Byte-exact non-float poison catches unaligned byte tail [13, 19).
    def byte_tail_runner(poison_buf: bytes) -> bytes:
        out = bytearray(poison_buf)
        out[:13] = b"\x00" * 13
        return bytes(out)

    byte_rep = run_ab_ab_differential(
        byte_tail_runner,
        19,
        poison_a=POISON_A_NONFLOAT_BYTES,
        poison_b=POISON_B_NONFLOAT_BYTES,
        mode="nonfloat",
    )
    assert byte_rep.unwritten_spans == [(13, 19)]
    assert byte_rep.uninit_dependent_spans == []
    byte_findings = to_suspect_findings("byte_tail_kern", 0, byte_rep)
    assert len(byte_findings) == 1
    assert byte_findings[0].tier == SUSPECT
    assert byte_findings[0].kind == "unwritten-output"


def test_uninit_dependent_kernel_adds_to_initial_output():
    """Kernel computes `out[i] += 1.0f`, mutating the initial poison rather than leaving it verbatim."""
    nbytes = 64

    def accum_runner(poison_buf: bytes) -> bytes:
        arr = np.frombuffer(poison_buf, dtype="<f4").copy()
        arr += np.float32(1.0)
        return arr.tobytes()

    report = run_ab_ab_differential(accum_runner, nbytes)
    assert report.deterministic is True
    assert report.nondeterministic is False
    assert report.outputs_differ is True
    assert report.status == "uninit_dependent"
    assert report.unwritten_spans == []
    assert report.uninit_dependent_spans == [(0, 64)]
    assert report.uninit_dependent_bytes == 64

    findings = to_suspect_findings("accum_kern", 1, report)
    assert len(findings) == 1
    f = findings[0]
    assert f.kind == "uninit-read"
    assert f.tier == SUSPECT
    assert f.tier not in (CONFIRMED, DEFINITE)
    assert f.details["uninit_dependent_spans"] == [[0, 64]]


def test_hybrid_unwritten_and_uninit_dependent_spans_separated():
    """Kernel mutates [0, 16), cleanly writes [16, 48), and leaves [48, 64) unwritten."""
    nbytes = 64

    def hybrid_runner(poison_buf: bytes) -> bytes:
        arr = np.frombuffer(poison_buf, dtype="<f4").copy()
        arr[:4] += np.float32(2.0)
        arr[4:12] = np.float32(7.0)
        # arr[12:16] left untouched
        return arr.tobytes()

    report = run_ab_ab_differential(hybrid_runner, nbytes)
    assert report.deterministic is True
    assert report.status == "unwritten_and_uninit_dependent"
    assert report.uninit_dependent_spans == [(0, 16)]
    assert report.unwritten_spans == [(48, 64)]

    findings = to_suspect_findings("hybrid_kern", 0, report)
    assert {f.kind for f in findings} == {"unwritten-output", "uninit-read"}
    assert all(f.tier == SUSPECT for f in findings)


def test_nondeterministic_kernel_not_misclassified_as_uninit():
    """When run_a1 != run_a2 (e.g. data race / atomic float drift), classify as nondeterministic."""
    pa = make_poison_buffer(32, POISON_A_BYTES)
    pb = make_poison_buffer(32, POISON_B_BYTES)

    a1 = np.full(8, 3.0, dtype="<f4").tobytes()
    b1 = np.full(8, 4.0, dtype="<f4").tobytes()
    a2 = np.full(8, 3.5, dtype="<f4").tobytes()
    b2 = np.full(8, 4.0, dtype="<f4").tobytes()

    report = analyze_ab_ab_outputs(a1, b1, a2, b2, poison_a=pa, poison_b=pb)
    assert report.deterministic is False
    assert report.nondeterministic is True
    assert report.status == "nondeterministic"
    assert report.unwritten_spans == []
    assert report.uninit_dependent_spans == []
    assert report.nondeterministic_spans == [(0, 32)]
    assert to_suspect_findings("racy_kern", 0, report) == []

    # Also test via runner callback with run_b1 != run_b2.
    calls = {"n": 0}

    def flaky_b_runner(poison_buf: bytes) -> bytes:
        calls["n"] += 1
        arr = np.frombuffer(poison_buf, dtype="<f4").copy()
        if calls["n"] == 4:
            arr[0] = np.float32(99.0)
        return arr.tobytes()

    rep2 = run_ab_ab_differential(flaky_b_runner, 32)
    assert rep2.nondeterministic is True
    assert rep2.deterministic is False
    assert rep2.unwritten_spans == []
    assert rep2.uninit_dependent_spans == []
    assert to_suspect_findings("flaky_kern", 0, rep2) == []


def test_scratchpad_zero_vs_nan_differential():
    """Zero-vs-qNaN scratchpad probe detects uninit scratchpad reads masked by zero-init."""
    # Clean kernel: initializes scratchpad before reading it.
    def clean_scratch(_scratch: bytes) -> bytes:
        return np.array([1.0, 2.0, 3.0, 4.0], dtype="<f4").tobytes()

    clean_rep = run_scratchpad_zero_vs_nan_differential(clean_scratch, scratch_nbytes=64)
    assert clean_rep.is_clean
    assert clean_rep.nan_propagated is False
    assert to_suspect_findings("clean_scratch", 3, clean_rep) == []

    # Buggy kernel: adds uninitialized scratchpad[0] into out[0] (masked when scratchpad == 0!).
    def buggy_scratch(scratch: bytes) -> bytes:
        s = np.frombuffer(scratch, dtype="<f4")
        out = np.array([1.0, 2.0, 3.0, 4.0], dtype="<f4")
        out[0] = np.float32(out[0] + s[0])
        return out.tobytes()

    buggy_rep = run_scratchpad_zero_vs_nan_differential(buggy_scratch, scratch_nbytes=64)
    assert buggy_rep.deterministic is True
    assert buggy_rep.status == "uninit_dependent"
    assert buggy_rep.nan_propagated is True
    assert buggy_rep.uninit_dependent_spans == [(0, 4)]
    assert buggy_rep.unwritten_spans == []

    findings = to_suspect_findings("buggy_scratch", 3, buggy_rep)
    assert len(findings) == 1
    assert findings[0].kind == "uninit-read"
    assert findings[0].tier == SUSPECT
    assert findings[0].details["nan_propagated"] is True


def test_view_offset_perturbations_layouts():
    perts_f32 = view_offset_perturbations(elem_bytes=4, total_bytes=64)
    by_name = {p["name"]: p for p in perts_f32}
    assert set(by_name) == {"offset_1elem", "offset_16b", "padded_stride"}

    assert by_name["offset_1elem"]["offset_bytes"] == 4
    assert by_name["offset_1elem"]["alloc_bytes"] == 68
    assert by_name["offset_16b"]["offset_bytes"] == 16
    assert by_name["offset_16b"]["alloc_bytes"] == 80
    assert by_name["padded_stride"]["offset_bytes"] == 0
    assert by_name["padded_stride"]["stride_pad_bytes"] == 4
    assert by_name["padded_stride"]["stride_bytes"] > by_name["padded_stride"]["row_bytes"]
    assert by_name["padded_stride"]["alloc_bytes"] > 64

    perts_f16 = view_offset_perturbations(elem_bytes=2, total_bytes=32)
    by_name16 = {p["name"]: p for p in perts_f16}
    assert by_name16["offset_1elem"]["offset_bytes"] == 2
    assert by_name16["offset_16b"]["offset_bytes"] == 16
    assert view_offset_perturbations(4, 0) == []


def test_build_view_offset_variants_valid_specs():
    spec = {
        "file": "vec_add.metal",
        "kernel": "vec_add",
        "grid": [16, 1, 1],
        "threadgroup": [8, 1, 1],
        "buffers": [
            "a=16:float32:arange",
            {"name": "b", "shape": [16], "dtype": "float16", "fill": "1.0", "access": "read_only"},
            {"name": "out", "shape": [16], "dtype": "float32", "fill": "0", "access": "write_only"},
            {"name": "params", "constant": True, "fields": [{"name": "n", "type": "u32", "value": 16}]},
        ],
    }
    orig_snapshot = copy.deepcopy(spec)
    variants = kernel.build_view_offset_variants(spec)

    # Original spec must not be mutated.
    assert spec == orig_snapshot
    assert [v["name"] for v in variants] == ["offset_1elem", "offset_16b", "padded_stride"]

    # Every variant spec must validate against both validate_launch_spec and kernel-spec-v1.json.
    schema = json.loads((REPO / "docs" / "schema" / "kernel-spec-v1.json").read_text(encoding="utf-8"))
    validator = jsonschema.Draft202012Validator(schema)

    _, orig_a = kernel.buffer_entry_bytes(spec["buffers"][0])
    _, orig_b = kernel.buffer_entry_bytes(spec["buffers"][1])

    by_name = {v["name"]: v for v in variants}
    for v in variants:
        kernel.validate_launch_spec(v["spec"], require_required=True)
        validator.validate(v["spec"])
        # Constant struct buffer is preserved untouched.
        assert v["spec"]["buffers"][3] == spec["buffers"][3]
        assert "params" not in v["buffer_offsets"]

    # offset_1elem: float32 -> 4B offset, float16 -> 2B offset, exact payload after prefix.
    v1 = by_name["offset_1elem"]
    assert v1["buffer_offsets"]["a"] == 4
    assert v1["buffer_offsets"]["b"] == 2
    assert v1["buffer_offsets"]["out"] == 4
    _, a_bytes_1 = kernel.buffer_entry_bytes(v1["spec"]["buffers"][0])
    _, b_bytes_1 = kernel.buffer_entry_bytes(v1["spec"]["buffers"][1])
    assert len(a_bytes_1) == 4 + len(orig_a)
    assert a_bytes_1[4:] == orig_a
    assert len(b_bytes_1) == 2 + len(orig_b)
    assert b_bytes_1[2:] == orig_b

    # offset_16b: 16B offset for every data buffer, exact payload after 16B prefix.
    v16 = by_name["offset_16b"]
    assert v16["buffer_offsets"] == {"a": 16, "b": 16, "out": 16}
    _, a_bytes_16 = kernel.buffer_entry_bytes(v16["spec"]["buffers"][0])
    assert len(a_bytes_16) == 16 + len(orig_a)
    assert a_bytes_16[16:] == orig_a

    # padded_stride: offset 0, backing length expanded by row padding.
    vp = by_name["padded_stride"]
    assert vp["buffer_offsets"] == {"a": 0, "b": 0, "out": 0}
    _, a_bytes_p = kernel.buffer_entry_bytes(vp["spec"]["buffers"][0])
    assert len(a_bytes_p) == vp["buffer_layouts"]["a"]["alloc_bytes"] > len(orig_a)


def test_kernel_ab_ab_check_helper():
    inp = np.arange(16, dtype="<f4").tobytes()
    out_init = bytes(64)
    disp = Dispatch(
        kernel="partial_copy",
        grid=(16, 1, 1),
        threads_per_threadgroup=(8, 1, 1),
        buffers=[
            BufferBinding(index=0, length=64, buffer_id="in0", alloc_length=64, data=inp, data_valid=True),
            BufferBinding(index=1, length=64, buffer_id="out1", alloc_length=64, data=out_init, data_valid=True),
        ],
        origin="test:partial_copy",
    )

    # Runner returning GpuResult with a partial-tail bug (writes first 12 floats, leaves [48, 64) unwritten).
    def mock_gpu_runner(_d: Dispatch, inputs: dict[int, bytes]) -> GpuResult:
        src = np.frombuffer(inputs[0], dtype="<f4")
        dst = np.frombuffer(inputs[1], dtype="<f4").copy()
        dst[:12] = src[:12]
        return GpuResult(buffers_out={0: inputs[0], 1: dst.tobytes()}, status="ok")

    reports, findings = kernel.ab_ab_check(disp, output_indices=[1], runner_fn=mock_gpu_runner)
    assert 1 in reports
    assert reports[1].unwritten_spans == [(48, 64)]
    assert len(findings) == 1
    assert findings[0].kind == "unwritten-output"
    assert findings[0].tier == SUSPECT
    assert findings[0].tier not in (CONFIRMED, DEFINITE)

    # Auto-detect written buffer when output_indices is omitted (dict runner).
    def clean_dict_runner(_d: Dispatch, inputs: dict[int, bytes]) -> dict[int, bytes]:
        return {0: inputs[0], 1: inputs[0]}

    clean_reports, clean_findings = kernel.ab_ab_check(disp, runner_fn=clean_dict_runner)
    assert 1 in clean_reports
    assert clean_reports[1].is_clean
    assert clean_findings == []
