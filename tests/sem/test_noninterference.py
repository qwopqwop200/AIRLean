"""Tests for recorded-op non-interference and layout relations."""
from __future__ import annotations

import struct

import numpy as np

from airlean.dispatch import CONFIRMED, SUSPECT, BufferBinding, Dispatch
from airlean.engine import findings
from airlean.gpu.noninterference import (
    RecordedOp,
    RecordedTensor,
    check_dispatch_noninterference,
    check_recorded_op,
    view_byte_mask,
)
from airlean.gpu.runner import GpuResult
from airlean.lean import observed, seal


def _strided_dispatch(views: dict) -> tuple[Dispatch, dict[int, bytes], dict[int, bytes]]:
    # 8 int32 slots (32 bytes), view selects even slots [0, 2, 4, 6]
    src = np.arange(8, dtype=np.int32).tobytes()
    dst = np.zeros(4, dtype=np.int32).tobytes()
    d = Dispatch(
        kernel="strided_copy_test",
        buffers=[
            BufferBinding(index=0, buffer_id="0x1000", offset=0, length=len(src), data=src, data_valid=True),
            BufferBinding(index=1, buffer_id="0x2000", offset=0, length=len(dst), data=dst, data_valid=True),
        ],
        extra={"views": views},
    )
    inputs = {0: src, 1: dst}
    plain_out = {0: src, 1: np.array([0, 2, 4, 6], dtype=np.int32).tobytes()}
    return d, inputs, plain_out


def test_dispatch_noninterference_buggy_fixed_pair_and_sealing():
    views = {0: [{"offset": 0, "shape": [4], "strides": [8], "itemsize": 4, "dtype": "int32"}]}
    d, inputs, plain_out = _strided_dispatch(views)

    def _run_buggy(_rd, inputs, **_kw):
        # Bug: ignores stride=8 and reads contiguous slots [0, 1, 2, 3] (slot 1, 3 are outside-view!)
        arr = np.frombuffer(inputs[0], dtype=np.int32)
        return GpuResult(status="ok", buffers_out={0: inputs[0], 1: arr[:4].tobytes()})

    def _run_fixed(_rd, inputs, **_kw):
        # Fix: honors stride=8 and reads even slots [0, 2, 4, 6]
        arr = np.frombuffer(inputs[0], dtype=np.int32)
        return GpuResult(status="ok", buffers_out={0: inputs[0], 1: arr[::2].tobytes()})

    with seal.session() as seal_log:
        buggy_fs = check_dispatch_noninterference(d, inputs, plain_out, inputs_exact=True, run_fn=_run_buggy)
        assert len(buggy_fs) == 1
        f = buggy_fs[0]
        assert f.kind == "outside-view-read"
        assert f.tier == CONFIRMED
        assert f.details["abab_stable"] is True
        assert f.details["reps"] == 3
        assert f.details["fresh"] == "REPRODUCED"
        assert "verdictcheck non-interference" in f.details["lean"]
        # Passes both Lean guard_tiers and Lean verdict sealing!
        guarded = findings.guard_tiers(buggy_fs)
        assert guarded[0].tier == CONFIRMED
        seal.verify_seals(guarded, seal_log)

    fixed_fs = check_dispatch_noninterference(d, inputs, plain_out, inputs_exact=True, run_fn=_run_fixed)
    assert fixed_fs == []


def test_recorded_op_noninterference_and_layout_buggy_fixed_pair():
    storage = np.arange(8, dtype=np.int32).tobytes()
    strided = RecordedTensor(storage=storage, offset_bytes=0, shape=(4,), strides_bytes=(8,), dtype="int32", itemsize=4)

    def _buggy_run(ins: list[RecordedTensor]) -> list[np.ndarray]:
        # Ignores stride and reads the first 4 contiguous int32 elements from storage
        t = ins[0]
        arr = np.frombuffer(t.storage, dtype=np.int32, offset=t.offset_bytes)[:4]
        return [arr.copy()]

    def _fixed_run(ins: list[RecordedTensor]) -> list[np.ndarray]:
        return [ins[0].logical_array().copy()]

    buggy_fs = check_recorded_op(RecordedOp("demo", "gather_strided", [strided], _buggy_run, exact=True,
                                            fresh_run=_buggy_run))
    kinds = {f.kind: f.tier for f in buggy_fs}
    assert kinds == {"outside-view-read": CONFIRMED, "layout-mismatch": CONFIRMED}
    guarded = findings.guard_tiers(buggy_fs)
    assert {f.kind: f.tier for f in guarded} == {"outside-view-read": CONFIRMED, "layout-mismatch": CONFIRMED}

    # Without an independent fresh_run, check_recorded_op must not self-confirm as REPRODUCED.
    no_fresh = check_recorded_op(RecordedOp("demo", "gather_strided", [strided], _buggy_run, exact=True))
    assert no_fresh and all(f.tier == SUSPECT and f.details["fresh"] == "SKIPPED" for f in no_fresh)

    fixed_fs = check_recorded_op(RecordedOp("demo", "gather_strided", [strided], _fixed_run, exact=True,
                                            fresh_run=_fixed_run))
    assert fixed_fs == []


def test_fp_regression_negative_stride_and_aliased_views_have_no_outside_bytes():
    # Negative-stride view x[::-1] over 4 float32s (16 bytes): offset=12, stride=-4 -> all 16 bytes live
    mask_neg = view_byte_mask(16, [{"offset": 12, "shape": [4], "strides": [-4], "itemsize": 4}])
    assert mask_neg is not None and bool(mask_neg.all())

    # Two aliased views buf[:-1] and buf[1:] covering all 16 bytes -> union has zero outside bytes
    mask_union = view_byte_mask(16, [
        {"offset": 0, "shape": [3], "strides": [4], "itemsize": 4},
        {"offset": 4, "shape": [3], "strides": [4], "itemsize": 4},
    ])
    assert mask_union is not None and bool(mask_union.all())


def test_fp_regression_nondeterministic_and_written_buffers_never_confirm():
    views = {0: [{"offset": 0, "shape": [4], "strides": [8], "itemsize": 4, "dtype": "int32"}]}
    d, inputs, plain_out = _strided_dispatch(views)

    # Nondeterministic kernel: outputs vary every call -> A1 != A2 -> abab_stable=False -> SUSPECT only
    ctr = {"n": 0}

    def _run_nondet(_rd, inputs, **_kw):
        ctr["n"] += 1
        return GpuResult(status="ok", buffers_out={0: inputs[0], 1: struct.pack("<4i", ctr["n"], 0, 0, 0)})

    fs = check_dispatch_noninterference(d, inputs, plain_out, inputs_exact=True, run_fn=_run_nondet)
    assert all(f.tier == SUSPECT for f in fs)

    # Output/in-place buffer (modified in plain_out) is never refilled as an input
    plain_written = {0: np.full(8, 9, dtype=np.int32).tobytes(), 1: plain_out[1]}
    assert check_dispatch_noninterference(d, inputs, plain_written, inputs_exact=True, run_fn=_run_nondet) == []

    # When plain_out wrote nothing, aliasing bindings must not trigger a false finding
    src = inputs[0]
    alias_d = Dispatch(
        kernel="noop_alias",
        buffers=[
            BufferBinding(index=0, buffer_id="0x1000", offset=0, length=len(src), data=src, data_valid=True),
            BufferBinding(index=1, buffer_id="0x1000", offset=0, length=len(src), data=src, data_valid=True),
        ],
        extra={"views": views},
    )
    assert check_dispatch_noninterference(
        alias_d, {0: src, 1: src}, {0: src, 1: src}, inputs_exact=True,
        run_fn=lambda _rd, ins, **_kw: GpuResult(status="ok", buffers_out={0: ins[0], 1: ins[0]}),
    ) == []


def test_fp_regression_float_round_op_layout_stays_suspect():
    storage = np.array([1.0, 2.0, 3.0, 4.0], dtype=np.float32).tobytes()
    # Transposed 2x2 view (all bytes live, no outside-view bytes)
    t_view = RecordedTensor(storage=storage, offset_bytes=0, shape=(2, 2), strides_bytes=(4, 8),
                            dtype="float32", itemsize=4)

    def _round_diff(ins: list[RecordedTensor]) -> list[np.ndarray]:
        a = ins[0].logical_array()
        # Simulate 1-ULP rounding difference between non-contiguous and contiguous kernels
        return [a + np.float32(0.0 if ins[0].is_contiguous() else 1e-6)]

    fs = check_recorded_op(RecordedOp("demo", "float_sum", [t_view], _round_diff, exact=False))
    assert len(fs) == 1
    assert fs[0].kind == "layout-mismatch"
    assert fs[0].tier == SUSPECT


def test_verdictcheck_non_interference_and_layout_replay_negative_cases():
    base_ni = {"inputs_exact": True, "differs": True, "reps": 3, "abab_stable": True, "fresh": "REPRODUCED"}
    assert observed.decide("non-interference", base_ni)[0] is True
    for field, bad in [("inputs_exact", False), ("differs", False), ("reps", 2),
                       ("abab_stable", False), ("fresh", "CLEAN")]:
        assert observed.decide("non-interference", {**base_ni, field: bad})[0] is False

    base_lr = {"exact_op": True, "specials": False, "differs": True, "reps": 3,
               "abab_stable": True, "fresh": "REPRODUCED"}
    assert observed.decide("layout-replay", base_lr)[0] is True
    for field, bad in [("exact_op", False), ("specials", True), ("differs", False),
                       ("reps", 2), ("abab_stable", False), ("fresh", "CLEAN")]:
        assert observed.decide("layout-replay", {**base_lr, field: bad})[0] is False


def test_fp_regression_shared_buffer_id_two_views_chunk2_has_zero_findings():
    """Two read-only views sharing one MTLBuffer (`x.chunk(2)`) must union their live byte masks
    so refilling one view never overwrites bytes belonging to the sibling view."""
    buf = np.arange(8, dtype=np.int32).tobytes()  # 32 bytes: [0..16) chunk 0, [16..32) chunk 1
    out = np.zeros(4, dtype=np.int32).tobytes()
    d = Dispatch(
        kernel="add_chunks_k",
        buffers=[
            BufferBinding(index=0, buffer_id="0xshared", offset=0, length=32, data=buf, data_valid=True),
            BufferBinding(index=1, buffer_id="0xshared", offset=0, length=32, data=buf, data_valid=True),
            BufferBinding(index=2, buffer_id="0xout", offset=0, length=16, data=out, data_valid=True),
        ],
        extra={
            "views": {
                0: [{"offset": 0, "shape": [4], "strides": [4], "itemsize": 4, "dtype": "int32"}],
                1: [{"offset": 16, "shape": [4], "strides": [4], "itemsize": 4, "dtype": "int32"}],
            }
        },
    )
    arr = np.frombuffer(buf, dtype=np.int32)
    expected = (arr[:4] + arr[4:8]).tobytes()
    inputs = {0: buf, 1: buf, 2: out}
    plain_out = {0: buf, 1: buf, 2: expected}

    def _run_add(_rd, ins, **_kw):
        # Simulate one shared MTLBuffer (as runner.py builds per buffer_id): last write wins.
        a = np.frombuffer(ins[0], dtype=np.int32)[:4]
        b = np.frombuffer(ins[1], dtype=np.int32)[4:8]
        return GpuResult(status="ok", buffers_out={0: ins[0], 1: ins[1], 2: (a + b).tobytes()})

    assert check_dispatch_noninterference(d, inputs, plain_out, inputs_exact=True, run_fn=_run_add) == []

    # Even if binding 1 has NO view metadata at all, its bytes on the shared MTLBuffer must be
    # conservatively treated as live -> 0 findings.
    d_unannotated = Dispatch(
        kernel="add_chunks_unannotated_k",
        buffers=d.buffers,
        extra={"views": {0: [{"offset": 0, "shape": [4], "strides": [4], "itemsize": 4, "dtype": "int32"}]}},
    )
    assert check_dispatch_noninterference(d_unannotated, inputs, plain_out, inputs_exact=True, run_fn=_run_add) == []
