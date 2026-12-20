"""airlean.checks.overflow: static 32-bit address-overflow analysis on synthetic kernels.

Positive: an int32 row * stride product and a uint * int batch offset are reported with the
smallest buffer that makes them wrap. Negative: the same index in 64-bit arithmetic, and an
int32 product bounded by the kernel's own checks, give no report.
"""
from __future__ import annotations

from functools import cache
from pathlib import Path

import pytest

from airlean.air.compile import compile_metal
from airlean.checks import overflow

SRC = Path(__file__).parents[1] / "kernels" / "overflow_cases.metal"

pytestmark = pytest.mark.toolchain


@cache
def result(kernel: str):
    """One kernel at a time: ovf_uint_int alone takes ~30 s (a slow test)."""
    # the search's work is bounded by conflict and work limits; the wall-clock budget is only
    # a guard, kept large so the results do not depend on machine load
    (r,) = overflow.analyze_ll(compile_metal(SRC), [kernel], budget_s=3600.0)
    return r


def _reports(kernel):
    r = result(kernel)
    assert r.error is None
    return r.reports


def test_int32_product_flagged():
    reps = _reports("ovf_i32_mul")
    assert len(reps) == 1
    r = reps[0]
    assert r["access"] == "store" and r["arg"] == "out"
    assert r["culprit"]["op"] in ("mul", "add") and r["culprit"]["bits"] == 32
    # the exact index is >= 2^31 elements of 4 B; nothing smaller can wrap (the bisection
    # stops within 1/4096 of the size)
    assert (1 << 33) <= r["min_bytes"] <= (1 << 33) + (1 << 21)
    assert r["exact_offset"] >= 0 and r["exact_offset"] != r["wrapped_offset"]
    assert "stride" in r["trigger"]


def test_reported_offsets_are_a_threads():
    """ovf_rest: the 64-bit view start `base` is abstracted in the query (any non-negative
    value), but the offsets reported are those of the thread in the trigger, base included:
    multiples of 4 bytes."""
    (r,) = _reports("ovf_rest")
    t = r["trigger"]
    idx = t["tid.y"]["value"] * 4096 + t["tid.x"]["value"]
    wrapped = (idx + (1 << 31)) % (1 << 32) - (1 << 31)
    assert r["exact_offset"] == 4 * (t["base"]["value"] + idx)
    assert r["wrapped_offset"] == 4 * (t["base"]["value"] + wrapped)
    assert r["min_bytes"] >= r["exact_offset"] + 4


def test_accumulator_wraps_after_many_iterations():
    """ovf_acc_select (a masked GEMM's mask offset): `off += cnt == 0 ? step : 0` passes 2^31 only
    after two or more steps; the accumulator is followed for every iteration count."""
    (r,) = _reports("ovf_acc_select")
    assert (r["access"], r["arg"], r["culprit"]["op"]) == ("load", "mask", "add")
    (steps,) = [v["value"] for k, v in r["trigger"].items() if k.startswith("steps taken")]
    assert steps >= 2 and r["exact_offset"] == steps * r["trigger"]["step"]["value"] >= 1 << 31


def test_accumulator_with_another_step_is_undecided():
    """ovf_acc_data: an accumulator with a loaded step is followed for one iteration only, in
    which it cannot wrap; the store is undecided, not clean."""
    r = result("ovf_acc_data")
    assert (r.error, r.reports, r.undecided) == (None, [], [(r.undecided[0][0], "store")])


def test_shifted_negative_constant_is_not_a_scaled_index():
    """ovf_swizzle: `-1 << n` (a mask) is negative by design. The assumption that a scaled
    index is non-negative made every access after the swizzle unsatisfiable (MLX steel GEMM)."""
    (r,) = _reports("ovf_swizzle")
    assert (r["access"], r["culprit"]["op"]) == ("store", "mul") and "stride" in r["trigger"]


# kernel -> (access, culprit) of each report, as the z3 search (dropped 2026-12-15) gave them
# (docs/analyses.md "32-bit address overflow"); ovf_rest: z3's model wrapped the add after the shl, the search
# names the shl, which wraps in a model of the same size (products first)
REPORTS = {"ovf_i32_mul": [("store", "mul")], "ovf_row": [("store", "shl")],
           "ovf_two_paths": [("store", "mul")], "ovf_rest": [("store", "shl")],
           "ovf_acc_select": [("load", "add")], "ovf_swizzle": [("store", "mul")]}


@pytest.mark.parametrize("kernel", sorted(REPORTS))
def test_reports_are_those_of_the_z3_search(kernel):
    assert [(r["access"], r["culprit"]["op"]) for r in _reports(kernel)] == REPORTS[kernel]


# Frozen Lean overflowcheck answers (tests/fixtures/lean_answers/overflow.json).
FAST = ["ovf_i32_mul", "ovf_row", "ovf_i64_mul", "ovf_guarded", "ovf_two_paths", "ovf_vec_or",
        "ovf_rest", "ovf_acc_select", "ovf_acc_data", "ovf_swizzle"]
FROZEN_OVERFLOW = __import__("json").loads(
    (Path(__file__).parents[1] / "fixtures" / "lean_answers" / "overflow.json").read_text()
)


@pytest.mark.parametrize("kernel", FAST)
def test_search_matches_frozen_lean_answers(kernel):
    want = FROZEN_OVERFLOW[kernel]
    r = result(kernel)
    assert r.accesses == want["accesses"]
    assert r.unknown == want["unknown"]
    assert [list(x) for x in r.undecided] == want["undecided"]
    assert r.error == want["error"]
    assert r.lean_clean == want["lean_clean"]
    assert r.lean_error == want["lean_error"]
    assert r.reports == want["reports"]


def test_int64_product_not_flagged():
    assert _reports("ovf_i64_mul") == []


@pytest.mark.slow
def test_uint_times_int_flagged():
    reps = _reports("ovf_uint_int")
    assert len(reps) == 1
    r = reps[0]
    assert r["culprit"]["op"] == "mul" and r["culprit"]["wraps"] == "both"
    # unsigned product: wraps at 2^32 elements (16 GiB of float). The trigger found is not
    # always the minimum (docs/analyses.md#32-bit-index-overflow-airleanoverflow): 16.18 GiB here
    assert (1 << 34) <= r["min_bytes"] <= (1 << 34) + (1 << 28)
    assert r["trigger"]["tgid.z"]["value"] * r["trigger"]["n"]["value"] >= 1 << 32


def test_bounded_product_not_flagged():
    assert _reports("ovf_guarded") == []


def test_each_path_of_one_pointer_is_queried():
    """Accesses through one pointer under different path conditions are each analysed: with
    every access searched (`lean_clean=False`), the load of `stride`, the load and the store
    through p, and the store to dst."""
    (r,) = overflow.analyze_ll(compile_metal(SRC), ["ovf_two_paths"], lean_clean=False,
                               budget_s=3600.0)
    assert r.error is None and [k for _, k in r.searched] == ["load", "load", "store", "store"]
    assert len({line for line, _ in r.searched}) == 4


def test_kernel_budget_is_solver_work():
    """The per-kernel budget counts the work of the search's queries: the guarded load of
    ovf_two_paths uses some, so the store after it is not analysed, whatever the machine load."""
    (r,) = overflow.analyze_ll(compile_metal(SRC), ["ovf_two_paths"], kernel_work=1,
                               lean_clean=False)
    assert r.reports == [] and "kernel work" in r.error


@pytest.mark.slow
def test_each_path_of_one_pointer_is_analysed():
    """The load through p is guarded so it cannot wrap; the store through the same p is not."""
    reps = _reports("ovf_two_paths")
    assert [(r["access"], r["culprit"]["op"]) for r in reps] == [("store", "mul")]


def test_deep_definition_chain_is_undecided():
    """3,000 nested `i = i * n + m`: the search stops at `MAX_DEPTH` definitions (Search.lean)
    and leaves the store undecided; it does not overflow the native stack."""
    chain = "\n".join("  i = i * n + m;" for _ in range(3000))
    src = ("#include <metal_stdlib>\nusing namespace metal;\n"
           "kernel void deep(device float* out [[buffer(0)]], constant uint& n [[buffer(1)]],\n"
           "                 constant uint& m [[buffer(2)]], uint tid [[thread_position_in_grid]]) {\n"
           f"  uint i = tid;\n{chain}\n  out[i] = 1.0f;\n}}\n")
    (r,) = overflow.analyze_ll(compile_metal(text=src), ["deep"], budget_s=3600.0)
    assert r.error is None and r.reports == [] and [k for _, k in r.undecided] == ["store"]


def test_describe_mentions_trigger():
    text = overflow.describe(dict(_reports("ovf_i32_mul")[0], kernel="ovf_i32_mul"))
    assert text.startswith("SUSPECT overflow") and "stride=" in text


@pytest.mark.slow
def test_results_do_not_depend_on_earlier_kernels():
    """Each kernel is analysed with its own table of terms: with z3's shared context the same
    kernel gave a different smallest trigger the second time it was analysed in one process
    (whichever of the two analyses below runs first)."""
    rs = overflow.analyze_ll(compile_metal(SRC), ["ovf_i64_mul", "ovf_i32_mul"], budget_s=3600.0)
    assert rs[1].reports == result("ovf_i32_mul").reports


@pytest.mark.slow
def test_unguarded_batch_offset_found_after_other_kernels():
    """`out += tid.z * n; out[lid] = ...` without a bound on lid: after ovf_uint_int in a
    shared z3 context the query came back unknown and the wrap went unreported."""
    ll = compile_metal(SRC)
    (alone,) = overflow.analyze_ll(ll, ["ovf_uint_int_unguarded"], budget_s=3600.0)
    assert alone.unknown == 0 and len(alone.reports) == 1
    assert alone.reports[0]["culprit"]["op"] == "mul"
    result("ovf_uint_int")      # shared with test_uint_times_int_flagged
    (after,) = overflow.analyze_ll(ll, ["ovf_uint_int_unguarded"], budget_s=3600.0)
    assert (after.unknown, after.reports) == (0, alone.reports)


def test_metallib_worker_processes_give_the_same_results(tmp_path):
    """`--jobs`: kernels of a .metallib analysed in worker processes, in order, with the same
    reports as the in-process run of the same source."""
    import subprocess
    ml = tmp_path / "cases.metallib"
    subprocess.run(["xcrun", "-sdk", "macosx", "metal", "-o", str(ml), str(SRC)], check=True, timeout=120)
    ks = ["ovf_row", "ovf_i64_mul"]
    rs = overflow.analyze_metallib(ml, ks, cache_dir=tmp_path, jobs=2, budget_s=3600.0)
    assert [r.kernel for r in rs] == ks and all(r.error is None for r in rs)
    key = lambda r: [(x["min_bytes"], x["culprit"]["op"]) for x in r.reports]  # noqa: E731
    assert [key(r) for r in rs] == [key(result(k)) for k in ks]


def test_recording_with_source_in_blob_store(tmp_path):
    """A runtime-compiled kernel (Inductor, MLX JIT, ggml) whose recorded source is in the blob
    store ("source_blob", format 2) is compiled and analysed, not reported as "no AIR"."""
    import json

    from test_recording import _put, _rec

    from airlean.dispatch import Dispatch
    from airlean.record.reader import FORMAT
    src = SRC.read_text()
    src = src[:src.index("kernel void ovf_i64_mul")]        # ovf_i32_mul and ovf_row
    with open(tmp_path / "r.jsonl.blobs", "wb") as f:
        bid = _put(f, src.encode())
    line = {**json.loads(Dispatch(kernel="ovf_row").to_json()), "source": None,
            "source_blob": bid, "fmt": 2}
    meta = [{"phase": "start", "pid": 0, "format": FORMAT, "format_version": "2.0",
             "requires": ["snapshot-validity", "blob-store"]}]
    rec = _rec(tmp_path, [json.dumps(line)] * 2, meta)
    (r,) = overflow.analyze_recording(rec)
    assert r.error is None and [x["culprit"]["bits"] for x in r.reports] == [32]


def test_missing_input_is_a_usage_error(tmp_path, capsys):
    with pytest.raises(SystemExit) as e:
        overflow.main([str(tmp_path / "no.jsonl")])
    assert e.value.code == 2 and "no.jsonl" in capsys.readouterr().err


def test_unsigned_mask_wraparound_not_flagged(tmp_path):
    """Intentional unsigned ring-buffer wraparound `buf[(lid - 1u) & 7u]` must not be
    reported as a DEFINITE overflow."""
    from airlean.dispatch import BufferBinding, Dispatch

    src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void ring_mask(device uint* buf [[buffer(0)]], uint lid [[thread_position_in_grid]]) {\n"
        "  uint idx = (lid - 1u) & 7u;\n"
        "  buf[idx] = lid;\n"
        "}\n"
    )
    d = Dispatch(
        kernel="ring_mask", library_kind="source", source=src,
        dispatch_kind="threads", grid=(8, 1, 1),
        threads_per_threadgroup=(8, 1, 1),
        buffers=[BufferBinding(0, 32, data=bytes(32), data_valid=True, buffer_id="buf")],
    )
    rec = tmp_path / "ring.jsonl"
    rec.write_text(d.to_json() + "\n")
    (res,) = overflow.analyze_recording(rec)
    assert res.error is None, res.error
    definite = [r for r in res.reports if r.get("tier") == "definite"]
    assert definite == [], res.reports
