"""Regression tests for confirmed bugs BUG099-BUG109 in `airlean/checks/` and `airlean/symb/`."""
from __future__ import annotations

import io
import json
import sys
import types
from pathlib import Path
from types import SimpleNamespace

import pytest

from airlean.air.compile import CompileError, MetallibFunction
from airlean.checks import kernel, nan, overflow
from airlean.dispatch import BufferBinding, Dispatch, LazyBytes
from airlean.errors import ToolError, Unsupported, UsageError
from airlean.symb import bv
from airlean.symb import check as symb_check

# --------------------------------------------------------------------------- BUG099

def test_bug099_overflow_code_group_key_distinguishes_compile_variants():
    base = Dispatch(kernel="k", source="kernel void k() {}")
    opt_a = Dispatch(kernel="k", source="kernel void k() {}", compile_options={"preprocessorMacros": {"A": "1"}})
    opt_b = Dispatch(kernel="k", source="kernel void k() {}", compile_options={"preprocessorMacros": {"A": "2"}})
    linked = Dispatch(kernel="k", source="kernel void k() {}", extra={"linked_functions": ["helper"]})
    linked_grp = Dispatch(
        kernel="k", source="kernel void k() {}",
        extra={"linked_functions": ["helper"], "linked_groups": [["g1"]]},
    )
    preloaded = Dispatch(kernel="k", source="kernel void k() {}", extra={"preloaded_libraries": ["/tmp/a.metallib"]})
    ftables = Dispatch(kernel="k", source="kernel void k() {}", extra={"function_tables": {0: ["f"]}})

    keys = [
        overflow._code_group_key(d)
        for d in (base, opt_a, opt_b, linked, linked_grp, preloaded, ftables)
    ]
    assert len(set(keys)) == len(keys)

    # Non-JSON-native values inside function_constants should still serialize cleanly via default=str.
    fc_non_str = Dispatch(kernel="k", source="kernel void k() {}", function_constants={"0": {"value": Path("/x")}})
    assert isinstance(overflow._code_group_key(fc_non_str), tuple)


# --------------------------------------------------------------------------- BUG100

def test_bug100_overflow_analyze_recording_keeps_distinct_dispatch_kinds(tmp_path, monkeypatch):
    ll = tmp_path / "k.ll"
    ll.write_text("; dummy\n")
    d_threads = Dispatch(
        kernel="k", source="kernel void k() {}", dispatch_kind="threads",
        grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1), seq=1,
    )
    d_tgs = Dispatch(
        kernel="k", source="kernel void k() {}", dispatch_kind="threadgroups",
        grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1), seq=2,
    )

    monkeypatch.setattr("airlean.record.reader.iter_dispatches", lambda _p: [d_threads, d_tgs])
    monkeypatch.setattr("airlean.engine.pipeline.linked_ll_for_dispatch", lambda _d, _idx: (ll, "test"))
    monkeypatch.setattr(
        "airlean.lean.airinfo.kernel",
        lambda _ll, _k: {"args": [], "function_constants": [], "ext_globals": []},
    )
    monkeypatch.setattr(overflow, "analyze_kernel", lambda *_a, **_kw: overflow.KernelResult("k", str(ll)))

    seen_extra: list[dict] = []

    def fake_lean_run(reqs):
        seen_extra.extend(reqs)
        return [{"accesses": []} for _ in reqs]

    monkeypatch.setattr(overflow, "lean_run", fake_lean_run)

    results = overflow.analyze_recording(tmp_path / "rec.jsonl")
    assert len(results) == 1
    assert len(seen_extra) == 1
    assert seen_extra[0]["tgpg"] == [64, 1, 1]
    assert seen_extra[0]["tpg"] == [2048, 1, 1]


# --------------------------------------------------------------------------- BUG101

@pytest.mark.parametrize("bad_ans, expected_sub", [
    ({"error": "parse failed"}, "parse failed"),
    ({"checked": False}, "malformed answer"),
])
def test_bug101_overflow_extra_launch_error_recorded(tmp_path, monkeypatch, bad_ans, expected_sub):
    ll = tmp_path / "k.ll"
    ll.write_text("; dummy\n")
    d1 = Dispatch(kernel="k", source="kernel void k() {}", grid=(32, 1, 1), threads_per_threadgroup=(32, 1, 1), seq=1)
    d2 = Dispatch(kernel="k", source="kernel void k() {}", grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1), seq=2)

    monkeypatch.setattr("airlean.record.reader.iter_dispatches", lambda _p: [d1, d2])
    monkeypatch.setattr("airlean.engine.pipeline.linked_ll_for_dispatch", lambda _d, _idx: (ll, "test"))
    monkeypatch.setattr(
        "airlean.lean.airinfo.kernel",
        lambda _ll, _k: {"args": [], "function_constants": [], "ext_globals": []},
    )
    monkeypatch.setattr(overflow, "analyze_kernel", lambda *_a, **_kw: overflow.KernelResult("k", str(ll)))
    monkeypatch.setattr(overflow, "lean_run", lambda _reqs: [bad_ans])

    (kr,) = overflow.analyze_recording(tmp_path / "rec.jsonl")
    assert kr.lean_error is not None and expected_sub in kr.lean_error
    assert kr.error is not None and expected_sub in kr.error


# --------------------------------------------------------------------------- BUG102

def test_bug102_overflow_json_includes_lean_fields(tmp_path, monkeypatch):
    ll = tmp_path / "k.ll"
    ll.write_text("; dummy\n")
    out_json = tmp_path / "out.jsonl"
    definite_entry = {
        "kind": "load",
        "arg": 0,
        "line": 7,
        "definite": True,
        "wrap": {"ir": -4, "ex": 4294967292, "thread": {"tid.x": 1}},
    }
    kr = overflow.KernelResult(
        kernel="k",
        ll=str(ll),
        accesses=4,
        narrow_accesses=2,
        unknown=1,
        lean_clean=3,
        lean_definite=[definite_entry],
        lean_error="partial interval",
        seconds=0.125,
    )

    monkeypatch.setattr("airlean.lean.airinfo.kernels", lambda _p: ["k"])
    monkeypatch.setattr(overflow, "analyze_ll", lambda *_a, **_kw: [kr])

    rc = overflow.main([str(ll), "--json", str(out_json)])
    assert rc == 1
    row = json.loads(out_json.read_text().strip())
    assert row["lean_definite"] == [definite_entry]
    assert row["lean_error"] == "partial interval"
    assert row["narrow_accesses"] == 2
    assert row["lean_clean"] == 3


# --------------------------------------------------------------------------- BUG103

def test_bug103_kernel_angle_includes_collected_without_widening_local_re(tmp_path):
    # _LOCAL_INCLUDE_RE must NOT match system angle includes like <metal_stdlib>.
    assert kernel._LOCAL_INCLUDE_RE.search("#include <metal_stdlib>\n") is None

    inc = tmp_path / "inc"
    inc.mkdir()
    src_dir = tmp_path / "src"
    src_dir.mkdir()

    nested = inc / "nested.h"
    nested.write_text("#define NESTED 1\n")
    hdr = inc / "common.h"
    hdr.write_text('#include <nested.h>\n#define COMMON 2\n')
    sibling = src_dir / "sibling.h"
    sibling.write_text("#define SIB 3\n")
    shader = src_dir / "k.metal"
    shader.write_text(
        "#include <metal_stdlib>\n"
        "#include <common.h>\n"
        "#include <sibling.h>\n"
        "kernel void k() {}\n"
    )

    collected = {Path(p) for p, _ in kernel._collect_local_includes(shader, (inc,))}
    assert shader.resolve() in collected
    assert hdr.resolve() in collected
    assert nested.resolve() in collected
    assert sibling.resolve() in collected

    watched = set(kernel.watch_paths(shader, include_dirs=(inc,)))
    assert hdr.resolve() in watched
    assert nested.resolve() in watched
    assert sibling.resolve() in watched


# --------------------------------------------------------------------------- BUG104

def test_bug104_watch_loop_catches_edit_saved_during_run_once(tmp_path):
    shader = tmp_path / "k.metal"
    shader.write_text("v1")
    seen_contents: list[str] = []
    sleeps = 0

    def run_once():
        text = shader.read_text()
        seen_contents.append(text)
        if len(seen_contents) == 1:
            # Simulate an edit saved while run_once() is still running.
            shader.write_text("v2-longer-edit")
        return [], 0

    def fake_sleep(_interval):
        nonlocal sleeps
        sleeps += 1
        if sleeps > 2:
            raise AssertionError("watch_loop missed the edit saved during run_once()")

    stream = io.StringIO()
    rc = kernel.watch_loop(
        run_once,
        lambda: [shader],
        interval=0.01,
        max_runs=2,
        stream=stream,
        sleep_fn=fake_sleep,
    )
    assert rc == 0
    assert seen_contents == ["v1", "v2-longer-edit"]
    assert "--- changed: k.metal ---" in stream.getvalue()


# --------------------------------------------------------------------------- BUG105

def test_bug105_list_kernels_metallib_propagates_errors_and_skips_non_compute(tmp_path, monkeypatch):
    mlib = tmp_path / "lib.metallib"
    mlib.write_bytes(b"MTLB")
    ll = tmp_path / "k.ll"
    ll.write_text("; dummy\n")

    # 1. Non-compute entries (vertex=0, fragment=1, untyped non-kernel) skipped; compute kernel (2) listed.
    fn_map = {
        "vert_fn": MetallibFunction("vert_fn", 0, 0, 8),
        "frag_fn": MetallibFunction("frag_fn", 1, 8, 8),
        "legacy_non_compute": MetallibFunction("legacy_non_compute", None, 16, 8),
        "comp_fn": MetallibFunction("comp_fn", 2, 24, 8),
    }
    extracted: list[str] = []

    def fake_extract(_p, name):
        extracted.append(name)
        return ll

    def fake_airinfo_kernel(_ll, name):
        if name == "legacy_non_compute":
            raise Unsupported("not in !air.kernel")
        return {
            "args": [{"unused": False, "kind": "buffer", "name": "out", "location_index": 0}],
        }

    monkeypatch.setattr("airlean.air.compile.list_metallib_functions", lambda _p: fn_map)
    monkeypatch.setattr("airlean.air.compile.ll_from_metallib", fake_extract)
    monkeypatch.setattr("airlean.lean.airinfo.kernel", fake_airinfo_kernel)

    listed = kernel.list_kernels(mlib)
    assert extracted == ["comp_fn", "legacy_non_compute"]
    assert [e["name"] for e in listed] == ["comp_fn"]
    assert listed[0]["buffers"] == [{"name": "out", "slot": 0}]

    # 2. CompileError from missing toolchain raises ToolError (not swallowed).
    def fail_missing_tool(_p, _name):
        err = CompileError("missing xcrun", cmd=["xcrun", "-sdk", "macosx", "metal-opt"])
        raise err from FileNotFoundError("xcrun")

    monkeypatch.setattr("airlean.air.compile.ll_from_metallib", fail_missing_tool)
    with pytest.raises(ToolError, match="Metal toolchain is missing"):
        kernel.list_kernels(mlib)

    # 3. Regular CompileError raises UsageError (not swallowed).
    def fail_compile(_p, _name):
        raise CompileError("corrupt bitcode")

    monkeypatch.setattr("airlean.air.compile.ll_from_metallib", fail_compile)
    with pytest.raises(UsageError, match="cannot extract kernel"):
        kernel.list_kernels(mlib)

    # 4. Unsupported argument kind raises UsageError (not swallowed).
    monkeypatch.setattr("airlean.air.compile.ll_from_metallib", lambda _p, _n: ll)
    monkeypatch.setattr(
        "airlean.lean.airinfo.kernel",
        lambda _ll, _n: {"args": [{"unused": False, "kind": "indirect_command_buffer", "name": "icb", "location_index": 0}]},
    )
    with pytest.raises(UsageError, match="indirect_command_buffer"):
        kernel.list_kernels(mlib)


# --------------------------------------------------------------------------- BUG106

def test_bug106_nan_after_valid_rejects_unknown_blit_or_buf_id():
    # Timeline: dispatch at pos 0 in cb=1, followed by a blit in cb=1.
    tl_unknown_dst = [
        ("dispatch", 1, 1),
        ("blit", "copy", "b_src", 0, "", 0, 16, 1),
    ]
    assert nan._after_valid_for_region(tl_unknown_dst, 0, 1, "b0", 0, 16, {}, {}) is False

    tl_known_dst = [
        ("dispatch", 1, 1),
        ("blit", "copy", "b_src", 0, "b_other", 0, 16, 1),
    ]
    # Unknown target buffer id (bid == "") must also return False on later same-CB blit.
    assert nan._after_valid_for_region(tl_known_dst, 0, 1, "", 0, 16, {}, {}) is False
    # Known distinct dst id in same CB stays valid.
    assert nan._after_valid_for_region(tl_known_dst, 0, 1, "b0", 0, 16, {}, {}) is True

    # Zero-size blit or different CB should still be skipped (remains valid).
    tl_zero_and_other_cb = [
        ("dispatch", 1, 1),
        ("blit", "copy", "b_src", 0, "", 0, 0, 1),
        ("blit", "copy", "b_src", 0, "", 0, 16, 2),
    ]
    assert nan._after_valid_for_region(tl_zero_and_other_cb, 0, 1, "", 0, 16, {}, {}) is True


# --------------------------------------------------------------------------- BUG107

def test_bug107_nan_all_finite_handles_python_scalars_without_mlx(monkeypatch):
    # Ensure mlx cannot be imported even if accidentally reached.
    monkeypatch.setitem(sys.modules, "mlx", None)
    monkeypatch.setitem(sys.modules, "mlx.core", None)

    assert nan._all_finite([1.5]) is True
    assert nan._all_finite([0, 42, 10**400, True]) is True
    assert nan._all_finite([float("nan")]) is False
    assert nan._all_finite([float("inf")]) is False
    assert nan._all_finite([float("-inf")]) is False

    # Fake minimal torch module + tensor class to test mixed [float, torch.Tensor] without GPU/mlx.
    class FakeTensor:
        __module__ = "torch"

        def __init__(self, finite: bool):
            self.finite = finite

        def all(self):
            return self.finite

    fake_torch = types.ModuleType("torch")
    fake_torch.isfinite = lambda t: SimpleNamespace(all=lambda: t.finite)
    fake_torch.stack = lambda vals: SimpleNamespace(all=lambda: all(vals))
    monkeypatch.setitem(sys.modules, "torch", fake_torch)

    assert nan._all_finite([1.25, FakeTensor(True)]) is True
    assert nan._all_finite([1.25, FakeTensor(False)]) is False
    assert nan._all_finite([float("nan"), FakeTensor(True)]) is False


# --------------------------------------------------------------------------- BUG108

class _OversizedLazy(LazyBytes):
    def __init__(self, size: int):
        self.size = size

    def __len__(self) -> int:
        return self.size

    def get(self) -> bytes:
        raise AssertionError("oversized LazyBytes should not be materialized")


def test_bug108_symb_data_sig_hashes_data_before_and_resources():
    b1 = BufferBinding(
        index=0, length=4, offset=4, alloc_length=8, buffer_id="b0",
        data=b"\x01\x02\x03\x04", data_before=b"\xaa\xbb\xcc\xdd", data_valid=True,
    )
    b2 = BufferBinding(
        index=0, length=4, offset=4, alloc_length=8, buffer_id="b0",
        data=b"\x01\x02\x03\x04", data_before=b"\x11\x22\x33\x44", data_valid=True,
    )
    d1 = Dispatch(kernel="k", buffers=[b1])
    d2 = Dispatch(kernel="k", buffers=[b2])
    assert symb_check._data_sig(d1) != symb_check._data_sig(d2)

    r1 = BufferBinding(
        index=-1, length=4, offset=0, alloc_length=4, buffer_id="res0",
        data=b"\x00\x00\x00\x01", data_before=b"\x10", data_valid=True,
    )
    r2 = BufferBinding(
        index=-1, length=4, offset=0, alloc_length=4, buffer_id="res0",
        data=b"\x00\x00\x00\x02", data_before=b"\x10", data_valid=True,
    )
    r3 = BufferBinding(
        index=-1, length=4, offset=0, alloc_length=4, buffer_id="res0",
        data=b"\x00\x00\x00\x01", data_before=b"\x20", data_valid=True,
    )
    dr0 = Dispatch(kernel="k", buffers=[b1], resources=[])
    dr1 = Dispatch(kernel="k", buffers=[b1], resources=[r1])
    dr2 = Dispatch(kernel="k", buffers=[b1], resources=[r2])
    dr3 = Dispatch(kernel="k", buffers=[b1], resources=[r3])
    sigs = {symb_check._data_sig(d) for d in (dr0, dr1, dr2, dr3)}
    assert None not in sigs and len(sigs) == 4

    # LIGHT_LIMIT guard preserved for both data_before and resources.
    big = _OversizedLazy(symb_check.LIGHT_LIMIT + 1)
    d_big_before = Dispatch(
        kernel="k",
        buffers=[BufferBinding(index=0, length=4, offset=4, data=b"1234", data_before=big, data_valid=True)],
    )
    assert symb_check._data_sig(d_big_before) is None

    d_big_res = Dispatch(
        kernel="k",
        buffers=[b1],
        resources=[BufferBinding(index=-1, length=4, buffer_id="r", data=big, data_valid=True)],
    )
    assert symb_check._data_sig(d_big_res) is None


# --------------------------------------------------------------------------- BUG109

def test_bug109_bv_smul_ovf_coerces_python_ints():
    with bv.fresh_context():
        assert bv.value(bv.smul_ovf(-1, bv.BitVecVal(1 << 7, 8)), {}) == 1
        assert bv.value(bv.smul_ovf(bv.BitVecVal(1 << 7, 8), -1), {}) == 1
        assert bv.value(bv.smul_ovf(-1, bv.BitVecVal(1 << 31, 32)), {}) == 1
        assert bv.value(bv.smul_ovf(-1, bv.BitVecVal(127, 8)), {}) == 0

        y = bv.BitVec("y", 8)
        ovf = bv.smul_ovf(-1, y)
        assert bv.value(ovf, {y: 1 << 7}) == 1
        assert bv.value(ovf, {y: 127}) == 0
