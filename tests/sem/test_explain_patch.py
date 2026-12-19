"""Broadened `explain --patch` (barrier widening, alignment, zero-init), MSL source
context, and non-thread finding explanations (hazard, API, fuzz/numeric)."""
from __future__ import annotations

import json
import struct
from pathlib import Path

import pytest

from airlean.air.compile import compile_metal
from airlean.dispatch import CONFIRMED, DEFINITE, BufferBinding, Dispatch, Finding
from airlean.lean.stageb import run_dispatch
from airlean.report import explain
from airlean.report.patch import suggest

ROOT = Path(__file__).resolve().parents[2]


@pytest.mark.toolchain
def test_patch_widens_weak_memflags_barrier(tmp_path):
    """A race separated by `threadgroup_barrier(mem_flags::mem_none)` on threadgroup memory
    gets an advisory patch widening the barrier's mem_flags, accepted by PatchAccept.lean."""
    src = """#include <metal_stdlib>
using namespace metal;
kernel void weak_bar(device uint* out [[buffer(0)]], uint lid [[thread_position_in_threadgroup]]) {
    threadgroup uint s[64];
    s[lid] = lid + 1u;
    threadgroup_barrier(mem_flags::mem_none);
    out[lid] = s[63u - lid];
}
"""
    d = Dispatch(
        kernel="weak_bar",
        dispatch_kind="threads",
        grid=(64, 1, 1),
        threads_per_threadgroup=(64, 1, 1),
        buffers=[BufferBinding(0, 256, buffer_id="o", data=bytes(256), data_valid=True)],
    )
    from airlean.engine.runopts import SemOptions
    opt = SemOptions(strict_memflags=True)
    ll = compile_metal(text=src, out_dir=tmp_path)
    fs = [f for f in run_dispatch(str(ll), d, options=opt).findings if f.kind == "race"]
    assert fs, "expected race due to mem_flags::mem_none on threadgroup memory"
    p = suggest(ll, d, fs[0], options=opt)
    assert p is not None and p.kind == "barrier"
    assert "widen threadgroup_barrier mem_flags" in p.summary and "mem_threadgroup" in p.summary


@pytest.mark.toolchain
def test_patch_relaxes_misaligned_access(tmp_path):
    """A misaligned 4-byte load at a non-4-byte offset gets an `alignment` patch (`align 1`),
    verified clean by PatchAccept.lean."""
    src = """#include <metal_stdlib>
using namespace metal;
kernel void unaligned_rd(device const uchar* raw [[buffer(0)]],
                         device uint* out [[buffer(1)]],
                         uint tid [[thread_position_in_grid]]) {
    device const uint* p = reinterpret_cast<device const uint*>(raw + 1);
    out[tid] = p[tid];
}
"""
    d = Dispatch(
        kernel="unaligned_rd",
        dispatch_kind="threads",
        grid=(4, 1, 1),
        threads_per_threadgroup=(4, 1, 1),
        buffers=[
            BufferBinding(0, 32, buffer_id="r", data=bytes(range(32)), data_valid=True),
            BufferBinding(1, 16, buffer_id="o", data=bytes(16), data_valid=True),
        ],
    )
    ll = compile_metal(text=src, out_dir=tmp_path)
    fs = [f for f in run_dispatch(str(ll), d).findings if f.kind == "misaligned"]
    assert fs, "expected misaligned finding"
    p = suggest(ll, d, fs[0])
    assert p is not None and p.kind == "alignment"
    assert "align 1" in p.summary
    assert any("align 1" in line and line.startswith("+ ") for line in p.diff)


@pytest.mark.toolchain
def test_patch_zero_initializes_uninit_alloca(tmp_path):
    """An uninitialised read of a local `alloca` slot gets an `init` patch accepted by PatchAccept.lean."""
    ll = tmp_path / "uninit_alloca.ll"
    ll.write_text("""
define void @uninit_local(i32 addrspace(1)* %out, i32 %tid) #0 {
entry:
  %slot = alloca i32, align 4
  %v = load i32, i32* %slot, align 4
  %idx = zext i32 %tid to i64
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 %idx
  store i32 %v, i32 addrspace(1)* %p, align 4
  ret void
}
!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32)* @uninit_local, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint"}
""")
    d = Dispatch(
        kernel="uninit_local",
        dispatch_kind="threads",
        grid=(4, 1, 1),
        threads_per_threadgroup=(4, 1, 1),
        buffers=[BufferBinding(0, 16, buffer_id="o", data=struct.pack("<4I", 0, 0, 0, 0), data_valid=True)],
    )
    fs = [f for f in run_dispatch(str(ll), d).findings if f.kind == "uninit-read"]
    assert fs, "expected uninit-read on local alloca"
    p = suggest(ll, d, fs[0])
    assert p is not None and p.kind == "init"
    assert "zero-initialise" in p.summary


def test_source_context_from_file_and_inline_source(tmp_path):
    msl = tmp_path / "k.metal"
    msl.write_text("line1\nline2\nline3\nout[tid] = a[tid + 1];\nline5\nline6\n")
    ctx = explain.source_context(f"{msl}:4", context=2)
    assert ctx is not None
    assert [r["line"] for r in ctx] == [2, 3, 4, 5, 6]
    assert [r["fault"] for r in ctx] == [False, False, True, False, False]

    # Inline recorded source fallback when file does not exist on disk
    ctx_inline = explain.source_context("<source>:2", source_text="a();\nb();\nc();\n", context=1)
    assert ctx_inline == [
        {"line": 1, "text": "a();", "fault": False},
        {"line": 2, "text": "b();", "fault": True},
        {"line": 3, "text": "c();", "fault": False},
    ]


def test_explain_non_thread_hazard_api_and_fuzz(tmp_path):
    schema = json.loads((ROOT / "docs" / "schema" / "explain-v1.json").read_text())
    cases = [
        (
            Finding(
                kind="dispatch-race",
                tier=CONFIRMED,
                kernel="reduce_b",
                message="unordered RAW on buf0",
                address="buf0 [0, 64)",
                details={
                    "source": "hazard",
                    "op_a": "dispatch",
                    "op_b": "dispatch",
                    "kernel_a": "fill_a",
                    "kernel_b": "reduce_b",
                    "seq_a": 1,
                    "seq_b": 2,
                    "relation": "concurrent-encoder",
                    "buffer": "buf0",
                    "directions": ["RAW"],
                    "conflict": "RAW",
                },
            ),
            "hazard",
            ("operation A:", "operation B:", "ordering:", "what to do:"),
        ),
        (
            Finding(
                kind="use-after-free",
                tier=DEFINITE,
                kernel="attn_fwd",
                message="buffer buf7 freed while cb 3 active",
                details={"source": "api-lifetime", "buffer": "buf7", "how": "released", "cb": 3, "status": 2, "unretained": True},
            ),
            "api",
            ("buffer:", "command buffer:", "what to do:"),
        ),
        (
            Finding(
                kind="api-concurrent-use",
                tier=DEFINITE,
                kernel="<encoder>",
                message="two threads used encoder 9",
                details={"source": "api-concurrent", "enc": 9, "cb": 2, "sel": "setBuffer:", "other_sel": "dispatchThreads:", "tids": [101, 202]},
            ),
            "api",
            ("encoder:", "thread A:", "thread B:"),
        ),
        (
            Finding(
                kind="wrong-result",
                tier=CONFIRMED,
                kernel="mlx_matmul",
                message="GPU output exceeds error bound",
                details={"source": "fuzz", "op": "matmul", "dtype": "float16", "gpu_value": "1.5", "cpu_value": "2.0", "bound": "0.01"},
            ),
            "fuzz",
            ("op:", "dtype:", "gpu_value:", "cpu_value:"),
        ),
    ]
    rec = tmp_path / "r.jsonl"
    rec.write_text("")
    for f, expected_cat, must_have in cases:
        lines, kd = explain.explain_non_thread(f, rec=rec)
        text = "\n".join(lines)
        assert kd["category"] == expected_cat
        for token in must_have:
            assert token in text, f"missing {token!r} in:\n{text}"
        doc = explain.explain_non_thread_data(rec, f, seq=2)
        for req_key in schema["required"]:
            assert req_key in doc
        assert doc["finding"]["thread"] is None
        assert doc["kind_details"]["category"] == expected_cat
